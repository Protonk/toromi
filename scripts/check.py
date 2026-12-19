"""Run under lake env from check.sh. A nonzero result invalidates this run."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from paper_lock import declaration_client

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "formal"
CLIENT = ROOT / "clients/phase-pair"
EPISODE = ROOT / "experiments/phase-pair"
SHEAR_CLIENT = ROOT / "clients/three-shear"
CONTINUATION_CLIENT = ROOT / "clients/continuation"
SUCCESSOR_CLIENT = ROOT / "clients/produced-mode"
SUCCESSOR = ROOT / "experiments/produced-mode"
CUBIC = ROOT / "experiments/cubic-continuation"
CUBIC_CLIENT = ROOT / "clients/cubic-continuation"
CONTROL_CLIENT = ROOT / "clients/control-transfer"
LIFETIME_CLIENT = ROOT / "clients/lifetime"
SHEAR = ROOT / "experiments/three-shear"
BUILD = ROOT / ".build"


def run(command, *, cwd=ROOT, env=None, report=None, reject=None):
    command = list(map(str, command))
    p = subprocess.run(command, cwd=cwd, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True)
    if report:
        report.write_text(p.stdout)
    if reject:
        if p.returncode <= 0 or not re.search(reject, p.stdout):
            raise RuntimeError(f"expected a false certificate diagnostic from {command}\n{p.stdout}")
    elif p.returncode:
        raise RuntimeError(f"{command} exited {p.returncode}\n{p.stdout}")
    return p.stdout


def versions():
    lean = run(["lean", "--version"]).strip()
    rocq = run(["rocq", "--version"]).strip()
    ocaml = run(["ocamlc", "-version"]).strip()
    pin = (ROOT / "rocq/toolchain").read_text().strip()
    if pin != "ocaml-base-compiler.5.5.2,rocq-core.9.3.0,rocq-stdlib.9.2.0":
        raise RuntimeError(f"unrecognized Rocq pin {pin}")
    if not re.search(r"version 4\.33\.1[,)]", lean) or "version 9.3.0\n" not in rocq or "OCaml 5.5.2" not in rocq or ocaml != "5.5.2":
        raise RuntimeError(f"toolchain mismatch\n{lean}\n{rocq}\nOCaml {ocaml}")
    lib = Path(run(["rocq", "c", "-where"]).strip())
    prelude = (lib / "user-contrib/Stdlib/Init/Prelude.vo").resolve(strict=True)
    prefix = Path(shutil.which("rocq")).resolve().parents[1]
    recipe = prefix / ".brew/rocq.rb"
    version = None
    if recipe.is_file() and prefix in prelude.parents:
        if "releases/download/V9.2.0/stdlib-9.2.0.tar.gz" in recipe.read_text().split("livecheck", 1)[0]:
            version = "Homebrew stable resource"
    if not version and shutil.which("opam"):
        opam_prefix = Path(run(["opam", "var", "prefix"]).strip()).resolve()
        if opam_prefix in prelude.parents and run(
                ["opam", "list", "--installed", "--short", "rocq-stdlib.9.2.0"]).strip() == "rocq-stdlib":
            version = "installed opam switch"
    if not version:
        # Other installations can identify the same release by its distributed sources.
        stdlib = lib / "user-contrib/Stdlib"
        digest = hashlib.sha256()
        for source in sorted(stdlib.rglob("*.v"), key=lambda p: p.relative_to(stdlib).as_posix()):
            digest.update(source.relative_to(stdlib).as_posix().encode() + b"\0")
            digest.update(hashlib.sha256(source.read_bytes()).digest())
        if digest.hexdigest() != "65e116adf61f1817ab4697970b59b7d5120110c686055e5fa317b1e439da2457":
            raise RuntimeError(f"could not verify Stdlib 9.2.0 for {prelude}")
        version = "installed Stdlib source tree digest"
    manifest = json.loads((FORMAL / "lake-manifest.json").read_text())
    revisions = {}
    for pkg in manifest["packages"]:
        path = FORMAL / manifest["packagesDir"] / pkg["name"]
        revisions[pkg["name"]] = run(["git", "rev-parse", "HEAD"], cwd=path).strip()
        run(["git", "--no-optional-locks", "diff", "--quiet", "--no-ext-diff", "HEAD", "--"], cwd=path)
        if revisions[pkg["name"]] != pkg["rev"]:
            raise RuntimeError(f"dependency revision mismatch at {path}")
    if revisions.get("mathlib") != "0df444a360eaa60ab8c11dca51a86af692955474":
        raise RuntimeError("mathlib revision mismatch")
    return f"{lean}\n{rocq}\nStdlib 9.2.0 ({version})\n" + json.dumps(revisions, indent=2) + "\n"


def sources():
    files = list((FORMAL / "Toromi").rglob("*.lean")) + [FORMAL / "Toromi.lean", FORMAL / "Audit.lean"]
    files += list((ROOT / "rocq").rglob("*.v"))
    for directory, subdirs, names in os.walk(ROOT / "clients"):
        subdirs[:] = [subdir for subdir in subdirs if subdir != ".lake"]
        files.extend(Path(directory) / name for name in names if name.endswith((".lean", ".v")))
    forbidden = re.compile(r"\b(sorry|admit|admitted|native_decide|native_compute|"
                           r"ofReduceBool|implemented_by|extern|unsafeCast)\b|"
                           r"^\s*(?:(?:local|private|protected|global)\s+)*axioms?\s+|\bUnset\s+(Guard|Positivity|Universe|Indices)|\bSet\s+Type\s+in\s+Type",
                           re.IGNORECASE)
    for path in files:
        # Admission keywords in ordinary comments/strings can be reviewed with the policy.
        for no, line in enumerate(path.read_text().splitlines(), 1):
            if forbidden.search(line):
                raise RuntimeError(f"forbidden source construct at {path}:{no}")
    return files


def prepare_mathlib(files):
    imports = sorted({name for p in files if p.suffix == ".lean" for name in
                      re.findall(r"^import (Mathlib\.[\w.]+)", p.read_text(), re.M)})
    cache = FORMAL / ".lake/packages/mathlib/.lake/build/lib/lean"
    missing = [m for m in imports if not (cache / (m.replace(".", "/") + ".olean")).exists()]
    if missing:
        print("Fetching pinned mathlib artifacts", flush=True)
        run(["lake", "exe", "cache", "get", *missing], cwd=FORMAL)


def check_context(output):
    expected = {
        "Theory": {"Set is predicative", "Rewrite rules are not allowed"},
        "Axioms": {"<none>"},
        "Constants/Inductives relying on type-in-type": {"<none>"},
        "Constants/Inductives relying on unsafe (co)fixpoints": {"<none>"},
        "Inductives whose positivity is assumed": {"<none>"},
        "Inductives relying on indices not mattering": {
            "Corelib.Init.Datatypes.eq_true", "Stdlib.btauto.Algebra.null",
            "Stdlib.Logic.EqdepFacts.eq_dep", "Corelib.Init.Logic.eq"},
    }
    actual = {}
    for key, block in re.findall(r"^\* ([^:\n]+):[ \t]*(.*?)(?=^\* |\Z)", output, re.M | re.S):
        actual.setdefault(key, set()).update(block.split() if key.endswith("not mattering") else [block.strip()])
    indices = "Inductives relying on indices not mattering"
    used = actual.pop(indices, None)
    allowed = expected.pop(indices)
    if actual != expected or used is None or not (used - {"<none>"}) <= allowed:
        raise RuntimeError(f"unexpected Rocq kernel context\n{output}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, help="check another pair against the fixed public goals")
    parser.add_argument("--shear-certificate", type=Path, help="check a complete three-shear interval candidate")
    parser.add_argument("--successor-certificate", type=Path, help="check the produced-mode handoff candidate")
    parser.add_argument("--cubic-certificate", type=Path, help="check a complete cubic reference and residual")
    args = parser.parse_args()
    cubic_cert = ((Path(os.environ["TOROMI_INVOCATION_DIR"]) / args.cubic_certificate).resolve()
                  if args.cubic_certificate else CUBIC / "cubic.json")
    successor_cert = ((Path(os.environ["TOROMI_INVOCATION_DIR"]) / args.successor_certificate).resolve()
                      if args.successor_certificate else SUCCESSOR / "successor.json")
    shear_cert = ((Path(os.environ["TOROMI_INVOCATION_DIR"]) / args.shear_certificate).resolve()
                  if args.shear_certificate else SHEAR / "interval.json")
    cert = (Path(os.environ["TOROMI_INVOCATION_DIR"]) / args.certificate).resolve() if args.certificate else EPISODE / "pair.json"
    BUILD.mkdir(exist_ok=True)
    # Keep logs from failed and simultaneous runs separate.
    report = Path(tempfile.mkdtemp(prefix="reports-", dir=BUILD))
    print(f"Proof and assumption reports: {report}", flush=True)
    source = run(["git", "rev-parse", "HEAD"]).strip()
    changes = run(["git", "status", "--porcelain=v1", "--untracked-files=normal"])
    (report / "source.txt").write_text(f"{source}\n{changes or 'clean worktree'}\n")
    run([sys.executable, ROOT / "scripts/paper_lock.py"], report=report / "lifetime-paper-lock.txt")
    files = sources()
    (report / "versions.txt").write_text(versions())
    prepare_mathlib(files)
    run(["lake", "build"], cwd=FORMAL, report=report / "lean-build.txt")
    print("Lean library built. Compiling reviewer clients.", flush=True)
    with tempfile.TemporaryDirectory(prefix="toromi-", dir=BUILD) as tmp:
        stage = Path(tmp)
        lib = stage / "Toromi"
        clients = lib / "Client"
        shutil.copytree(FORMAL / ".lake/build/lib/lean/Toromi", lib)
        shutil.copy2(FORMAL / ".lake/build/lib/lean/Toromi.olean", stage)
        clients.mkdir()
        for p in [*CLIENT.glob("*"), *SHEAR_CLIENT.glob("*"), *CONTINUATION_CLIENT.glob("*"),
                  *SUCCESSOR_CLIENT.glob("*"), *CUBIC_CLIENT.glob("*"), *CONTROL_CLIENT.glob("*"),
                  *LIFETIME_CLIENT.glob("*")]:
            if p.suffix in {".lean", ".v"}:
                shutil.copy2(p, clients)
        shutil.copy2(LIFETIME_CLIENT / "lean/ObliqueShear.lean", clients / "LifetimeOblique.lean")
        shutil.copy2(LIFETIME_CLIENT / "release/MeasuredShear.lean", clients / "LifetimeMeasured.lean")
        for p in (ROOT / "rocq/Toromi").glob("*.v"):
            shutil.copy2(p, lib)
        en = dict(os.environ, LEAN_PATH=str(stage) + os.pathsep + os.environ["LEAN_PATH"])
        proj = ["-Q", lib, "Toromi"]
        units = [Path(s).name for s in (ROOT / "rocq/_CoqProject").read_text().splitlines() if s.endswith(".v")]
        if set(units) != {p.name for p in (ROOT / "rocq/Toromi").glob("*.v")}:
            raise RuntimeError("the Rocq build manifest does not cover all library modules")
        for unit in units:
            run(["rocq", "c", "-q", *proj, lib / unit], cwd=stage)

        def lean(unit, reject=None, dest=None):
            run(["lean", "-DwarningAsError=true", "-R", stage, "-o", clients / f"{unit}.olean",
                 clients / f"{unit}.lean"], cwd=FORMAL, env=en, reject=reject, report=dest)

        def rocq(unit, reject=None, dest=None):
            run(["rocq", "c", "-q", *proj, clients / f"{unit}.v"], cwd=stage, reject=reject, report=dest)

        def inputs(fixture=None):
            cmd = [sys.executable, CLIENT / "translate.py", EPISODE / "pair.json" if fixture else cert, clients]
            if fixture:
                cmd.extend(["--corrupt", fixture])
            run(cmd)
            lean("Inputs")
            rocq("Inputs")

        lean("Certificate")
        rocq("Certificate")
        inputs()
        lean("Review")
        rocq("Review")
        run([sys.executable, SHEAR_CLIENT / "translate.py", shear_cert, clients])
        lean("ShearData")
        rocq("ShearData")
        lean("ShearReview")
        rocq("ShearReview")
        lean("ContinueReview")
        rocq("ContinueReview")
        run([sys.executable, SUCCESSOR_CLIENT / "translate.py", successor_cert, clients])
        lean("SuccessorData")
        rocq("SuccessorData")
        lean("SuccessorReview")
        rocq("SuccessorReview")
        def cubic_inputs(fault=None, certificate=cubic_cert):
            argv = [sys.executable, CUBIC_CLIENT / "translate.py", certificate, clients]
            if fault:
                argv.extend(["--corrupt", fault])
            run(argv)
            for unit in ("CubicLiterals", "CubicBudget"):
                lean(unit)
                rocq(unit)

        cubic_inputs()
        for unit in ("CubicAccept", "CubicReview"):
            lean(unit)
            rocq(unit)
        for unit in ("LifetimeOblique", "LifetimeMeasured", "Thread", "TrialCodeReview", "EvaluatorSmoke", "MeshReview", "SearchReview"):
            lean(unit, dest=report / f"{unit}-build.txt")
        lean("LifetimeReview")
        rocq("LifetimeReview")
        paper_names = stage / "LifetimePaperNames.lean"
        paper_names.write_text(declaration_client())
        run(["lean", "-DwarningAsError=true", paper_names], cwd=FORMAL, env=en,
            report=report / "lifetime-paper-declarations.txt")
        lean("ControlRefusals", dest=report / "control-refusals.txt")
        assumptions = run(["lean", "-DwarningAsError=true", FORMAL / "Audit.lean"], cwd=FORMAL, env=en,
            report=report / "lean-assumptions.txt")
        audited = set(re.findall(r"^assumption audit (\S+) ", assumptions, re.M))
        required = {".".join(p.relative_to(FORMAL).with_suffix("").parts)
                    for p in (FORMAL / "Toromi").rglob("*.lean")}
        required.update("Toromi.Client." + unit for unit in ("Certificate", "Inputs", "Review", "ShearData", "ShearReview", "ContinueReview", "SuccessorData", "SuccessorReview", "CubicLiterals", "CubicBudget", "CubicAccept", "CubicReview", "LifetimeReview", "LifetimeOblique", "LifetimeMeasured", "Thread", "ControlRefusals"))
        if not required <= audited:
            raise RuntimeError(f"missing Lean assumption audits for {required - audited}")
        shutil.copy2(ROOT / "rocq/Audit.v", stage)
        audit = run(["rocq", "c", "-q", *proj, "Audit.v"], cwd=stage, report=report / "rocq-assumptions.txt")
        expected = (ROOT / "rocq/Audit.v").read_text().count("Print Assumptions ")
        if audit.count("Closed under the global context") != expected:
            raise RuntimeError("Rocq assumption count mismatch")
        print("Replaying Toromi exports with leanchecker and rocq check.", flush=True)
        run(["leanchecker", "-v", "Toromi"], cwd=FORMAL, env=en, report=report / "lean-replay.txt")
        for unit in ("Review", "ShearReview", "ContinueReview", "SuccessorReview", "CubicReview", "LifetimeReview", "LifetimeOblique", "LifetimeMeasured", "Thread", "ControlRefusals"):
            run(["leanchecker", "-v", "Toromi.Client." + unit], cwd=FORMAL, env=en,
                report=report / f"{unit}-lean-replay.txt")
        context = run(["rocq", "check", "-silent", "-o", *proj, *["Toromi."+Path(p).stem for p in units],
                       "Toromi.Client.Review", "Toromi.Client.ShearReview", "Toromi.Client.ContinueReview",
                       "Toromi.Client.SuccessorReview", "Toromi.Client.CubicReview", "Toromi.Client.LifetimeReview"], cwd=stage, report=report / "rocq-replay.txt")
        check_context(context)
        run([sys.executable, EPISODE / "reproduce.py"], report=report / "arithmetic.txt")
        run([sys.executable, SHEAR / "reproduce.py"], report=report / "three-shear-arithmetic.txt")
        run([sys.executable, ROOT / "experiments/continuation/reproduce.py"],
            report=report / "continuation-arithmetic.txt")
        run([sys.executable, SUCCESSOR / "reproduce.py", "--routes"], report=report / "successor-arithmetic.txt")
        run([sys.executable, ROOT / "experiments/signed-observable/reproduce.py"],
            report=report / "signed-observable-arithmetic.txt")
        run([sys.executable, CUBIC / "reproduce.py", "--routes"], report=report / "cubic-arithmetic.txt")
        run([sys.executable, ROOT / "experiments/next-observable/reproduce.py"],
            report=report / "next-observable-arithmetic.txt")
        for experiment in ("global-control", "collective-transfer"):
            run([sys.executable, ROOT / "experiments" / experiment / "reproduce.py"],
                report=report / f"{experiment}-arithmetic.txt")
        run([sys.executable, ROOT / "experiments/global-control/independent.py"],
            report=report / "independent-lattice-arithmetic.txt")
        for script in ("replay", "independent", "search_review"):
            run([sys.executable, "-B", LIFETIME_CLIENT / f"{script}.py"],
                report=report / f"lifetime-{script}.txt")
        for fixture in json.loads((EPISODE / "corruptions.json").read_text()):
            inputs(fixture)
            lean("Rejection", dest=report / f"{fixture}-lean-assumptions.txt")
            rocq("Rejection", dest=report / f"{fixture}-rocq-assumptions.txt")
            run(["leanchecker", "-v", "Toromi.Client.Rejection"], cwd=FORMAL, env=en,
                report=report / f"{fixture}-lean-replay.txt")
            check_context(run(["rocq", "check", "-silent", "-o", *proj, "Toromi.Client.Rejection"],
                              cwd=stage, report=report / f"{fixture}-rocq-replay.txt"))
            lean("Review", r"Tactic `decide` failed for proposition\s+accepts false minus = true",
                 report / f"{fixture}-lean.txt")
            rocq("Review", r'Unable to unify "true" with "false"', report / f"{fixture}-rocq.txt")
            print(f"Both clients rejected {fixture}", flush=True)
        for fixture in json.loads((SHEAR / "corruptions.json").read_text()):
            run([sys.executable, SHEAR_CLIENT / "translate.py", SHEAR / "interval.json", clients,
                 "--corrupt", fixture])
            lean("ShearData")
            rocq("ShearData")
            lean("ShearTrial", dest=report / f"{fixture}-lean-assumptions.txt")
            rocq("ShearTrial", dest=report / f"{fixture}-rocq-assumptions.txt")
            run(["leanchecker", "-v", "Toromi.Client.ShearTrial"], cwd=FORMAL, env=en,
                report=report / f"{fixture}-lean-replay.txt")
            check_context(run(["rocq", "check", "-silent", "-o", *proj, "Toromi.Client.ShearTrial"],
                              cwd=stage, report=report / f"{fixture}-rocq-replay.txt"))
            lean("ShearReview", r"Tactic `decide` failed for proposition", report / f"{fixture}-lean.txt")
            rocq("ShearReview", r"false three-shear certificate obligation", report / f"{fixture}-rocq.txt")
            print(f"Both clients rejected {fixture}", flush=True)
        for fixture in json.loads((SUCCESSOR / "corruptions.json").read_text()):
            run([sys.executable, SUCCESSOR_CLIENT / "translate.py", SUCCESSOR / "successor.json", clients,
                 "--corrupt", fixture])
            lean("SuccessorData")
            rocq("SuccessorData")
            lean("SuccessorTrial", dest=report / f"{fixture}-lean-assumptions.txt")
            rocq("SuccessorTrial", dest=report / f"{fixture}-rocq-assumptions.txt")
            run(["leanchecker", "-v", "Toromi.Client.SuccessorTrial"], cwd=FORMAL, env=en,
                report=report / f"{fixture}-lean-replay.txt")
            check_context(run(["rocq", "check", "-silent", "-o", *proj, "Toromi.Client.SuccessorTrial"],
                              cwd=stage, report=report / f"{fixture}-rocq-replay.txt"))
            lean("SuccessorReview", r"Tactic `decide` failed for proposition", report / f"{fixture}-lean.txt")
            rocq("SuccessorReview", r"false produced-mode certificate obligation", report / f"{fixture}-rocq.txt")
            print(f"Both clients rejected {fixture}", flush=True)
        for fixture in json.loads((CUBIC / "corruptions.json").read_text()):
            cubic_inputs(fixture)
            lean("CubicReject", dest=report / f"{fixture}-lean-proof.txt")
            rocq("CubicReject", dest=report / f"{fixture}-rocq-proof.txt")
            run(["leanchecker", "-v", "Toromi.Client.CubicReject"], cwd=FORMAL, env=en,
                report=report / f"{fixture}-lean-replay.txt")
            check_context(run(["rocq", "check", "-silent", "-o", *proj, "Toromi.Client.CubicReject"],
                              cwd=stage, report=report / f"{fixture}-rocq-replay.txt"))
            # CubicReject has proved valid = false and both kernels just replayed it.
            # Lean's explanation for the failed positive goal depends on the input.
            positive_goal = (r"error: Tactic `decide` (?:proved that the proposition|failed for proposition)"
                             r"\s+CubicBudget\.valid = true\b")
            lean("CubicAccept", positive_goal, report / f"{fixture}-lean.txt")
            rocq("CubicAccept", r"false cubic certificate obligation", report / f"{fixture}-rocq.txt")
            print(f"Both clients rejected {fixture}", flush=True)

        # Separate translator regression. Keep the nineteen standard corruptions above intact.
        submitted = json.loads((CUBIC / "cubic.json").read_text())
        external = stage / "summary-regression.json"
        submitted["ordered_rate"][1] = submitted["rate"][1] = "-1/4194304"
        external.write_text(json.dumps(submitted))
        cubic_inputs(certificate=external)
        for unit in ("CubicExactSummary", "CubicAccept"):
            lean(unit, dest=report / f"summary-{unit}-lean.txt")
            rocq(unit, dest=report / f"summary-{unit}-rocq.txt")
        run(["leanchecker", "-v", "Toromi.Client.CubicExactSummary"], cwd=FORMAL, env=en,
            report=report / "summary-exact-lean-replay.txt")
        check_context(run(["rocq", "check", "-silent", "-o", *proj, "Toromi.Client.CubicExactSummary"],
                          cwd=stage, report=report / "summary-exact-rocq-replay.txt"))
        lean("CubicReview", r"error: Tactic `decide` [^\n]*proposition\s+∀ [^\n]*= ordered_rate\[",
             report / "summary-full-review-lean.txt")
        rocq("CubicReview", r"Unable to unify\s+[^\n]*-1 # 4194304[^\n]*\s+with [^\n]*this := 0;",
             report / "summary-full-review-rocq.txt")
        # Iterating this JSON object's keys used to reproduce the genuine list verbatim.
        submitted["residual_ceilings"] = dict.fromkeys(submitted["residual_ceilings"])
        external.write_text(json.dumps(submitted))
        run([sys.executable, CUBIC_CLIENT / "translate.py", external, clients],
            reject=r"ValueError: residual_ceilings must be an array of 4 values",
            report=report / "summary-object.txt")
        print("Exact external cubic summaries and JSON array validation checked.", flush=True)
    (report / "PASS").write_text("Both provers compiled, audited and replayed all listed targets.\n")
    print(f"PASS   {report}", flush=True)


if __name__ == "__main__":
    main()
