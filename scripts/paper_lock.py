"""Bind the published lifetime PDF to its manuscript and checked Lean consumers."""
import argparse
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LOCK = ROOT / "paper/lifetime-lock.json"
ROOTS = (
    "clients/lifetime/LifetimeReview.lean",
    "clients/lifetime/lean/ObliqueShear.lean",
    "clients/lifetime/release/MeasuredShear.lean",
    "clients/lifetime/EvaluatorSmoke.lean",
    "clients/lifetime/TrialCodeReview.lean",
    "clients/lifetime/MeshReview.lean",
    "clients/lifetime/SearchReview.lean",
)
PRINT = (
    "paper/lifetime-observable.rst", "paper/lifetime-observable.pdf",
    "paper/build-lifetime.sh", "paper/lean-links.lua",
)
PACKAGE = ("formal/lean-toolchain", "formal/lake-manifest.json", "formal/lakefile.toml")
IMPORT = re.compile(r"^import (Toromi(?:\.\w+)*)\s*$", re.MULTILINE)


def snapshot():
    seen = set()
    pending = list(ROOTS)
    while pending:
        path = pending.pop()
        if path not in seen:
            seen.add(path)
            for module in IMPORT.findall((ROOT / path).read_text()):
                pending.append("formal/" + module.replace(".", "/") + ".lean")
    files = sorted(seen.union(PRINT, PACKAGE))
    return {path: hashlib.sha256((ROOT / path).read_bytes()).hexdigest() for path in files}


def declaration_client():
    """Resolve each printed Lean name under the namespace specified in the appendix."""
    paper = (ROOT / "paper/lifetime-observable.rst").read_text()
    appendix = paper.split("Checking the statements\n", 1)[1]
    names = re.findall(r"`([A-Za-z][\w.]*)`_", appendix)
    if not names:
        raise ValueError("no Lean declarations in the paper appendix")
    checks = []
    for name in names:
        full = name if name.startswith("LifetimeClient.") else "Toromi.Lifetime." + name
        checks.append("#check " + full)
    return "\n".join(["import Toromi.Lifetime", "import Toromi.Client.LifetimeOblique", *checks, ""])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="record the reviewed source and PDF")
    args = parser.parse_args()
    current = snapshot()
    if args.write:
        LOCK.write_text(json.dumps(current, indent=2) + "\n")
    else:
        locked = json.loads(LOCK.read_text())
        changed = sorted(k for k in locked.keys() | current.keys() if locked.get(k) != current.get(k))
        if changed:
            raise SystemExit("Paper lock differs at\n" + "\n".join(changed))
    print(f"Lifetime manuscript, PDF, toolchain and checked import closure agree ({len(current)} files).")


if __name__ == "__main__":
    main()
