#!/usr/bin/env python3
"""Translate canonical submitted rows into data literals for the two independent reviewers."""
import argparse
import json
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
syntax = run_path(str(HERE.parent / "three-shear/translate.py"))
literals = syntax["literals"]
SCALARS = ("tau", "end_time", "reference_size", "gradient", "defect", "error",
           "rate_error", "rate_lower", "rate_upper", "velocity_lower", "velocity_upper")
LISTS = {"ordered_rate": 16, "rate": 7, "cubic_split": 3, "residual_ceilings": 4}
FAULTS = json.loads((HERE.parents[1] / "experiments/cubic-continuation/corruptions.json").read_text())


def emit(doc, directory):
    if set(doc) != {"format", "jets", "residual", *SCALARS, *LISTS} or doc["format"] != "toromi.cubic-continuation.v1":
        raise ValueError("expected a cubic continuation certificate")
    lean = ["import Toromi.ThreeShear", "namespace Toromi.CubicLiterals", "set_option maxRecDepth 65536"]
    rocq = ["From Stdlib Require Import List ZArith QArith Qcanon.",
            "From Toromi Require Import Fourier ThreeShear.", "Import ListNotations."]

    def define(name, lt, rt, lv, rv):
        lean.append(f"def {name} : {lt} := {lv}")
        rocq.append(f"Definition {name} : {rt} := {rv}.")

    for label, count, prefix in [("jets", 4, "jet"), ("residual", 7, "rho")]:
        if not isinstance(doc[label], list) or len(doc[label]) != count:
            raise ValueError(f"{label} must have {count} time layers")
        for i, rows in enumerate(doc[label]):
            left, right = syntax["table"](rows)
            pieces = []
            for offset in range(0, len(rows), 32):
                name = f"{prefix}{i}Part{offset//32}"
                define(name, "Poly", "poly", "[\n"+",\n".join(left[offset:offset+32])+"]",
                       "[\n"+";\n".join(right[offset:offset+32])+"]")
                pieces.append(name)
            joined = " ++ ".join(pieces) or "[]"
            define(f"{prefix}{i}", "Poly", "poly", joined, joined)
    for name, count in LISTS.items():
        data = doc[name]
        if not isinstance(data, list) or len(data) != count:
            raise ValueError(f"{name} must be an array of {count} values")
        l, r = zip(*(syntax["rational"](x) for x in data))
        define(name, "List ℚ", "list Qc", "["+",".join(l)+"]", "["+";".join(r)+"]")
    for name in SCALARS:
        define(name, "ℚ", "Qc", *syntax["rational"](doc[name]))
    lean.append("end Toromi.CubicLiterals")
    directory.mkdir(parents=True, exist_ok=True)
    for ext, content in [("lean", lean), ("v", rocq)]:
        (directory / f"CubicLiterals.{ext}").write_text("\n\n".join(content)+"\n")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("certificate", type=Path)
    ap.add_argument("directory", type=Path)
    ap.add_argument("--corrupt", choices=FAULTS)
    args = ap.parse_args()
    doc = json.loads(args.certificate.read_text(), object_pairs_hook=literals.unique_members)
    if args.corrupt == "drop-outer-residual-pair":
        k = doc["residual"][6][-1][0]
        doc["residual"][6] = [row for row in doc["residual"][6] if row[0] not in (k, [-x for x in k])]
    elif args.corrupt == "reverse-outer-residual-value":
        for key, *v in doc["residual"][6]:
            if key in ([5, 2, 2], [-5, -2, -2]):
                for comp in v:
                    comp[:] = [str(-literals.rational(x)) for x in comp]
    elif args.corrupt == "omit-competing-rate":
        doc["rate"][3] = doc["cubic_split"][0]
    elif args.corrupt == "use-separate-lifespan":
        doc["end_time"] = str(3*literals.rational(doc["tau"]))
    emit(doc, args.directory)
