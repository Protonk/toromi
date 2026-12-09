#!/usr/bin/env python3
"""Translate the submitted sparse rows and bounds to prover literals."""
import argparse
import json
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
syntax = run_path(str(HERE.parent / "three-shear" / "translate.py"))
rational = syntax["rational"]
literals = syntax["literals"]
FIXTURES = HERE.parents[1] / "experiments/produced-mode/corruptions.json"
SCALARS = ("initial_l2", "initial_h3", "clock", "interaction_duration", "existence_duration",
           "weighted_bound", "gain_per_time", "tagged_rate_floor")


def corrupt(doc, op):
    if op["kind"] == "zero-initial-l2":
        doc["initial_l2"] = "0"
    elif op["kind"] == "remove-row":
        doc[op["table"]] = [row for row in doc[op["table"]] if row[0] != op["key"]]
    elif op["kind"] == "drop-ordered-term":
        doc["ordered"][op["index"]] = "0"
    elif op["kind"] == "flip-center-pair":
        k = op["key"]
        for key, *v in doc["center"]:
            if key in (k, [-i for i in k]):
                for z in v:
                    z[:] = [str(-literals.rational(x)) for x in z]
    elif op["kind"] == "use-lifespan-for-interaction":
        doc["interaction_duration"] = doc["existence_duration"]
    else:
        raise ValueError("unknown fixture operation")


def emit(doc, directory, fault):
    if set(doc) != {"format", "center", "residual", "ordered", "first_signed", *SCALARS} or (
            doc["format"] != "toromi.produced-mode.v1" or len(doc["ordered"]) != 5 or
            len(doc["first_signed"]) != 2):
        raise ValueError("expected a produced-mode certificate and five ordered readings")
    lean = ["import Toromi.ProducedMode", "namespace Toromi.SuccessorData",
            "set_option maxRecDepth 32768"]
    rocq = ["From Stdlib Require Import List ZArith QArith Qcanon.",
            "From Toromi Require Import Fourier ProducedMode.", "Import ListNotations."]

    def define(name, lt, rt, l, r):
        lean.append(f"def {name} : {lt} := {l}")
        rocq.append(f"Definition {name} : {rt} := {r}.")

    for name in ("center", "residual"):
        ll, rr = syntax["table"](doc[name])
        parts = []
        for i in range(0, len(ll), 24):
            part = f"{name}Part{i//24}"
            define(part, "Poly", "poly", "[\n" + ",\n".join(ll[i:i+24]) + "]",
                   "[\n" + ";\n".join(rr[i:i+24]) + "]")
            parts.append(part)
        joined = " ++ ".join(parts) or "[]"
        define(name, "Poly", "poly", joined, joined)
    for name in ("ordered", "first_signed"):
        l, r = zip(*(rational(x) for x in doc[name]))
        define(name, "List ℚ", "list Qc", "[" + ",".join(l) + "]", "[" + ";".join(r) + "]")
    for name in SCALARS:
        define(name, "ℚ", "Qc", *rational(doc[name]))
    if fault is not None:
        define("fault", "Nat", "nat", str(fault), f"{fault}%nat")
    lean.append("end Toromi.SuccessorData")
    directory.mkdir(parents=True, exist_ok=True)
    for ext, lines in (("lean", lean), ("v", rocq)):
        (directory / f"SuccessorData.{ext}").write_text("\n\n".join(lines) + "\n")


if __name__ == "__main__":
    fixtures = json.loads(FIXTURES.read_text())
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("certificate", type=Path)
    ap.add_argument("directory", type=Path)
    ap.add_argument("--corrupt", choices=list(fixtures))
    args = ap.parse_args()
    data = json.loads(args.certificate.read_text(), object_pairs_hook=literals.unique_members)
    fault = None
    if args.corrupt:
        op = fixtures[args.corrupt]
        corrupt(data, op)
        fault = op["check"]
    emit(data, args.directory, fault)
