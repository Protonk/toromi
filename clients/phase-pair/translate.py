#!/usr/bin/env python3
"""Translate data literals only. Review.lean and Review.v contain the fixed goals."""
import argparse
import json
import re
from fractions import Fraction
from pathlib import Path

SCALARS = ("energy", "dissipation", "cosine", "cosine_rate", "selected_rate",
           "new_sine", "new_sine_rate", "total_rate")
FIXTURES = Path(__file__).resolve().parents[2] / "experiments/phase-pair/corruptions.json"


def rational(value):
    if type(value) is not str or not re.fullmatch(r"-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*)?", value):
        raise ValueError(f"expected a rational string, got {value!r}")
    f = Fraction(value)
    if str(f) != value:
        raise ValueError(f"expected the reduced form {f}")
    return f


def wave(key):
    if type(key) is not list or len(key) != 3 or not all(type(x) is int for x in key):
        raise ValueError(f"invalid wavevector {key!r}")
    return key


def read_rows(rows, is_spectrum):
    if type(rows) is not list:
        raise ValueError("mode table must be a list")
    result = []
    seen = set()
    for row in rows:
        if type(row) is not list or len(row) != (2 if is_spectrum else 4):
            raise ValueError("invalid mode row")
        k = wave(row[0])
        if tuple(k) in seen:
            raise ValueError(f"duplicate key {k}")
        seen.add(tuple(k))
        if is_spectrum:
            result.append((k, rational(row[1])))
        else:
            value = []
            for c in row[1:]:
                if type(c) is not list or len(c) != 2:
                    raise ValueError("expected [real part, imaginary part]")
                value.append(tuple(map(rational, c)))
            result.append((k, value))
    return result


def emit(state, sign):
    if set(state) != {"sign", "field", "rhs", "spectrum", *SCALARS} or type(state["sign"]) is not int or state["sign"] != sign:
        raise ValueError("invalid state or family label")
    def lean_q(f):
        return f"({f.numerator} / {f.denominator} : ℚ)"
    def rocq_q(f):
        return f"(Q2Qc (({f.numerator})#{f.denominator}))"
    def mode_rows(rows, scalar):
        lean, rocq = [], []
        for k, v in read_rows(rows, scalar):
            lk = "⟨" + ", ".join(map(str, k)) + "⟩"
            rk = "(K " + " ".join(f"({x})" for x in k) + ")"
            if scalar:
                lean.append(f"({lk}, {lean_q(v)})")
                rocq.append(f"({rk}, {rocq_q(v)})")
            else:
                lc = ["⟨" + lean_q(a) + ", " + lean_q(b) + "⟩" for a, b in v]
                rc = ["(C " + rocq_q(a) + " " + rocq_q(b) + ")" for a, b in v]
                lean.append(f"⟨{lk}, ⟨" + ", ".join(lc) + "⟩⟩")
                rocq.append(f"M {rk} (V " + " ".join(rc) + ")")
        return ("[\n    " + ",\n    ".join(lean) + "]", "[\n    " + ";\n    ".join(rocq) + "]")
    tables = [mode_rows(state[key], key == "spectrum") for key in ("field", "spectrum", "rhs")]
    scalars = [rational(state[key]) for key in SCALARS]
    name = "plus" if sign == 1 else "minus"
    lean_args = [l for l, _ in tables] + list(map(lean_q, scalars))
    rocq_args = [r for _, r in tables] + list(map(rocq_q, scalars))
    return (f"def {name} : Datum := ⟨" + ",\n  ".join(lean_args) + "⟩\n",
            f"Definition {name} := D " + "\n  ".join(rocq_args) + ".\n")


def unique_members(items):
    result = {}
    for k, v in items:
        if k in result:
            raise ValueError(f"duplicate JSON member {k}")
        result[k] = v
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--corrupt", choices=list(json.loads(FIXTURES.read_text())))
    args = parser.parse_args()
    doc = json.loads(args.certificate.read_text(), object_pairs_hook=unique_members)
    if set(doc) != {"format", "states"} or doc["format"] != "toromi.phase-pair.v1" or len(doc["states"]) != 2:
        raise ValueError("expected a toromi.phase-pair.v1 certificate with two states")
    if args.corrupt:
        for *path, value in json.loads(FIXTURES.read_text())[args.corrupt]:
            target = doc["states"][0]
            for step in path[:-1]:
                target = target[step]
            if value is None:
                del target[path[-1]]
            else:
                target[path[-1]] = value
    blocks = [emit(state, sign) for state, sign in zip(doc["states"], (-1, 1))]
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "Inputs.lean").write_text("import Toromi.Client.Certificate\n\nnamespace Toromi.Client\n\n"
        + "\n".join(l for l, _ in blocks) + "\nend Toromi.Client\n")
    (args.output / "Inputs.v").write_text("From Stdlib Require Import List ZArith QArith Qcanon.\n"
        "From Toromi Require Import Fourier.\nFrom Toromi.Client Require Import Certificate.\n"
        "Import ListNotations.\n\n" + "\n".join(r for _, r in blocks))


if __name__ == "__main__":
    main()
