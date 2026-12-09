#!/usr/bin/env python3
"""Recompute the two certificates in exact arithmetic and compare every row."""
import argparse
import json
import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from fourier import C, ZERO, energy_rate, negative, real_pair, rhs, spectrum, sq

EX, EY, SELECTED, NEW = (1, 0, 0), (0, 1, 0), (1, 1, 0), (2, 1, 0)


def paired_order(table):
    seen = set()
    for k in table:
        for j in (k, negative(k)):
            if j in table and j not in seen:
                seen.add(j)
                yield j


def rows(table):
    return [[list(k), *[[str(c.re), str(c.im)] for c in table[k]]] for k in paired_order(table)]


def episode(sign):
    u = {}
    u.update(real_pair(EX, (C(), C(4), C())))
    u.update(real_pair(EY, (C(), C(), C(0, F(-sign, 2)))))
    u.update(real_pair(SELECTED, (C(), C(), C(F(1, 2)))))
    a = rhs(u)
    energies = spectrum(u)
    cosine = 2 * u[SELECTED][2].re
    cosine_rate = 2 * a[SELECTED][2].re
    return {
        "sign": sign,
        "field": rows(u),
        "spectrum": [[list(k), str(energies[k])] for k in paired_order(u)],
        "rhs": rows(a),
        "energy": str(sum(energies.values())),
        "dissipation": str(sum(2 * sq(k) * e for k, e in energies.items())),
        "cosine": str(cosine),
        "cosine_rate": str(cosine_rate),
        "selected_rate": str(cosine * cosine_rate / 2),
        "new_sine": str(-2 * u.get(NEW, ZERO)[2].im),
        "new_sine_rate": str(-2 * a[NEW][2].im),
        "total_rate": str(energy_rate(u, a)),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="print freshly computed certificate")
    args = parser.parse_args()
    pair = {"format": "toromi.phase-pair.v1", "states": [episode(-1), episode(1)]}
    if args.json:
        print(json.dumps(pair, separators=(",", ":")))
        return
    if pair != json.loads((HERE / "pair.json").read_text()):
        raise SystemExit("FAIL: exact calculation differs from pair.json")
    print("sign  E     D     cosine rate  selected energy rate  new sine rate  total rate")
    for s in pair["states"]:
        print(f"{s['sign']:+4}  {s['energy']:5} {s['dissipation']:5} {s['cosine_rate']:>11}"
              f" {s['selected_rate']:>21} {s['new_sine_rate']:>14} {s['total_rate']:>11}")


if __name__ == "__main__":
    main()
