#!/usr/bin/env python3
"""Reconstruct the endpoint, its full defect, and the ordered receiver readings."""
import argparse
from fractions import Fraction
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
shears = runpy.run_path(str(HERE.parent / "three-shear/reproduce.py"))
from fourier import ZERO, advection, combine, negative, rhs, scale, spectrum

TAU = Fraction(1, 32768)
PRODUCED = (1, 1, 2)
OUTPUT = (1, 2, 2)


def read(field):
    _, y, z = field.get(OUTPUT, ZERO)
    return y.im - z.im


def reconstruct():
    (a, j1, half_j2), _ = shears["jets"](2)
    center = combine(a, scale(TAU, j1), scale(TAU**2, half_j2))
    pair = {k: v for k, v in center.items() if k in (PRODUCED, negative(PRODUCED))}
    rest = {k: v for k, v in center.items() if k not in pair}
    orders = [(pair, rest), (rest, pair), (pair, pair), (rest, rest), (center, center)]
    readings = [read(advection(left, right)) for left, right in orders]
    defect = scale(-1, rhs(center))
    epsilon = Fraction(1264, 3) * TAU**3
    radius = 32**3 * epsilon + Fraction(16 * 33**3, 2**33)
    document = dict(format="toromi.produced-mode.v1", center=shears["rows"](center),
                    residual=shears["rows"](defect), ordered=list(map(str, readings)),
                    initial_l2=str(epsilon), initial_h3=str(radius), clock=str(TAU),
                    interaction_duration=str(TAU**3), existence_duration=str(2*TAU),
                    weighted_bound="16", first_signed=list(map(str, (TAU**2/8-epsilon, TAU**2/8+epsilon))),
                    gain_per_time=str(TAU**2/64), tagged_rate_floor=str(TAU**2/10))
    return document, center, pair, rest, readings


def routes(center):
    for p, v in sorted(center.items()):
        q = tuple(n - m for n, m in zip(OUTPUT, p))
        if q in center:
            value = read(advection({p: v}, {q: center[q]}))
            yield p, q, value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--routes", action="store_true", help="print each existing ordered pair")
    args = parser.parse_args()
    document, center, pair, rest, readings = reconstruct()
    candidate = shears["serialize"](document)
    path = HERE / "successor.json"
    if args.write:
        path.write_text(candidate)
    elif path.read_text() != candidate:
        raise SystemExit("reconstruction differs from successor.json")

    flipped = combine(rest, scale(-1, pair))
    assert spectrum(flipped) == spectrum(center)
    assert read(advection(flipped, flipped)) < 0 < readings[-1]
    assert sum(readings[:-1]) == readings[-1] == sum(v for _, _, v in routes(center))
    print("signed modes in the center and its complete residual",
          len(document["center"]), len(document["residual"]))
    print("ordered readings divided by tau squared", *(v/TAU**2 for v in readings))
    if args.routes:
        for p, q, v in routes(center):
            print(p, q, v)


if __name__ == "__main__":
    main()
