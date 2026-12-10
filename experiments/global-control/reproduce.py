#!/usr/bin/env python3
"""Rebuild lattice multiplicities by polynomial convolution and audit control margins."""
from collections import Counter
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
from runpy import run_path

EPISODES = Path(__file__).resolve().parents[1]


def squared_lengths(radius, vertical_step):
    horizontal = Counter(x*x for x in range(-radius, radius + 1))
    vertical = Counter((vertical_step*j)**2 for j in range(-(radius//vertical_step),
                                                          radius//vertical_step + 1))
    plane = Counter()
    for qx, nx in horizontal.items():
        for qy, ny in horizontal.items():
            plane[qx + qy] += nx*ny
    box = Counter()
    for qxy, nxy in plane.items():
        for qz, nz in vertical.items():
            box[qxy + qz] += nxy*nz
    assert box.pop(0) == 1
    return box


def lattice():
    r, den = 48, 10**10
    box = squared_lengths(r, 2)
    rounded = sum(n*(-(-den//(q*q))) for q, n in box.items())
    assert (sum(box.values()), rounded) == (461040, 85034866276)
    assert [box[q] for q in (1, 2, 4)] == [4, 4, 6]
    cutoff = Q(rounded, den) + Q(17, r)
    discount = sum(box[q]*(Q(1, q*q) - Q(1, q*q+4*q)) for q in (1, 2, 4))
    assert cutoff < Q(89, 10) and Q(89, 10) - discount == Q(1163, 240) < 5
    ordinary = sum(Q(count, q*q) for q, count in squared_lengths(1, 1).items())
    assert ordinary == Q(89, 9) > 9
    print("Half-period finite box:", sum(box.values()), "nonzero signed keys; upper numerator", rounded)
    print("With tail:", cutoff, "; shifted sum <", Q(89, 10)-discount)
    print("Ordinary lattice, first shell alone:", ordinary)


def constant_density():
    # Fourier rows of the diagonal tensor diag(cos x, sin x, 0).
    # Its Frobenius density has only the zero output, though the input mean is zero.
    coeff = {1: ((Q(1, 2), 0), (0, Q(-1, 2))),
             -1: ((Q(1, 2), 0), (0, Q(1, 2)))}
    density = {}
    for p, a in coeff.items():
        for q, b in coeff.items():
            re, im = density.get(p+q, (0, 0))
            for (ar, ai), (br, bi) in zip(a, b):
                re, im = re+ar*br-ai*bi, im+ar*bi+ai*br
            density[p+q] = re, im
    assert {k: v for k, v in density.items() if v != (0, 0)} == {0: (1, 0)}
    print("Two-entry matrix: its entire squared density is at the zero output")


def margins():
    theta = Q(199, 200)
    assert Q(89, 90) < theta**2
    exp_lower = sum(Q(11, 2)**i / factorial(i) for i in range(11))
    integrated = 3*(Q(11, 2)-theta)/theta**2
    assert exp_lower > 200 and integrated == Q(540600, 39601) < 15
    log_price = sum(Q(19, 4)**i / factorial(i) for i in range(10))
    assert log_price > Q(201, 2) and Q(600, 199)*Q(19, 4) < 15
    assert 5*(15 + 4*Q(3, 4)) == 90
    incoming = 41*Q(782, 32000**4)+Q(144, 2**65)
    assert 26*64 < 41**2 and incoming < Q(1, 2**44)
    amplification = Q(3**25, 2**44)
    assert Q(5, 18)*90 == 25 and Q(101, 100)*amplification < Q(1, 20)
    assert Q(8, 7)**8 < 3
    assert 2*90+2*Q(1, 20) < 181
    print("Integrated H2² <", integrated, "; integrated reference W0² < 90")
    print("Incoming W−1 upper price:", incoming, "; perturbation cap <", amplification)


def initial_shear():
    import sys
    sys.path.insert(0, str(EPISODES))
    from fourier import sq
    field = run_path(str(EPISODES / "three-shear/reproduce.py"))["shears"](2)
    squared = {k: sum(c.re**2+c.im**2 for c in u) for k, u in field.items()}
    assert all(k[2] % 2 == 0 for k in field)
    assert sum(squared.values()) == Q(3, 2)
    assert sum(sq(k)*e for k, e in squared.items()) == 3
    assert all(e == Q(1, 4) for e in squared.values())
    assert sum(Q(1, 2*max(abs(j) for j in k)) for k in field) == Q(5, 2)
    print("Native datum: L2²=3/2, H1²=3, W−1=5/2")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    initial_shear()
    constant_density()
    lattice()
    margins()
