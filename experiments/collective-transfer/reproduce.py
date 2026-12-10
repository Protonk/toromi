#!/usr/bin/env python3
"""Complete Toromi convolution and independent weak contractions for the shell trial."""
from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from fourier import C, ZERO, advection, combine, energy_rate, laplacian, real_pair, rhs, scale, spectrum, sq, wave_dot

H = 4
STEP = F(1, 2**18)
ETA = F(1, 64)
AXIS = (1, 0, 0)
TARGET = (4, 2, 2)
DIRECTION = (1, -1, -1)


def cosine(key, polarization):
    assert sum(k*a for k, a in zip(key, polarization)) == 0
    return real_pair(key, tuple(C(F(a)/2) for a in polarization))


def shell(field, floor):
    return {k: a for k, a in field.items() if floor**2 <= sq(k) < 4*floor**2}


def order_cost(field, weight=lambda k: 1):
    return sum(weight(k)*sum(abs(z.re)+abs(z.im) for z in v) for k, v in field.items())


def weak_sine(left, right, k, d):
    """Weak stress against d sin(k·x); derivative and pressure leave the inputs."""
    assert sum(x*y for x, y in zip(k, d)) == 0
    return sum((wave_dot(k, a)*wave_dot(d, right[partner])).re for p, a in left.items()
               if (partner := tuple(x-y for x, y in zip(k, p))) in right)


def partition(w, v, floor, k, d):
    a = combine(w, v)
    assert set(w).isdisjoint(v)
    direct = shell(combine(advection(w, v), advection(v, w)), floor)
    rest = shell(advection(v, v), floor)
    total = shell(advection(a, a), floor)
    assert not shell(advection(w, w), floor) and total == combine(direct, rest)
    for field, expected in ((direct, weak_sine(w, v, k, d)+weak_sine(v, w, k, d)),
                            (rest, weak_sine(v, v, k, d)), (total, weak_sine(a, a, k, d))):
        assert -wave_dot(d, field.get(k, ZERO)).im == expected
    return direct, rest, total


def check_supplied_snapshot():
    k = (8, 4, 4)
    w = cosine(AXIS, (0, 1, 0))
    spectra = []
    for sign in (1, -1):
        v = combine(cosine((7, 4, 4), (1, -F(7, 8), -F(7, 8))),
                    cosine((4, 4, 0), (1, -1, 0)), cosine((4, 0, 4), (sign, 0, -sign)))
        direct, rest, total = partition(w, v, 8, k, DIRECTION)
        reads = tuple(-wave_dot(DIRECTION, field[k]).im for field in (direct, rest, total))
        assert reads == (F(5, 2), 4*sign, F(5, 2)+4*sign)
        assert energy_rate(direct, direct) == F(4151, 408)
        a = combine(w, v)
        assert energy_rate(a, a) == F(241, 64)
        spectra.append(spectrum(a))
        print("supplied snapshot", sign, "direct, rest, total", *reads)
    assert spectra[0] == spectra[1]


def trial(sign):
    q, r = (2, 2, 0), (2, 0, 2)
    w = cosine(AXIS, (0, 1, 0))
    qpair = cosine(q, (0, 0, 1))
    rpair = cosine(r, (0, sign, 0))
    v = combine(qpair, rpair)
    # Differential of the complete weak remainder around its q cosine.
    linear = weak_sine(qpair, rpair, TARGET, DIRECTION) + weak_sine(rpair, qpair, TARGET, DIRECTION)
    assert linear == -sign
    assert weak_sine(rpair, rpair, TARGET, DIRECTION) == 0
    upper_key = tuple(i + j for i, j in zip(TARGET, q))
    upper = cosine(upper_key, (2, -3, 0))
    assert weak_sine(qpair, upper, TARGET, DIRECTION) + weak_sine(upper, qpair, TARGET, DIRECTION) == 2
    a = combine(w, v)
    assert not shell(a, H)
    mixed, rest, total = partition(w, v, H, TARGET, DIRECTION)
    assert not mixed and len(rest) == 2
    assert -wave_dot(DIRECTION, total[TARGET]).im == -sign
    assert energy_rate(total, total) == F(2, 3)
    assert energy_rate(a, a) == F(3, 2) and sum(2*sq(k)*e for k, e in spectrum(a).items()) == F(17, 2)
    assert order_cost(a, lambda k: 2**sum(map(abs, k))) == 34
    j = rhs(a)
    defect1 = scale(-1, combine(laplacian(j), advection(a, j), advection(j, a)))
    defect2 = scale(-1, advection(j, j))
    assert (len(j), len(defect1), len(defect2)) == (12, 28, 34)
    squares = tuple(energy_rate(f, f) for f in (j, defect1, defect2))
    assert squares == (F(397, 6), F(53541841, 10098), F(14038310482, 4528953))
    assert squares[0] < 9**2 and squares[1] < 73**2 and squares[2] < 56**2
    assert tuple(order_cost(f, lambda k: sum(map(abs, k))) for f in (a, j)) == (9, 89)
    print("scale trial", sign, "raw sine rate", -wave_dot(DIRECTION, total[TARGET]).im,
          "squared stationary and affine residual layers", *squares)
    return spectrum(a)


def margins():
    # h and eta were frozen in design.md. All scalar estimates below are exact.
    assert 34 + 68**2*F(1, 512) < 68  # restart lifespan
    assert 9+89*STEP < 10 and 9*10*STEP+9 < 10
    assert 73+56*STEP < 74 and 10*38*STEP+74 < 2*38
    assert 2*(STEP+38*STEP**2) < ETA
    # sqrt(24)*sqrt(2)/2 < 7/2 for the unit sine test.
    assert F(7, 2)*(2+10*STEP)*10 < 71
    # 2H*sqrt(2)*(||v0||+10h+||w0||)*10 < 195.
    assert 8*F(99, 70)*(1+10*STEP+F(71, 100))*10 < 195
    assert F(4, 5)*(1-24*STEP)-F(71, 2)*STEP > 0
    print("critical shell upper bound", 2*(STEP+38*STEP**2), "<", ETA)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_supplied_snapshot()
    assert trial(1) == trial(-1)
    # Low-low can reach the shell if scale separation is dropped.
    lows = combine(cosine((1, 0, 0), (0, 1, 0)), cosine((0, 1, 0), (0, 0, 1)))
    assert shell(advection(lows, lows), 1)[(1, 1, 0)][2].im == -F(1, 4)
    margins()
