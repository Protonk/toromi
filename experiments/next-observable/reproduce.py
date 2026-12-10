#!/usr/bin/env python3
"""Exact coefficients for the sine reading at (3,2,2) and its two fresh witnesses."""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path
import sys

EPISODES = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(EPISODES))
from fourier import (C, ZERO, advection, add_mode, combine, energy_rate, laplacian,
                     negative, project, real_pair, scale, spectrum, sq, wave_dot)

shear = run_path(str(EPISODES / "three-shear/reproduce.py"))
N, M, P = (2, 2, 2), (3, 2, 2), (4, 2, 2)
AXIS = (1, 0, 0)
C_DIR = (0, 1, -1)
TAU = F(1, 2**15)
STEP = TAU**3
END = TAU + STEP
UPPER = F(1, 32000)


def sine_reading(field):
    _, y, z = field.get(M, ZERO)
    return z.im - y.im


def cosine_reading(field):
    _, y, z = field.get(N, ZERO)
    return y.re - z.re


def weak(left, right, key):
    """Coefficient of (key·left)(c·right), formed without advection or projection."""
    result = C()
    for p, u in left.items():
        q = tuple(k - j for k, j in zip(key, p))
        if q in right:
            result += wave_dot(key, u) * wave_dot(C_DIR, right[q])
    return result


def cosine(key):
    return real_pair(key, tuple(C(F(x, 2)) for x in C_DIR))


def flip(field):
    return {k: tuple(x.scale(-1) for x in v) if k in (N, negative(N)) else v
            for k, v in field.items()}


def evaluate(layers, t):
    return combine(*(scale(t**j, layer) for j, layer in enumerate(layers)))


def reference():
    jets = [shear["shears"](2)]
    for j in range(3):
        terms = [advection(jets[i], jets[j-i]) for i in range(j+1)]
        jets.append(scale(F(1, j+1), combine(laplacian(jets[j]), *terms)))
    nonlinear = []
    residual = []
    for j in range(7):
        pairs = [(jets[i], jets[j-i]) for i in range(4) if 0 <= j-i < 4]
        layer = combine(*(advection(left, right) for left, right in pairs))
        assert sine_reading(layer) == sum(weak(left, right, M).re for left, right in pairs)
        assert cosine_reading(layer) == sum(weak(left, right, N).im for left, right in pairs)
        nonlinear.append(sine_reading(layer))
        derivative = scale(j+1, jets[j+1]) if j < 3 else {}
        viscous = laplacian(jets[j]) if j < 4 else {}
        residual.append(combine(derivative, scale(-1, combine(viscous, layer))))
    return jets, residual, nonlinear


def projected_test(initial):
    # Multiply (m(c·a)+c(m·a)) by cos(m·x), then project at each OUTPUT key.
    raw = {}
    for p, u in initial.items():
        mc, cc = wave_dot(M, u), wave_dot(C_DIR, u)
        vector = tuple((cc.scale(m) + mc.scale(c)).scale(F(1, 2)) for m, c in zip(M, C_DIR))
        for shift in (M, negative(M)):
            add_mode(raw, tuple(i+j for i, j in zip(p, shift)), vector)
    test = {k: project(k, u) for k, u in raw.items()}
    # Exercise each component against a transverse cosine from the other construction.
    for k, u in test.items():
        for j in range(3):
            unit = tuple(C(F(int(i == j), 2)) for i in range(3))
            direction = real_pair(k, project(k, unit))
            actual = sine_reading(combine(advection(initial, direction), advection(direction, initial)))
            assert C(actual) == u[j]
    return test


def witnesses(jets, f):
    center = evaluate(jets, TAU)
    g = [1, -1, F(1, 4), F(17, 12)]
    assert [2*v.get(AXIS, ZERO)[1].re for v in jets] == g
    assert all(not set(v).intersection((N, M, P, (2, 0, 0), (6, 4, 4))) for v in jets)
    for k in (N, P):
        mode = cosine(k)
        mixed = [combine(advection(v, mode), advection(mode, v)) for v in jets]
        assert [sine_reading(v) for v in mixed] == g
        assert [cosine_reading(v) for v in mixed] == [0]*4
        assert [weak(v, mode, M).re + weak(mode, v, M).re for v in jets] == g

    # Lean's second witness proof uses the affine path v + s V'(tau).
    slope = combine(*(scale(j*TAU**(j-1), jets[j]) for j in range(1, 4)))
    curvature = advection(slope, slope)
    assert shear["norm"](curvature) <= 1000
    fields = []
    for sign in (1, -1):
        offset = combine(scale(F(1, 32), cosine(N)), scale(F(sign, 8), cosine(P)))
        assert not advection(offset, offset)
        assert energy_rate(offset, offset) == F(17, 1024) < F(1, 6)**2
        delta = laplacian(offset)
        assert energy_rate(delta, delta) < 16
        assert shear["norm"](offset, lambda k: sum(map(abs, k))) <= 3
        v = combine(center, scale(TAU**4, offset))
        assert shear["norm"](v, lambda k: 2**sum(map(abs, k))) < 9
        assert sine_reading(v) == 0 and cosine_reading(v) == TAU**4/32
        acceleration = advection(v, v)
        defect0 = combine(slope, scale(-1, combine(laplacian(v), acceleration)))
        slope_cross = combine(advection(v, slope), advection(slope, v))
        assert shear["norm"](defect0) <= F(1, 10**9)
        assert shear["norm"](combine(laplacian(slope), slope_cross)) <= 1000
        assert abs(sine_reading(slope_cross)) <= F(1, 10**7)
        assert cosine_reading(acceleration) == weak(center, center, N).im
        expected = sum(a*TAU**j for j, a in enumerate(f))
        expected += TAU**4*(F(1, 32) + F(sign, 8))*sum(a*TAU**j for j, a in enumerate(g))
        assert sine_reading(acceleration) == weak(v, v, M).re == expected
        assert sign*expected > TAU**4/16
        fields.append(v)
        print("fresh sign", sign, "complete rate / tau^4", expected / TAU**4)
    assert spectrum(fields[0]) == spectrum(fields[1]) and fields[0][N] == fields[1][N]

    # Uniform margins on the two fresh flows, with W(t) = V(t) + tau^4 D.
    # The relative-energy kernel is <= 2, since exp(x) <= 1/(1-x) for 0 <= x < 1.
    assert F(4) + F(5, 6) + 3*F(5, 4) < 9 and 9*TAU <= 1
    assert 6*STEP < F(1, 2) and END < 2*TAU
    assert 2*107*(2*TAU)**3*STEP <= 1728*TAU**6
    assert 1728*TAU**6 <= 1 and 12*1728*TAU**6 < TAU**4/1000
    assert f[4]+f[5]*UPPER >= F(1, 50) and f[4]+f[6]*UPPER**2 <= F(1, 40)
    assert 1-UPPER > F(99, 100) and 1+UPPER**2/4+17*UPPER**3/12 < F(101, 100)
    assert END**4 < F(101, 100)*TAU**4
    assert F(1, 50) + F(5, 32)*F(99, 100) - F(1, 1000) >= F(1, 16)
    assert F(101, 100*40) - F(3, 32)*F(99, 100) + F(1, 1000) <= -F(1, 16)
    assert 1-17*STEP >= F(1, 2) and 1-17*END >= F(1, 2)
    print("both signed rate margins hold throughout the fresh window; Y gains s*tau^4/32")


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    jets, residual, f = reference()
    assert f == [0, 0, 0, 0, F(73, 3456), -F(191, 3456), F(469, 6912)]
    assert [len(r) for r in residual] == [0, 0, 0, 146, 250, 388, 556]
    for r, b in zip(residual[3:], (105, 64, 95, 100)):
        assert energy_rate(r, r) < b*b
    for v, b in zip(jets, (F(123, 100), F(649, 200), 8, 15)):
        assert energy_rate(v, v) < b*b
    print("reference sine rate, degrees 4, 5, 6:", *f[4:])
    test = projected_test(jets[0])
    assert len(test) == 12 and all(not set(test).intersection(v) for v in jets)
    for flipped, beta in ((False, F(1151, 16128)), (True, -F(2875, 48384))):
        w = flip(test) if flipped else test
        assert all(wave_dot(k, v) == C() for k, v in w.items())
        assert energy_rate(laplacian(w), laplacian(w)) == 3664
        assert sum(2*sq(k)*v for k, v in spectrum(w).items()) == F(655, 4)
        prices = [-energy_rate(w, r) for r in residual[3:]]
        # The weak differential uses both input orders and is evaluated on the full residual.
        for r, price in zip(residual[3:], prices):
            direction = flip(r) if flipped else r
            assert -price == weak(jets[0], direction, M).re + weak(direction, jets[0], M).re
        assert prices[0] == 4*beta
        assert sum(abs(v)*UPPER**j for j, v in enumerate(prices[1:])) <= 1
        leading = f[4] + beta
        if flipped:
            assert leading + 1180*UPPER < -F(1, 1024)
        else:
            assert leading - 1180*UPPER > F(1, 20)
        print("flipped" if flipped else "original", "signed residual:", *prices, "leading rate:", leading)
    assert END < UPPER and 105 + 64*UPPER + 95*UPPER**2 + 100*UPPER**3 < 106
    assert 106 + 135*UPPER < 108 and F(649, 200) + 8*UPPER + 15*UPPER**2 < F(13, 4)
    assert 27*UPPER**3 < F(1, 100) and (61 + 23*F(251, 100))*27+1 <= 3210
    assert 3*(F(13, 2)+F(1, 100))*27 <= 530
    assert 530 + 642 + 1 <= 1180
    witnesses(jets, f)


if __name__ == "__main__":
    main()
