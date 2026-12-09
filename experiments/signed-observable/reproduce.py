#!/usr/bin/env python3
"""Recompute the signed work in both examples from the full unforced Fourier operator."""
from fractions import Fraction as F
from pathlib import Path
import runpy

published = runpy.run_path(str(Path(__file__).resolve().parents[1] / "produced-mode/reproduce.py"))
from fourier import C, ZERO, advection, combine, real_pair, rhs, spectrum, wave_dot

tau = published["TAU"]
ell = published["OUTPUT"]
n = (2, 2, 2)
d = tau**3
gamma = d/192


def squared(field):
    return 2*sum(spectrum(field).values())


def rate(field):
    _, y, z = field.get(n, ZERO)
    return y.re-z.re


def routes(field):
    for p, v in sorted(field.items()):
        q = tuple(n_i-p_i for n_i, p_i in zip(n, p))
        if q in field:
            yield p, q, rate(advection({p: v}, {q: field[q]}))


def main():
    shears = published["shears"]
    jet, _ = shears["jets"](2)
    table = [[published["read"](advection(a, b)) for b in jet] for a in jet]
    assert table == [[0, 0, F(1, 4)], [0, -F(1, 8), 0], [F(1, 16), F(9, 16), -F(147, 128)]]
    a, j, h = jet
    k = published["PRODUCED"]
    tag = {q: v for q, v in h.items() if q in (k, tuple(-x for x in k))}
    rest = {q: v for q, v in h.items() if q not in tag}
    split = [published["read"](advection(left, right)) for left, right in
             ((a, tag), (tag, a), (a, rest), (j, j), (rest, a))]
    assert split == [F(1, 4), -F(1, 16), 0, -F(1, 8), F(1, 8)]
    assert all(ell not in row and (0, 0, 0) not in row for row in jet)
    assert [shears["norm"](row, lambda k: sum(map(abs, k))) for row in jet] == [4, 21, F(163, 2)]
    assert [shears["norm"](row) for row in jet] == [3, 10, 29]
    assert squared(jet[0]) == F(3, 2)
    assert F(123, 100)**2 > squared(jet[0])
    assert F(123, 100)+21*tau+F(163, 2)*tau**2 < F(5, 4)
    assert F(9, 2)*(2*F(5, 4)+F(1, 6)) == 12
    assert F(3, 16)-5056*tau == F(17, 512) > F(1, 32)
    print("opening signed rows", [[str(x) for x in row] for row in table])
    _, center, *_ = published["reconstruct"]()
    A = (1-tau/2)**2/2
    assert center[(1, 0, 0)] == (C(), C(A), C()) and (3, 4, 4) not in center
    assert rate(advection(center, center)) == 3*tau**4/16
    for sign in (1, -1):
        z = sign*60*d
        y = z+gamma
        pair = real_pair(ell, (C(0, -2*(y+z)), C(0, y), C(0, z)))
        candidate = combine(center, pair)
        assert published["read"](candidate) == gamma
        assert all(wave_dot(k, v) == C() for k, v in candidate.items())
        assert squared(pair) <= (F(1264, 3)*d)**2
        assert shears["norm"](candidate, lambda k: 2**sum(map(abs, k))) <= 16
        assert squared(candidate) <= F(3, 2)
        assert shears["norm"](candidate, lambda k: sum(map(abs, k))) <= 5
        assert squared(rhs(candidate)) <= 16
        orders = list(routes(candidate))
        complete = rate(advection(candidate, candidate))
        assert len(orders) == 6 and sum(x for _, _, x in orders) == complete
        assert rate(advection(center, pair)) == 2*A*gamma
        assert rate(advection(pair, center)) == A*pair[ell][0].im
        assert complete == 3*tau**4/16-4*A*z
        assert -sign*complete > 119*d
        print("Im z_z / d", z/d, "complete rate / d", complete/d)
        for p, q, x in orders:
            print(" ", p, q, x)
    assert 6*d < F(1, 5) and 5*(2*F(5, 4)+6*d) <= 13


if __name__ == "__main__":
    main()
