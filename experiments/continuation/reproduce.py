"""Recompute the complete fields and the squared homogeneous norms from Fourier coefficients."""
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from fourier import C, ZERO, advection, combine, dot, laplacian, real_pair, rhs, spectrum, sq


def cosine(k, amplitudes):
    return real_pair((*k, 0), tuple(C(Q(a, 2)) for a in amplitudes))


def field(three, sign):
    if three:
        return combine(cosine((2, 1), (1, -2, 0)), cosine((3, 1), (0, 0, 1)),
                       cosine((1, 1), (0, 0, sign)))
    return combine(cosine((1, 1), (sign, -sign, 0)), cosine((2, 1), (0, 0, 1)))


def sobolev_sq(u, s):
    return sum(sq(k)**s * 2*e for k, e in spectrum(u).items())


def helical(n, amplitude):
    return real_pair((0, n, 0), (C(amplitude/2), C(), C(0, -amplitude/2)))


for three in (False, True):
    minus, plus = (field(three, s) for s in (-1, 1))
    assert spectrum(minus) == spectrum(plus)
    for sign, u in ((-1, minus), (1, plus)):
        n = advection(u, u)
        assert n == advection(u, u, projected=False)
        assert all(sq(k) > 1 for k in u)
        expected = {1: 1+sign, 3: -sign, 5: 1} if three else {1: sign, 3: sign}
        expected_field = combine(*(real_pair((x, 0 if x == 1 else 2, 0),
            (C(), C(), C(0, Q(-a, 4)))) for x, a in expected.items()))
        assert n == expected_field
        assert rhs(u) == combine(laplacian(u), expected_field)
        print('three waves' if three else 'two waves', sign, 'H3 squared', sobolev_sq(u, 3),
              'nonlinear sine amplitudes', {k: -2*v[2].im for k, v in sorted(n.items()) if k[0]>0})
w, discarded = helical(1, Q(1)), helical(2, Q(1, 8))
v = combine(w, discarded)
assert advection(v, v) == advection(w, w) == {}
assert (sobolev_sq(v, 3), sobolev_sq(v, 4), sobolev_sq(rhs(v), 3),
        sobolev_sq(discarded, 3)) == (2, 5, 17, 1)
print('squared H3, H4, residual H3 and switch cost', 2, 5, 17, 1)

# Enstrophy stretching is the kinetic pairing of -Δu with negative projected advection.
def pairing(u, v):
    return sum(dot(tuple(c.conj() for c in value), v.get(k, ZERO)).re for k, value in u.items())


cyclic = combine(real_pair((0, 0, 1), (C(Q(1, 2)), C(), C())),
                 cosine((1, 0), (0, 1, 0)), cosine((0, 1), (0, 0, 1)))
nonlinear = advection(cyclic, cyclic)
jet = rhs(cyclic)
ordered = combine(advection(jet, cyclic), advection(cyclic, jet))
terms = (-pairing(laplacian(cyclic), nonlinear), -pairing(laplacian(jet), nonlinear),
         -pairing(laplacian(cyclic), ordered))
assert terms == (0, Q(3, 2), Q(-3, 4))
print("stretching at zero and its derivative", terms[0], sum(terms[1:]))
