"""Finite Fourier polynomials in the convention of spec/conventions.md."""
from fractions import Fraction as F
from typing import NamedTuple


class C(NamedTuple):
    re: F = F(0)
    im: F = F(0)

    def __add__(self, other):
        return C(self.re + other.re, self.im + other.im)

    def __mul__(self, other):
        return C(self.re * other.re - self.im * other.im,
                 self.re * other.im + self.im * other.re)

    def scale(self, factor):
        return C(factor * self.re, factor * self.im)

    def conj(self):
        return C(self.re, -self.im)


ZERO = (C(), C(), C())
ZERO_KEY = (0, 0, 0)


def negative(k):
    return tuple(-n for n in k)


def dot(u, v):
    return sum((a * b for a, b in zip(u, v)), C())


def wave_dot(k, v):
    return sum((c.scale(n) for n, c in zip(k, v)), C())


def sq(k):
    return sum(n * n for n in k)


def add_mode(field, k, value):
    field[k] = tuple(a + b for a, b in zip(field.get(k, ZERO), value))


def project(k, v):
    if k == ZERO_KEY:
        return v
    longitudinal = wave_dot(k, v).scale(F(-1, sq(k)))
    return tuple(a + longitudinal.scale(n) for a, n in zip(v, k))


def laplacian(field, nu=F(1)):
    return {k: tuple(c.scale(-nu * sq(k)) for c in v) for k, v in field.items()}


def rhs(field, nu=F(1)):
    result = laplacian(field, nu)
    for p, u in field.items():
        for q, v in field.items():
            k = tuple(a + b for a, b in zip(p, q))
            multiplier = C(0, -1) * wave_dot(q, u)
            add_mode(result, k, project(k, tuple(multiplier * c for c in v)))
    return {k: v for k, v in result.items() if v != ZERO}


def spectrum(field):
    return {k: dot(tuple(c.conj() for c in v), v).re / 2 for k, v in field.items()}


def energy_rate(field, acceleration):
    return sum(dot(tuple(c.conj() for c in v), acceleration.get(k, ZERO)).re
               for k, v in field.items())


def real_pair(k, v):
    return {k: v, negative(k): tuple(c.conj() for c in v)}
