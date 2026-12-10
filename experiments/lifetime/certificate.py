"""Outward rational lifetime certificates. Power coefficients use local physical time."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import fourier as f


def radical(x, bits):
    d = 1 << bits
    n = isqrt(x.numerator * d * d // x.denominator)
    lo = Q(n, d)
    return lo, lo if lo * lo == x else Q(n + 1, d)


def exponential(x, bits):
    """Enclose exp(-x) by alternating sums on [0,1] and repeated squaring."""
    x = Q(x)
    assert x >= 0
    halvings = 0
    while x > 1:
        x /= 2
        halvings += 1
    term = total = Q(1)
    for i in range(1, 2 * (bits + halvings + 2)):
        term *= -x / i
        total += term
        if i % 2 and abs(term) <= Q(1, 2 ** (bits + halvings)):
            lo, hi = total, total - term
            break
    else:
        raise ArithmeticError("Taylor precision")
    d = 1 << (bits + halvings + 2)
    for _ in range(halvings):
        lo, hi = Q((lo * lo * d).__floor__(), d), Q((hi * hi * d).__ceil__(), d)
    return lo, hi


def norm(field, order, bits):
    bounds = [radical(sum(c.re**2 + c.im**2 for c in v) * Q(f.sq(k))**order, bits)
              for k, v in field.items() if v != f.ZERO]
    return tuple(sum((v[i] for v in bounds), Q(0)) for i in (0, 1))


def validate(field):
    for k, v in field.items():
        if (len(k) != 3 or any(type(n) is not int for n in k) or len(v) != 3
                or any(not isinstance(a, (int, Q)) for c in v for a in c)
                or k == f.ZERO_KEY or f.wave_dot(k, v) != f.C()
                or tuple(c.conj() for c in v) != field.get(f.negative(k), f.ZERO)):
            raise ValueError("non-admissible Fourier row")


def evaluate(poly, t):
    value = {}
    for coefficient in reversed(poly):
        value = f.combine(f.scale(t, value), coefficient)
    return value


def residual(poly):
    coefficients = []
    for n in range(2 * len(poly) - 1):
        terms = [f.scale(-1, f.advection(poly[i], poly[n-i]))
                 for i in range(len(poly)) if 0 <= n-i < len(poly)]
        if n < len(poly):
            terms.append(f.scale(-1, f.laplacian(poly[n])))
        if n + 1 < len(poly):
            terms.append(f.scale(n + 1, poly[n+1]))
        coefficients.append(f.combine(*terms))
    return coefficients


def variation(poly, a, b, order, bits):
    # On [a,b] in nonnegative local time, |t^i-a^i| <= b^i-a^i.
    return sum(norm(coef, order, bits)[1] * (b**i-a**i)
               for i, coef in enumerate(poly))


def piece(poly, duration, cells=64, bits=32):
    """Return multiplier interval, discounted defect price, and both endpoint fields."""
    if not isinstance(duration, (int, Q)):
        raise TypeError("physical duration must be rational")
    if (duration <= 0 or not poly or type(cells) is not int or cells < 1
            or type(bits) is not int or bits < 1):
        raise ValueError("invalid piece or precision")
    for field in poly:
        validate(field)
    defect = residual(poly)
    dt = Q(duration) / cells
    action_lo = action_hi = price = Q(0)
    for i in range(cells):
        a, b = i * dt, (i+1) * dt
        lo, hi = norm(evaluate(poly, a), 0, bits)
        osc = variation(poly, a, b, 0, bits)
        r = norm(evaluate(defect, a), -1, bits)[1] + variation(defect, a, b, -1, bits)
        price += 3 * dt * exponential(action_lo, bits)[1] * r
        action_lo += dt * max(0, lo-osc)**2
        action_hi += dt * (hi+osc)**2
    return (exponential(action_hi, bits)[0], exponential(action_lo, bits)[1],
            price, poly[0], evaluate(poly, Q(duration)))


def compose(left, right, bits=32):
    l, u, c, start, terminal = left
    v, w, d, next_start, end = right
    jump = norm(f.combine(terminal, f.scale(-1, next_start)), -1, bits)[1]
    return l*v, u*w, c + u*(3*jump+d), start, end


def enclosure(segment, mismatch=Q(0), bits=32):
    if not isinstance(mismatch, (int, Q)):
        raise TypeError("mismatch allowance must be rational")
    if mismatch < 0:
        raise ValueError("negative initial mismatch allowance")
    l, u, price, _, end = segment
    price += 3*mismatch
    terminal_lo = max(0, 1-3*norm(end, -1, bits)[1])
    return max(0, l*terminal_lo-price), min(1, u+price)
