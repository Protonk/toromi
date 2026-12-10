"""Reference enumeration for the lifetime observable. All error allowances are rational."""
from fractions import Fraction as Q
from itertools import count, product
from math import isqrt

from certificate import enclosure, f, norm, piece, validate


def unpair(n):
    """Invert the Cantor pairing on natural numbers."""
    diagonal = (isqrt(8*n + 1) - 1) // 2
    second = n - diagonal*(diagonal+1)//2
    return diagonal-second, second


def entries(n):
    """Decode a finite list. Zero codes the empty list."""
    while n:
        head, n = unpair(n - 1)
        yield head


def integer(n):
    return n//2 if n % 2 == 0 else -(n//2 + 1)


def rational(n):
    numerator, denominator = unpair(n)
    return Q(integer(numerator), denominator+1)


def corrected(raw):
    """Project and average conjugate partners as in Table.read."""
    keys = set(raw) | {f.negative(k) for k in raw}
    projected = {k: f.project(k, raw.get(k, f.ZERO)) for k in keys}
    result = {}
    for k in keys - {f.ZERO_KEY}:
        partner = projected[f.negative(k)]
        value = tuple((a+b.conj()).scale(Q(1,2)) for a,b in zip(projected[k],partner))
        if value != f.ZERO:
            result[k] = value
    return result


def coefficient(n):
    raw = {}
    for row in entries(n):
        # Each row has three signed frequencies and six rational coordinates.
        items = []
        for _ in range(8):
            first, row = unpair(row)
            items.append(first)
        items.append(row)
        key = tuple(map(integer, items[:3]))
        vec = tuple(f.C(rational(items[i]), rational(items[i+1])) for i in (3,5,7))
        f.add_mode(raw, key, vec)
    return corrected(raw)


def trial(n):
    clock, coeffs = unpair(n)
    num, den = unpair(clock)
    duration = Q(num+1,den+1)
    return [coefficient(v) for v in entries(coeffs)] or [{}], duration


def enclose_until(name, width):
    """Search a promised H5 state's W_-1 name. name(j) has error ≤ 2**(-j)."""
    if not isinstance(width, (int, Q)) or width <= 0:
        raise ValueError("width must be a positive rational")
    target = Q(width)
    sample_error = Q(1)
    sample_index = 0
    while 12*sample_error >= target:
        sample_index += 1
        sample_error /= 2
    # Hold one finite table fixed while refining its Fourier norm. The name
    # may use arbitrarily many rows for its later, more accurate samples.
    field = name(sample_index)
    validate(field)
    for stage in count():
        for code in range(stage+1):
            level = stage-code
            poly, duration = trial(code)
            cells, bits = level+1, level+4
            segment = piece(poly, duration, cells, bits)
            mismatch = norm(f.combine(field, f.scale(-1, poly[0])), -1, bits)[1]
            lo, hi = enclosure(segment, mismatch, bits)
            if hi-lo < target/2:
                return max(Q(0), lo-3*sample_error), min(Q(1), hi+3*sample_error)


def ball_centres(radius, cutoff, mesh):
    """Enumerate the closed-ball grid from Mesh.net_cover, allowing repeated centres."""
    if any(type(n) is not int for n in (radius,cutoff,mesh)) or radius < 0 or min(cutoff,mesh) < 1:
        raise ValueError("expected integer radius ≥ 0 and positive integer grid parameters")
    if radius == 0:
        yield {}
        return
    keys = list(product(range(-cutoff,cutoff+1), repeat=3))
    # Omit the origin's six digits: correction always sends its row to zero.
    keys.remove(f.ZERO_KEY)
    digits = range(-radius*mesh,radius*mesh+1)
    for word in product(digits, repeat=6*len(keys)):
        raw = {}
        for i,k in enumerate(keys):
            block = word[6*i:6*i+6]
            raw[k] = tuple(f.C(Q(block[j],mesh),Q(block[j+1],mesh)) for j in (0,2,4))
        field = corrected(raw)
        energy = sum(f.sq(k)**5 * sum(c.re**2+c.im**2 for c in v) for k,v in field.items())
        if energy <= radius**2:
            yield field


def enclose_minimum(radius, width):
    """Enclose the minimum on the native H5 ball. Even the first grid can be enormous."""
    if type(radius) is not int or radius < 0 or not isinstance(width,(int,Q)) or width <= 0:
        raise ValueError("expected a nonnegative integer radius and positive rational width")
    target = Q(width)
    k = int(6/target)+1
    cutoff = 1+8*radius*k
    mesh = 1+6*k*(2*cutoff+1)**3
    least_lower, least_upper = Q(1), Q(1)
    for centre in ball_centres(radius,cutoff,mesh):
        lower, upper = enclose_until(lambda _: centre,target/2)
        least_lower, least_upper = min(least_lower,lower), min(least_upper,upper)
    return max(Q(0),least_lower-Q(3,k)), least_upper
