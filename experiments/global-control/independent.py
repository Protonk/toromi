#!/usr/bin/env python3
"""Independent radius-50 octant count and parity-paired infinite-tail price."""
from fractions import Fraction as Q


def lattice():
    radius = 50
    denominator = 2**34
    counts = [0]*(radius+1)
    rounded = 0
    for x in range(radius+1):
        for y in range(radius+1):
            for z in range(0, radius+1, 2):
                squared_length = x*x+y*y+z*z
                if squared_length == 0:
                    continue
                multiplicity = 2**sum(c != 0 for c in (x, y, z))
                counts[max(x, y, z)] += multiplicity
                rounded += multiplicity*(1+(denominator-1)//squared_length**2)

    assert all(counts[j] == (8*j*j if j % 2 else 16*j*j+2) for j in range(1, radius+1))
    assert (sum(counts), rounded) == (520250, 146161421612)
    # For odd j >= 51 the paired j and j+1 costs are at most 25/j².
    # Bound the first odd term directly; the rest by the integral at step two.
    first = radius+1
    tail = Q(25, first**2)+Q(25, 2*first)
    upper = Q(rounded, denominator)+tail
    assert upper == Q(97886880236803, 11171209936896) < Q(8763, 1000)
    shifted = upper - Q(16, 5) - Q(2, 3) - Q(3, 16)
    assert shifted < Q(4709, 1000)
    print("Radius-50 signed count and rounded numerator:", sum(counts), rounded)
    print("Inverse-fourth and shifted upper bounds:", upper, shifted)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    lattice()
