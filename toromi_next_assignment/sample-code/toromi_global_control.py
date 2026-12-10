#!/usr/bin/env python3
"""Exact finite checks for the proposed Toromi global-control argument.

Only stdlib. No floating point, no PDE simulation, no prover invocation.
The mathematical steps (including the infinite-tail proof) are in the note.
"""
from fractions import Fraction as Q
from math import factorial


def check(ok: bool, label: str) -> None:
    if not ok:
        raise ArithmeticError(label)


def lattice() -> None:
    R, den = 48, 10**10
    total = count = 0
    # Literal signed keys on the physical-frequency lattice, z even.
    for x in range(-R, R + 1):
        for y in range(-R, R + 1):
            for z in range(-R, R + 1, 2):
                q = x*x + y*y + z*z
                if q:
                    total += (den + q*q - 1) // (q*q)
                    count += 1
    check(count == (2*R+1)**2*(R+1)-1, 'box cardinality')
    check(total == 85_034_866_276, 'rounded sum')
    # Independent indexing: signs and interchange of x, y.
    compact = 0
    for x in range(R+1):
        for y in range(x+1):
            for k in range(R//2+1):
                q = x*x+y*y+4*k*k
                if not q:
                    continue
                mult = 2**sum([x>0, y>0, k>0, x!=y])
                compact += mult * ((den-1)//(q*q)+1)
    check(compact == total, 'symmetry count')
    z_up = Q(total, den) + Q(17, R)
    check(z_up < Q(89,10), 'lattice fourth-power sum')
    print('Signed keys in box:', count)
    print('Ceiling numerator / denominator:', total, '/', den)
    print('With tail:', z_up, '< 89/10 < 9')
    # Sum 1/(q^2+4q) discounted from the previous sum for q=1,2,4.
    saving = sum(m*(Q(1,q*q)-Q(1,q*q+4*q)) for q,m in [(1,4),(2,4),(4,6)])
    check(Q(89,10)-saving < 5, 'shifted sum')
    print('Shifted lattice sum <', Q(89,10)-saving, '< 5')


def analytic_margins() -> None:
    theta = Q(199,200)
    check(Q(89,90)<theta**2, 'strict enstrophy gap')
    check(sum(Q(11,2)**i / factorial(i) for i in range(11)) > 200, 'log(200) < 11/2')
    D2 = 3 * (Q(11,2)-theta) / theta**2
    check(D2 < 15, 'dissipation integral')
    check(5 * (15 + 4 * Q(3,4)) == 90, 'Wiener control')
    print('Integral of squared H2 seminorm <',D2,'< 15; integrated Wiener square < 90')
    tau = Q(1, 2**15)
    T = tau + tau**3
    check(T < Q(1,32000), 'time endpoint')
    check(26 * 64 < 41**2, 'low frequencies')
    x0 = Q(41*782,32000**4) + Q(144, 2**65)
    check(x0 < Q(1, 2**44), 'initial perturbation')
    check(Q(19,20)-Q(9,10)==Q(1,20) and Q(1,4)/Q(9,10)==Q(5,18), 'Young split')
    check(Q(5,18)*90 == 25, 'Gronwall exponent')
    check(Q(3**25, 2**44)<Q(1,20),'strict bootstrap')
    print('Initial X^-1 error < 2^-44; sup X^-1 error < 1/20; integral of X^1 error < 1')
    print('All arithmetic checks passed. The PDE argument is not kernel-checked.')


if __name__ == '__main__':
    lattice()
    analytic_margins()
