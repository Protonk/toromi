#!/usr/bin/env python3
"""Exact toy snapshot: same spectrum, same low-background route, opposite total.

All coefficients are real rational vectors with conjugate symmetry. For this
single instantaneous evaluation B=-P((u·grad)u) has purely imaginary
coefficients. We store the real vector R such that B_hat=-i*R. This shortcut
is NOT a time integrator and is not valid for arbitrary complex snapshots.
No output is truncated before projection. Uses the standard library only.
"""
from fractions import Fraction as Q

ZERO = (Q(0), Q(0), Q(0))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def times(s, a):
    return tuple(s*x for x in a)


def project(k, a):
    if k == (0, 0, 0):
        # Mean output of solenoidal advection vanishes independently.
        return a
    return add(a, times(-dot(k, a)/dot(k, k), k))


def pair(k, value):
    a = tuple(map(Q, value))
    assert dot(k, a) == 0
    return {k: a, times(-1, k): a}


def merge(*fields):
    out = {}
    for f in fields:
        for k, a in f.items():
            out[k] = add(out.get(k, ZERO), a)
    return {k: a for k, a in out.items() if a != ZERO}


def raw_advection(left, right):
    raw = {}
    for p, a in left.items():
        for q, b in right.items():
            k = add(p, q)
            raw[k] = add(raw.get(k, ZERO), times(dot(a, q), b))
    projected = {k: project(k, a) for k, a in raw.items()}
    return {k: a for k, a in projected.items() if a != ZERO}


def norm2(field):
    return sum(dot(a, a) for a in field.values())


def spectrum(field):
    return {k: dot(a, a) for k, a in field.items()}


def shell(field, K):
    return {k: a for k, a in field.items() if K*K <= dot(k, k) < 4*K*K}


def probe(sign):
    K = 8
    key = (8, 4, 4)
    direction = (1, -1, -1)  # transverse at key
    w = pair((1, 0, 0), (0, Q(1,2), 0))
    v = merge(pair((7, 4, 4), (Q(1,2), Q(-7,16), Q(-7,16))),
              pair((4, 4, 0), (Q(1,2), Q(-1,2), 0)),
              pair((4, 0, 4), (Q(sign,2), 0, Q(-sign,2))))
    f = merge(w, v)
    assert all(dot(k, a) == 0 and f[times(-1,k)] == a for k,a in f.items())
    assert not set(w).intersection(v)
    assert norm2(f) == norm2(w)+norm2(v)
    ll = shell(raw_advection(w,w), K)
    direct = shell(merge(raw_advection(w,v), raw_advection(v,w)), K)
    rest = shell(raw_advection(v,v), K)
    full = shell(raw_advection(f,f), K)
    assert ll == {}  # K>2L (here L=1)
    assert full == merge(ll,direct,rest)
    read = lambda z: dot(direction,z.get(key,ZERO))  # -Im(d·B_hat)
    r = len(w)
    energy = norm2(f)
    assert norm2(direct) <= 4*K*K*r*norm2(w)*norm2(v)
    assert norm2(direct) <= K*K*r*energy**2
    return spectrum(f), read(direct), read(rest), read(full), energy, norm2(direct)


if __name__ == '__main__':
    plus, minus = probe(1), probe(-1)
    assert plus[0] == minus[0]
    assert plus[1] == minus[1] == Q(5,2)
    assert plus[2] == -minus[2] == 4
    assert plus[3] == Q(13,2) and minus[3] == Q(-3,2)
    print('K=8; receiving key (8,4,4); receiver -Im((1,-1,-1)·B_hat)')
    print('Same complete input spectrum and same direct low-key reading.')
    for label, row in [('plus',plus),('minus',minus)]:
        _, direct, rest, total, energy, direct_sq = row
        print(f'{label}: direct={direct}, rest={rest}, total={total}, '
              f'||f||_2^2={energy}, ||mixed shell rate||_2^2={direct_sq}')
    print('Exact decomposition and squared instantaneous upper bounds passed.')
    print('Snapshot arithmetic only; no trajectory, time window or blowup claim.')
