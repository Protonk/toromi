#!/usr/bin/env python3
"""Generate complete rational candidates for the two independent proof clients."""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from fourier import C, ZERO, advection, combine, laplacian, real_pair, rhs, scale


def shears(m):
    a = {}
    for component, k in enumerate(((0, 0, m), (1, 0, 0), (0, 1, 0))):
        v = list(ZERO)
        v[component] = C(F(1, 2))
        a.update(real_pair(k, tuple(v)))
    return a


def vector(v):
    return [[str(z.re), str(z.im)] for z in v]


def rows(a):
    return [[list(k), *vector(v)] for k, v in sorted(a.items())]


def norm(a, weight=lambda k: 1):
    return sum(weight(k) * sum(abs(z.re) + abs(z.im) for z in v) for k, v in a.items())


def jets(m):
    a = shears(m)
    k = (1, 1, m)
    d = rhs(a)
    raw_left = advection(d, a, projected=False)
    raw_right = advection(a, d, projected=False)
    e = combine(laplacian(d), advection(d, a), advection(a, d))
    h = scale(F(1, 2), e)
    target = lambda field: vector(field.get(k, ZERO))
    return (a, d, h), dict(m=m, input=rows(a), j1=rows(d), j2=rows(e),
        raw_left=target(raw_left), raw_right=target(raw_right),
        raw=target(combine(raw_left, raw_right)), derivative=target(e), quadratic=target(h),
        cosine_quadratic=vector(tuple(C(2*z.re) for z in h.get(k, ZERO))))


def residual(polynomial):
    layers = []
    for n in range(5):
        terms = [scale(n+1, polynomial[n+1])] if n+1 < len(polynomial) else []
        if n < len(polynomial):
            terms.append(scale(-1, laplacian(polynomial[n])))
        for i, left in enumerate(polynomial):
            if 0 <= n-i < len(polynomial):
                terms.append(scale(-1, advection(left, polynomial[n-i])))
        layers.append(combine(*terms))
    return layers


def certificate():
    _, control = jets(1)
    polynomial, doubled = jets(2)
    rho = residual(polynomial)
    grad = [str(norm(a, lambda k: sum(map(abs, k)))) for a in polynomial]
    residual_bounds = [str(norm(a)) for a in rho]
    return dict(format="toromi.three-shear.v1", control=control, doubled=doubled,
        residual=[rows(a) for a in rho], gradient_sums=grad, residual_sums=residual_bounds,
        initial_weighted_sum=str(norm(polynomial[0], lambda k: 2**sum(map(abs,k)))),
        g="107", r="632", Tloc="1/16384", tau="1/32768",
        cubic_error_factor=str(2*F(632)/3), receiver_lower_factor="1/16")


def serialize(doc):
    # One complete wavevector per line so that deletions and sign changes have local diffs.
    def render(obj, depth):
        indent = '  ' * depth
        if isinstance(obj, dict):
            items = [json.dumps(k)+': '+render(v,depth+1) for k,v in obj.items()]
            brackets = '{}'
        elif isinstance(obj, list) and obj and isinstance(obj[0], list) and any(
                isinstance(i, list) and i and isinstance(i[0], list) for i in obj):
            items = [render(x,depth+1) for x in obj]
            brackets = '[]'
        else:
            return json.dumps(obj, separators=(',', ':'))
        return brackets[0]+'\n'+indent+'  '+(',\n'+indent+'  ').join(items)+'\n'+indent+brackets[1]
    return render(doc,0)+'\n'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    doc = certificate()
    path = HERE/'interval.json'
    candidate = serialize(doc)
    if args.write:
        path.write_text(candidate)
    elif path.read_text() != candidate:
        raise SystemExit('candidate differs from interval.json')
    for label in ('control','doubled'):
        state=doc[label]
        print(label, [len(state[name]) for name in ('input','j1','j2')],
              'raw left/right', state['raw_left'], state['raw_right'], 'J2', state['derivative'])
    print('residual support', list(map(len,doc['residual'])))
    print('gradient and residual sums', doc['gradient_sums'], doc['residual_sums'])
