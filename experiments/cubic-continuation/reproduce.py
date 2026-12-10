#!/usr/bin/env python3
"""Generate the complete cubic certificate with Toromi's sparse Fourier operator."""
import argparse
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
shear = run_path(str(HERE.parent / "three-shear/reproduce.py"))
from fourier import C, ZERO, advection, combine, laplacian, negative, scale, wave_dot

ELL = (1, 2, 2)
COMPETING = (2, 1, 2)
N = (2, 2, 2)
TAU = F(1, 32768)
END = TAU + TAU**3


def reading(field):
    _, y, z = field.get(N, ZERO)
    return y.re - z.re


def legal(field):
    return (field.get((0, 0, 0), ZERO) == ZERO
            and all(field.get(negative(k), ZERO) == tuple(c.conj() for c in v)
                    and wave_dot(k, v) == C() for k, v in field.items()))


def routes(left, right):
    for p, a in sorted(left.items()):
        q = tuple(k - x for k, x in zip(N, p))
        if q in right:
            yield p, q, reading(advection({p: a}, {q: right[q]}))


def check_cubic_routes(jets, rows, ordered):
    # c=(0,1,-1) is transverse to N. Each ordered scalar contribution is
    # Im[(q·u)(v_y-v_z)], independently of the projected advection routine.
    expected = {}
    for j, right in enumerate(jets):
        i = 3 - j
        for q, (_, y, z) in right.items():
            p = tuple(n - k for n, k in zip(N, q))
            if p in jets[i]:
                u = jets[i][p]
                real_dot = sum(k * a.re for k, a in zip(q, u))
                imag_dot = sum(k * a.im for k, a in zip(q, u))
                expected[i, p, j, q] = real_dot * (y.im - z.im) + imag_dot * (y.re - z.re)

    totals = [F(0) for _ in jets]
    for i, p, j, q, value in rows:
        key = (i, p, j, q)
        if key not in expected:
            raise ValueError(f"unexpected or duplicate cubic route {key}")
        direct = expected.pop(key)
        if value != direct:
            raise ValueError(f"cubic route {key} gives {value}, expected {direct}")
        totals[i] += value
    if expected:
        raise ValueError(f"missing cubic routes: {list(expected)}")
    for i, total in enumerate(totals):
        if total != ordered[i][3-i]:
            raise ValueError(f"cubic route sum for cell ({i},{3-i}) differs from ordered rate")


def certificate():
    initial, _ = shear["jets"](2)
    a, j, h = initial
    cubic = scale(F(1, 3), combine(laplacian(h), advection(a, h),
                                   advection(j, j), advection(h, a)))
    jets = (*initial, cubic)
    products = {(i, j): advection(left, right) for i, left in enumerate(jets)
                for j, right in enumerate(jets)}
    residual = []
    for degree in range(7):
        inputs = [value for (i, j), value in products.items() if i+j == degree]
        if degree < len(jets):
            inputs.append(laplacian(jets[degree]))
        derivative = scale(degree+1, jets[degree+1]) if degree+1 < len(jets) else {}
        residual.append(combine(derivative, scale(-1, combine(*inputs))))
    assert all(legal(v) for v in (*jets, *residual))
    ordered = [[reading(products[i, j]) for j in range(4)] for i in range(4)]
    polynomial = [sum(ordered[i][j] for i, j in products if i+j == degree) for degree in range(7)]
    assert polynomial == [0, 0, 0, F(43, 216), -F(17, 108), -F(2995, 3456), F(7, 4)]
    by_pair = [F(0), F(0), F(0)]
    cubic_rows = []
    for i in range(4):
        for p, q, value in routes(jets[i], jets[3-i]):
            category = [k in (p, q) or negative(k) in (p, q) for k in (ELL, COMPETING)]
            assert not all(category)
            group = 0 if category[0] else 1 if category[1] else 2
            by_pair[group] += value
            cubic_rows.append((i, p, 3-i, q, value))
    check_cubic_routes(jets, cubic_rows, ordered)
    assert by_pair == [F(31, 216), F(1, 18), 0] and sum(by_pair) == polynomial[3]
    assert [len(v) for v in jets] == [6, 18, 38, 74]
    assert all(N not in v for v in jets)
    assert [len(v) for v in residual] == [0, 0, 0, 146, 250, 388, 556]
    bounds = [781, 631, 1064, 1306]
    assert all(shear["norm"](v) < bound for v, bound in zip(residual[3:], bounds))
    assert sum(b*END**i for i, b in enumerate(bounds)) < 782
    assert F(123, 100) + sum(END**i*shear["norm"](jets[i]) for i in range(1, 4)) < F(5, 4)
    assert sum(END**i*shear["norm"](v, lambda k: sum(map(abs, k))) for i, v in enumerate(jets)) < 5
    assert 5083*END < F(5, 32)
    rows = shear["rows"]
    data = {"format": "toromi.cubic-continuation.v1", "jets": [rows(v) for v in jets],
            "residual": [rows(v) for v in residual], "ordered_rate": [str(x) for row in ordered for x in row],
            "rate": list(map(str, polynomial)), "cubic_split": list(map(str, by_pair)),
            "residual_ceilings": list(map(str, bounds)), "tau": str(TAU), "end_time": str(END),
            "reference_size": "5/4", "gradient": "5", "defect": "782", "error": "391",
            "rate_error": "5083", "rate_lower": "1/32", "rate_upper": "3/8",
            "velocity_lower": "1/256", "velocity_upper": "3/32"}
    return data, cubic_rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--routes", action="store_true")
    args = parser.parse_args()
    data, terms = certificate()
    path = HERE / "cubic.json"
    candidate = shear["serialize"](data)
    if args.write:
        path.write_text(candidate)
    elif path.read_text() != candidate:
        raise SystemExit("submitted cubic certificate differs from exact reconstruction")
    print("reference support", list(map(len, data["jets"])))
    print("residual support", list(map(len, data["residual"])))
    print("complete rate", data["rate"], "cubic split", data["cubic_split"])
    if args.routes:
        for i, p, j, q, value in terms:
            print(f"C{i}({p}) with C{j}({q}): {value}")
