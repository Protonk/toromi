"""Run directly to replay exact inequalities and print outward rational intervals."""
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "experiments/lifetime"))
from certificate import Q, compose, enclosure, exponential, f, norm, piece, validate
from independent import verify


def shears(amplitudes):
    field = {}
    for axis, amplitude in enumerate(amplitudes):
        unit = tuple(int(i == axis) for i in range(3))
        vec = tuple(f.C(amplitude/2) if i == (axis+1)%3 else f.C() for i in range(3))
        field.update(f.real_pair(unit, vec))
    return field


def report(label, interval):
    lo, hi = interval
    d = 10**6
    print(f"{label}: [{Q((lo*d).__floor__(),d)}, {Q((hi*d).__ceil__(),d)}]")


def diagonal_client(amplitudes, n):
    field = shears(amplitudes)
    validate(field)
    adv = f.advection(field, field)
    independent_rows, _, _ = verify(amplitudes,n)
    assert set(adv) == set(independent_rows)
    for k, (component, imaginary) in independent_rows.items():
        assert adv[k] == tuple(f.C(0, imaginary if i == component else 0) for i in range(3))
    assert set(field).isdisjoint(adv) and len(adv) == 12
    assert all(f.sq(k) == 2 for k in adv)
    s = sum(map(abs, amplitudes))
    c = sum(abs(amplitudes[i] * amplitudes[(i+1)%3]) for i in range(3))
    rl, ru = norm(adv, -1, 60)
    assert rl**2 <= c*c/2 <= ru**2
    b = Q(n, 2*n+1)
    l, u = exponential(s*s*b, 60)
    price = 3*(s/(n+1) + b*ru)
    return enclosure((l, u, price, field, {}))


def main():
    heat_lo, heat_hi = exponential(Q(2), 60)
    base = shears((Q(2), Q(0), Q(0)))
    for d in (Q(1,100), Q(1,44)):
        amplitudes = (Q(2), d, d)
        delta = f.combine(shears(amplitudes), f.scale(-1, base))
        # Four unit-frequency rows of magnitude d/2 give W₋₁ = 2d exactly.
        assert len(delta) == 4 and all(f.sq(k) == 1 for k in delta)
        assert all(sum(c.re**2 + c.im**2 for c in row) == (d/2)**2 for row in delta.values())
        shear = (max(0, heat_lo - 6*d), min(1, heat_hi + 6*d))
        taper = diagonal_client(amplitudes, 256)
        if d == Q(1,100):
            assert Q(3,50) < taper[0] < shear[0] <= shear[1] < taper[1]
        else:
            assert heat_hi < 6*d and shear[0] == 0 < taper[0]
        report(f"d={d} exact shear", shear)
        report(f"d={d} interacting taper", taper)
    inconclusive = diagonal_client((Q(1),)*3, 256)
    assert inconclusive == (0,1)
    report("equal shears", inconclusive)

    # Heat shear A=1, cut at log(2) when amplitude equals 1/2.
    uncharged = exponential(Q(3,8), 60)
    truth = exponential(Q(1,2), 60)
    assert truth[1] < uncharged[0]
    initial = shears((Q(1),Q(0),Q(0)))
    cut = shears((Q(1,2),Q(0),Q(0)))
    charged = enclosure(compose((*uncharged, Q(0), initial, cut),
                                (Q(1), Q(1), Q(0), {}, {})))
    assert charged[0] <= truth[0] <= truth[1] <= charged[1]
    report("heat shear true", truth)
    report("heat shear omitted jump (rejected)", uncharged)
    report("heat shear charged jump", charged)

    # External client: independent signed quadratures, frequency-two mode,
    # anisotropic decay, nonzero mixed outputs, and a mismatched second path.
    k = (0,2,0)
    high = f.real_pair(k, (f.C(), f.C(), f.C(0,Q(1,100))))
    low = shears((Q(1,12),Q(0),Q(0)))
    start = f.combine(low,high)
    poly = [start, f.combine(f.scale(-1,low), f.scale(-4,high))]
    seg = piece(poly,Q(1,8),16)
    assert any(key not in start for key in f.advection(start,start))
    next_start = f.combine(seg[4], f.scale(Q(-1,10), high))
    second = piece([next_start, f.laplacian(next_start)], Q(1,16),16)
    joined = compose(seg,second)
    assert joined[2] > seg[2]+seg[1]*second[2]
    result = enclosure(joined)
    assert result[0] > Q(7,10)
    report("two-frequency signed rejoin", result)


def input_checks():
    axis = shears((Q(1), Q(0), Q(0)))
    for field in ({f.ZERO_KEY: f.ZERO}, {(1,0,0): (f.C(1),f.C(),f.C())},
                  {(1,0,0): (f.C(),f.C(1),f.C())}, {(1,0,0): (f.C(),f.C(0.5),f.C())}):
        try:
            piece([field], Q(1))
        except ValueError:
            pass
        else:
            raise AssertionError("malformed field accepted")
    zero = piece([{}], Q(1), 1, 1)
    assert enclosure(zero) == (1,1)
    assert enclosure(compose(zero,zero)) == (1,1)
    for options in (([axis], Q(0), 1, 16), ([axis], 0.5, 1, 16),
                    ([axis], Q(1), 0, 16), ([axis], Q(1), 1, 0)):
        try:
            piece(*options)
        except (ValueError,TypeError):
            pass
        else:
            raise AssertionError("malformed piece accepted")


if __name__ == "__main__":
    input_checks()
    output = StringIO()
    with redirect_stdout(output):
        main()
    result = output.getvalue()
    if result != Path(__file__).with_name("expected.txt").read_text():
        raise AssertionError("outward endpoint transcript differs from expected.txt")
    print(result,end="")
