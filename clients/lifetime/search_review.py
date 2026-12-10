"""A promised inverse-Wiener name, signed-row repair and the zero-radius grid."""
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"experiments/lifetime"))
from search import ball_centres, corrected, enclose_minimum, enclose_until, f, unpair, validate


def main():
    for a,b in [(0,0),(0,1),(9,2),(2**128,2**32)]:
        assert unpair((a+b)*(a+b+1)//2+b) == (a,b)
    one = f.C(Q(1))
    raw = {(1,1,0):(one,f.C(),f.C())}
    repair = corrected(raw)
    validate(repair)
    assert repair[(1,1,0)] == (f.C(Q(1,4)),f.C(Q(-1,4)),f.C())
    assert corrected(repair) == repair
    assert list(ball_centres(0,1,1)) == [{}]
    # Every response in this nonconstant name is within 2^-j of the zero field.
    calls = []
    def zero_name(j):
        calls.append(j)
        return f.real_pair((1,0,0),(f.C(),f.C(Q(1,2**(j+1))),f.C()))
    lo,hi = enclose_until(zero_name,Q(1,12))
    assert lo <= 1 <= hi and hi-lo < Q(1,12)
    assert len(calls) == 1 and Q(12,2**calls[0]) < Q(1,12)
    lo,hi = enclose_minimum(0,Q(1,12))
    assert lo <= 1 <= hi and hi-lo < Q(1,12)
    print("Named zero state and the singleton H5 ball enclosed to width < 1/12.")


if __name__ == "__main__":
    main()
