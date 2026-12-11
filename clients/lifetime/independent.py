"""Independent §5 producer using binomial bounds and analytic signed mixed rows."""
from fractions import Fraction as Q
from itertools import product


def verify(amplitudes, n, precision=512):
    if (len(amplitudes) != 3 or any(not isinstance(a,(int,Q)) for a in amplitudes)
            or type(n) is not int or n < 1 or type(precision) is not int or precision < 1):
        raise ValueError("three rational amplitudes, positive degree and positive precision required")
    amplitudes = tuple(map(Q, amplitudes))
    # In each directed cyclic product the two input cosines differentiate
    # one output component. Its four signed rows have the same magnitude.
    mixed = {}
    for i in range(3):
        j = (i+1)%3
        for left, right in product((-1,1), repeat=2):
            key = tuple(left*(k==i)+right*(k==j) for k in range(3))
            mixed[key] = (j+1)%3, -right*amplitudes[i]*amplitudes[j]/4
    m = sum(abs(v) for _, v in mixed.values())
    b = Q(n, 2*n+1)
    s = sum(map(abs, amplitudes))
    x = s*s*b
    if x >= precision:
        raise ValueError("increase binomial subdivision count")
    # 1-y <= exp(-y) <= 1/(1+y) at y=x/precision.
    lo = (1-x/precision)**precision
    hi = (1+x/precision)**(-precision)
    # 1/sqrt(2) <= 71/100 since 2*71^2 >= 100^2.
    assert 2*71**2 >= 100**2
    price = 3*(s/(n+1) + b*m*Q(71,100))
    return mixed, max(0,lo-price), min(1,hi+price)


def main():
    rows, lo, hi = verify((Q(2), Q(1,100), Q(1,100)), 256)
    assert len(rows)==12 and lo > Q(3,50) and hi < Q(1,5)
    print("centre: 12 signed diagonal rows; 3/50 < G < 1/5")
    rows, lo, hi = verify((Q(2), Q(1,44), Q(1,44)), 256)
    assert len(rows) == 12 and lo > Q(1,500) and hi < Q(1,4)
    print("d=1/44: 12 signed diagonal rows; 1/500 < G < 1/4")
    _, lo, hi = verify((Q(1),)*3, 256)
    assert (lo,hi)==(0,1)
    print("equal shears: [0,1]")


if __name__=="__main__":
    main()
