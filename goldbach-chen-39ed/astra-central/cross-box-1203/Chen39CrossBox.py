"""Deterministic trial-division certificate for the finite 39ed crossing."""

from fractions import Fraction
from math import gcd, isqrt, prod


X = 33_639_006_397
N = 50_459_039_974
R1, R2 = 89_533, 90_583
S1, S2 = 317_591, 324_941
WHEEL_CLASS = 347


def factors(n):
    assert n > 0
    out = []
    d = 2
    while d <= isqrt(n):
        while n % d == 0:
            out.append(d)
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        out.append(n)
    return tuple(out)


def log_bounds(n):
    """Rational lower and upper bounds from the positive atanh series."""
    def twice_atanh(z):
        terms = 16
        lo = 2 * sum(z**(2*j+1) / (2*j+1) for j in range(terms))
        tail = 2*z**(2*terms+1) / ((2*terms+1)*(1-z*z))
        return lo, lo+tail

    power = n.bit_length()-1
    scale = 2**power
    lo2, hi2 = twice_atanh(Fraction(1, 3))
    lo, hi = twice_atanh(Fraction(n-scale, n+scale))
    return power*lo2+lo, power*hi2+hi


def verify():
    assert X + X//2 < N <= 2*X and N % 30 == 4
    assert R1 < R2 < S1 < S2
    assert R1 % 1050 == R2 % 1050 and S1 % 1050 == S2 % 1050
    assert all(factors(a) == (a,) for a in (R1, R2, S1, S2))
    for r in (R1, R2):
        assert X**105 < r**1000 < X**491
        assert r**1000 > X**296
    lower, upper = log_bounds(X)
    assert 587 < lower*lower < upper*upper < 588
    start, stop = Fraction(92,1000), Fraction(49998,100000)
    for r, index in ((R1,545), (R2,546)):
        lo, hi = log_bounds(r)
        assert start+(stop-start)*index/588 < lo/upper
        assert hi/lower < start+(stop-start)*(index+1)/588

    corners = (R1*S1, R1*S2, R2*S1, R2*S2)
    m = R1*S2 + (R2-R1)*S1
    assert m == sum(corners[1:3]) - corners[0]
    assert max(corners[1:3]) < m < corners[3]
    assert corners[3]-m == (R2-R1)*(S2-S1)

    print(f"X={X}, n={N}, r=({R1}, {R2}), s=({S1}, {S2})")
    print("Exponent boxes 545 and 546 of 588 (zero-based)")
    print(f"Target window ({X+X//2}, {2*X}], right window ({5*X//6}, {7*X//8}]")
    for label, t in zip(("11", "12", "21", "22", "cross"), (*corners, m)):
        q = t - 6
        p = N - q
        values = (p, p+2, q, q+2, t, q+8)
        factorizations = tuple(factors(value) for value in values)
        fp, fp2, fq, fv, ft, fq8 = factorizations
        assert all(prod(fs) == value for value, fs in zip(values, factorizations))
        assert all(gcd(value, 210) == (5 if i == 5 else 1)
                   for i, value in enumerate(values))
        flat = [factor for fs in factorizations for factor in fs]
        assert len(flat) == len(set(flat))
        assert p + q == N and q % 1050 == WHEEL_CLASS and q % 150 == 47
        assert 5*X//6 < q <= 7*X//8
        scale = 3*X//5
        assert scale < min(p, q) <= max(p, q) <= 2*scale
        assert fp == (p,) and len(fp2) <= 2 and fq == (q,)
        u, rem = divmod(q+8, 5)
        assert rem == 0 and fq8 == (5, *factors(u))
        assert max(len(fv), len(fq8)-1) <= 12
        assert len(fv)+len(fq8)-1 <= 21
        if label == "cross":
            assert ft == (t,)
            assert len(fv) <= 2 and fq8 == (5,u)
        else:
            i, j = map(int, label)
            assert ft == ((R1,R2)[i-1], (S1,S2)[j-1])
        print(label, f"p={p}, q={q}, t={t}, u={u}",
              dict(zip(("p", "p+2", "q", "q+2", "t", "q+8"), factorizations)))


if __name__ == "__main__":
    verify()
