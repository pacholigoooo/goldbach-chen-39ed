"""Certify a finite same-n, same-minimum-prime, same-companion obstruction.

The actual V arms are both nonempty in the original window. An initial
subinterval for s = (v + 8)/t contains the negative witness and cannot
contain a positive point with the same minimum center prime. This example
has t below (log X)^40, outside the retained asymptotic companion range.
"""

from fractions import Fraction
from math import gcd
from pathlib import Path
import sys


sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from CheckChen39LeastComposite import certified_arithmetic


X = 10**70
N = 15345000000000015740214397146624706016809297033712500000000358842410856
Q = 204082755095867403528293
T = 661
R = 204286837850963270931851
LAST_POSITIVE = 208915883749950120545171
V_MINUS = 8380000000000000000000000000000000039651321403591671247768733711404303
V_PLUS = 8710000000007082989088604265105843551637762104694693117537685971553653
V0 = Fraction(5 * X, 6)
V1 = Fraction(7 * X, 8)
V_CUT = Fraction(21 * X, 25)
WHEEL = 210
ROW = 11


def check():
    arb, fmpz = certified_arithmetic()
    from flint import ctx

    ctx.prec = 512
    log_x = arb(X).log()
    y = (log_x / (1 + log_x.log())**4).exp()
    exact_floor = (arb(X).sqrt() / log_x**5).floor().unique_fmpz()
    assert exact_floor is not None
    d = int(exact_floor)
    assert d == 919245169582544323419925
    assert 1 < y < 2 and T < log_x**40
    assert 3 * X < 2 * N <= 4 * X and N % 30 == 16
    assert 210 == WHEEL and N % (5 * WHEEL) == (10 * ROW - 4) % (5 * WHEEL)

    def prime(value):
        assert fmpz(value).is_prime() == 1, f"Unproved primality: {value}"

    prime(Q)
    prime(T)
    assert Q > y and arb(Q) * y <= d
    last_negative, rest = divmod(V_MINUS, Q)
    assert rest == 0 and last_negative > d
    prime(last_negative)

    assert Q < R < LAST_POSITIVE <= d
    assert V_PLUS == Q * R * LAST_POSITIVE
    prime(R)
    prime(LAST_POSITIVE)

    s_values = []
    for v in (V_MINUS, V_PLUS):
        p = N - v
        w, rem_w = divmod(p + 2, 5)
        u, rem_u = divmod(v + 2, 5)
        s, rem_s = divmod(v + 8, T)
        assert V0 < v <= V1 and X < 2 * p <= 2 * X
        assert rem_u == rem_w == rem_s == 0 and T < s
        assert u % WHEEL == w % WHEEL == ROW
        for value in (p, w, u, v + 6, s):
            prime(value)
        # At a prime w, Lambda_2(w) = (log w)^2, so G(w) = 1.
        # Each v above is squarefree. Coprimality gives mu(w*v)^2 = 1.
        assert gcd(w, v) == 1
        s_values.append(s)

    s_lower = (V0 + 8) / T
    s_upper = (V_CUT + 8) / T
    assert s_lower < s_values[0] <= s_upper < s_values[1]
    # Every positive point of the same minimum Q is a product Q*r*R
    # with Q < r < R. Thus v > Q^3, above the entire chosen s interval.
    assert V_CUT < Q**3 < V_PLUS
    return d, y


if __name__ == "__main__":
    d, y = check()
    print(f"Certified both actual V arms at X={X}, n={N}, q={Q}, t={T}.")
    print("Original windows are (5X/6, 7X/8] on the right and (X/2, X] on the left.")
    print(f"Wheel W={WHEEL}, u and w congruent to {ROW}, D={d}, Y={y.str(12)}.")
    print("The s subinterval with v <= 21X/25 has strictly positive V_minus and zero V_plus.")
    print("The companion t is below (log X)^40. This is a finite witness.")
