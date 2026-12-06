"""Rational leakage bounds and genuine finite witnesses for short divisor moments."""

from fractions import Fraction as Q
from math import isqrt

from Chen39ActualCentralFee import RADIUS, odds_integral, unlabelled_rate, weighted_labelled_rate
from Chen39CentralTypeIICertificate import EULER_HI, check_euler, log_interval
from Chen39DirectedParityCertificate import A, BETA, C, companion_integral


def primes_up_to(n):
    is_prime = bytearray([1]) * (n+1)
    is_prime[:2] = bytes(2)
    for p in range(2, isqrt(n)+1):
        if is_prime[p]:
            is_prime[p*p::p] = bytes(len(is_prime[p*p::p]))
    return [p for p in range(2, n+1) if is_prime[p]]


def factor(n, primes):
    remaining = n
    factors = []
    for p in primes:
        if p*p > remaining:
            break
        while remaining % p == 0:
            factors.append(p)
            remaining //= p
    if remaining > 1:
        factors.append(remaining)
    return factors


def verify_witness(x, q, p, coordinates, expected):
    n = p+q
    assert x+x//2 < n <= 2*x and n % 30 in (4, 16)
    assert 5*x//6 < q <= 7*x//8 and q % 1050 == 347
    fs = dict(zip(("q", "t", "v", "u", "p", "p+2"), coordinates))
    assert len(fs["q"]) == len(fs["p"]) == 1
    assert len(fs["p+2"]) <= 2 and len(fs["v"]) <= 2
    all_factors = sum(coordinates, [])
    assert len(set(all_factors)) == len(all_factors)
    assert min(all_factors) > 31
    assert len(fs[expected]) == 2 and fs[expected][0]**5 > x**2
    other = "u" if expected == "t" else "t"
    assert len(fs[other]) == 1
    if expected == "t":
        r = fs["t"][0]
        assert r**1000 < x**491 and r**1000 > x**105
        assert r**100000 < x**46944 or r**100000 > x**47056
    print("truncated second/third moments both equal one on composite", expected,
          "X, n, p, q:", x, n, p, q, "factors:", fs)


def finite_examples():
    x = 10**9
    primes = primes_up_to(isqrt(2*x)+1)
    left = []
    for p in range(8*x//10, 8*x//10+10000):
        if p % 30 not in (17, 29):
            continue
        fp, fp2 = factor(p, primes), factor(p+2, primes)
        if len(fp) == 1 and len(fp2) <= 2 and len(fp2) == len(set(fp2)) and min(fp2) > 31:
            left.append((p, fp, fp2))
    assert left
    missing = {"t", "u"}
    lo = 5*x//6
    for q in range(lo+1+(347-lo-1) % 1050, 7*x//8+1, 1050):
        right = [factor(m, primes) for m in (q, q+6, q+2, (q+8)//5)]
        fq, ft, fv, fu = right
        if len(fq) != 1 or len(fv) > 2 or min(sum(right, [])) <= 31:
            continue
        if len(set(sum(right, []))) != len(sum(right, [])):
            continue
        for label, fs, other in (("t", ft, fu), ("u", fu, ft)):
            if label not in missing or len(fs) != 2 or len(other) != 1 or fs[0]**5 <= x**2:
                continue
            if label == "t":
                r = fs[0]
                if r**1000 >= x**491 or x**46944 <= r**100000 <= x**47056:
                    continue
            for p, fp, fp2 in left:
                row = right + [fp, fp2]
                if len(set(sum(row, []))) == len(sum(row, [])):
                    verify_witness(x, q, p, row, label)
                    missing.remove(label)
                    break
        if not missing:
            return
    assert not missing


def comparison_discrepancy():
    tau = Q(2, 5)

    def rational_primitive(x):
        return -x**4/2 + Q(5, 3)*x**3 - x**2/2 - x

    lo, hi = log_interval((1-A)/(1-tau))
    tagged = rational_primitive(tau) - rational_primitive(A)
    balanced = log_interval(BETA*(1-tau)/(tau*(1-BETA)))
    bounds = tagged+lo+balanced[0], tagged+hi+balanced[1]
    assert Q(491865, 10**6) < bounds[0] < bounds[1] < Q(491866, 10**6)
    print("comparison physical two-prime column, short J2/J3 excess interval:",
          *(float(v) for v in bounds))
    def raw_primitive(z):
        return 3*z**4/2 - 7*z**5/5 + z**6/3

    raw23 = raw_primitive(tau)-raw_primitive(A) + BETA-tau
    raw1 = (tau**2-A**2)/2 + BETA-tau
    assert Q(30, 100) < raw23/(BETA-A) < Q(31, 100)
    assert raw1 > raw23 > BETA-tau
    print("physical log-r log-s calibration, J2/J3 and J1 raw coefficients:",
          float(raw23/24), float(raw1/24), "fraction of center:", float(raw23/(BETA-A)))


def joint_moment_rates(tau, upsilon, k, l, single_rate):
    assert A <= tau < Q(1, 2) and C <= upsilon < RADIUS-C and tau+upsilon < Q(1, 2)
    double_rate = min(EULER_HI*A/(RADIUS-2*C),
                      EULER_HI*A*C/(upsilon*(RADIUS-upsilon-C)))

    def integral(cut, power, shift):
        degree = 4*power + shift
        return (1-2*cut)**degree / degree

    double = double_rate * integral(tau, k, 1) * (1-2*upsilon)**(4*l) / 2
    upper_loss = single_rate*(integral(tau, k, 1)+integral(upsilon, l, 1)) + double
    lower_loss = single_rate*(integral(tau, k, 3)+integral(upsilon, l, 3)) + 3*double
    return upper_loss, lower_loss


def frozen_middle():
    c14 = Q(15, 10000)
    h = Q(63, 1000)
    high = EULER_HI*c14**2/(h*(RADIUS-A-h))
    tagged = 2*EULER_HI**2*c14**2/(RADIUS-h/2-A)**2
    tagged *= 2*(h-c14)-(h**2-c14**2)
    rate = high+tagged
    fee = 2*rate*companion_integral(3, 3)
    assert rate < Q(909, 10**6)
    assert fee < Q(718, 10**11)
    print("frozen P14, only a t-prime marker; all false-u rate and deficit upper:",
          float(rate), float(fee))
    terminal = Q(49999, 100000)
    real_rate = unlabelled_rate(Q(73, 1000)) + weighted_labelled_rate(Q(73, 1000))
    near_fee = real_rate*odds_integral(terminal, Q(1, 2))
    assert near_fee < Q(1328, 10**11)
    print("unrestricted t with a single short t-prime marker; false balanced t upper:",
          float(near_fee))


def separate_short_tags():
    terminal = Q(49999, 100000)
    real_rate = unlabelled_rate(Q(73, 1000)) + weighted_labelled_rate(Q(73, 1000))
    positive_error = 2 * real_rate * odds_integral(terminal, Q(1, 2))
    assert positive_error < Q(2656, 10**11)
    a = Q(104, 1000)
    weighted_joint_upper = 2 * EULER_HI**2 * C**2 / (RADIUS-a)**2
    assert weighted_joint_upper < Q(299, 10**6)
    signed_upper = Q(299, 10**6) - 2*a*(1-a)*Q(106, 10000)
    assert signed_upper < -Q(167, 100000)
    print("two additive short labels, true-q positive error; separated signed upper:",
          float(positive_error), float(signed_upper))


def finite_right_lower_bounds():
    true_counts = ((198, 199), (1446, 1456), (10281, 10080))
    expected = ((318053, 319674), (2314587, 2330803), (16369121, 16043175))
    for k, (counts, targets) in enumerate(zip(true_counts, expected), start=9):
        x = 10**k
        lo, upper = 5*x//6, 7*x//8
        values = []
        for b, count, target in zip((347, 647), counts, targets):
            total = (upper-b)//1050 - (lo-b)//1050
            value = Q(99, 100)*2*Q(9, 100)*Q(91, 100)*count - Q(2*total, 8**6)
            assert value > Q(target, 10000)
            values.append(float(value))
        print("finite prepared signed right zero lower, X and wheels 347,647:", x, *values)


def main():
    check_euler()
    rate = unlabelled_rate(Q(73, 1000)) + weighted_labelled_rate(Q(73, 1000))
    for cutoff, k, limit in [(Q(1, 5), 3, Q(3335, 10**11)),
                             (Q(1, 8), 8, Q(758, 10**12)),
                             (Q(24, 100), 3, Q(519, 10**11))]:
        fee = rate * (1-2*cutoff)**(4*k+1)/(4*k+1)
        assert fee < limit
        print("one short prime marker; exponent, power, leakage upper:", cutoff, k, float(fee))
    comparison_discrepancy()
    frozen_middle()
    separate_short_tags()
    finite_right_lower_bounds()
    for tau, upsilon, k, l, lower_cap in [
            (Q(1, 5), Q(1, 5), 3, 3, Q(2708, 10**11)),
            (Q(26, 100), Q(23, 100), 3, 3, Q(2727, 10**12)),
            (Q(1, 5), Q(1, 8), 5, 8, Q(518, 10**12))]:
        upper, lower = joint_moment_rates(tau, upsilon, k, l, rate)
        assert lower < lower_cap
        print("short-label product level, majorant excess, minorant deficit upper:",
              tau+upsilon, float(upper), float(lower))
    finite_examples()


if __name__ == "__main__":
    main()
