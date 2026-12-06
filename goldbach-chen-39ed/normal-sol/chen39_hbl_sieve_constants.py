"""Rational certificate for the fixed-five switch at d=249/500 and z=X^(1/11)."""

from fractions import Fraction as Q
from math import comb, factorial


def log_bounds(x, terms=48):
    """Bound log(x) by the positive atanh series and a geometric tail."""
    assert x >= 1
    ratio = (x - 1) / (x + 1)
    ratio_sq = ratio**2
    power = ratio
    lower = Q(0)
    for index in range(terms):
        lower += 2 * power / (2 * index + 1)
        power *= ratio_sq
    upper = lower + 2 * power / ((2 * terms + 1) * (1 - ratio_sq))
    return lower, upper


def round_up(x, scale=10**16):
    return Q(-(-x.numerator * scale // x.denominator), scale)


def exp_gamma_upper():
    # For d_n = H_n - log(n) - 1/(2n), the increment is the error
    # of the one-panel trapezoid rule for 1/x on [n,n+1].  It lies
    # between zero and 1/(6n^3).  Sum the latter by integral comparison.
    n = 1024
    harmonic = sum((Q(1, k) for k in range(1, n + 1)), Q(0))
    log_two_lower, _ = log_bounds(Q(2))
    gamma = harmonic - 10 * log_two_lower - Q(1, 2 * n)
    gamma += Q(1, 6 * n**3) + Q(1, 12 * n**2)
    gamma = round_up(gamma)
    assert 0 < gamma < 1

    terms = 24
    series = sum((gamma**k / factorial(k) for k in range(terms + 1)), Q(0))
    tail = gamma ** (terms + 1) / (factorial(terms + 1) * (1 - Q(1, terms + 2)))
    return round_up(series + tail)


def marking_integral_upper(a, b, d):
    # F_0(s)=1/s up to 3.  On [3,5] the correction to s*F_0(s) is
    # the integral of log(v-2)/(v-1) from 3 to s.  Interchange the two
    # integrals and write D=d/a and v=s-3 in the inner correction.
    D = d / a
    assert 3 < (d - a) / a < 5 and 1 < (d - b) / a < 3
    baseline = round_up(log_bounds(b * (d - a) / (a * (d - b)))[1] / D)

    pieces = 64
    upper_end = D - 4
    assert 0 < upper_end < Q(3, 2)
    assert log_bounds(1 + upper_end)[1] < 1
    width = upper_end / pieces
    correction = Q(0)
    for index in range(pieces):
        left = index * width
        right = left + width
        # log(1+v)/(v+2) increases since log(1+v)<1, and the
        # other factor decreases.  The right/left product bounds each panel.
        rising_upper = log_bounds(1 + right)[1] / (right + 2)
        falling_upper = log_bounds((D - left - 3) * (D - 1) / (left + 3))[1] / D
        correction += round_up(rising_upper * falling_upper)
    return baseline + width * correction


def switching_integral_upper(a, b):
    # Composite Simpson with an explicit derivative bound for
    # log(2-3h) * (1/h + 1/(1-h)).  All node bounds round upward.
    assert b <= Q(1, 3) and log_bounds(2 - 3 * a)[1] < 1
    pieces = 256
    width = (b - a) / pieces
    simpson_total = Q(0)
    for index in range(pieces + 1):
        h = a + index * width
        node = round_up(log_bounds(2 - 3 * h)[1] / (h * (1 - h)))
        if index in (0, pieces):
            factor = 1
        else:
            factor = 4 if index % 2 else 2
        simpson_total += factor * node

    fourth_derivative_upper = Q(0)
    for k in range(5):
        log_derivative_upper = 1 if k == 0 else 3**k * factorial(k - 1)
        order = 4 - k
        reciprocal_derivative_upper = factorial(order) * (
            (1 / a) ** (order + 1) + (1 / (1 - b)) ** (order + 1)
        )
        fourth_derivative_upper += comb(4, k) * log_derivative_upper * reciprocal_derivative_upper
    remainder = (b - a) * width**4 * fourth_derivative_upper / 180
    return width * simpson_total / 3 + remainder


def main():
    a, b, d = Q(1, 11), Q(1, 3), Q(249, 500)
    switch_cutoff = Q(1, 6)
    assert 1 < d / switch_cutoff <= 3
    marking = marking_integral_upper(a, b, d)
    switching = switching_integral_upper(a, b)
    exp_gamma = exp_gamma_upper()

    marking_half_upper = exp_gamma * marking
    switching_half_upper = exp_gamma * (a / d) * switching
    assert marking_half_upper < Q(781282, 10**6)
    assert switching_half_upper < Q(178093, 10**6)

    D = d / a
    lower_f = log_bounds(D - 1)[0] / D
    # This final number is in units of 2 exp(gamma).
    net_lower = lower_f - marking / 2 - (a / (2 * d)) * switching
    assert net_lower > Q(1, 125)

    print(f"exp(gamma) upper bound: {float(exp_gamma):.12f}")
    print(f"unscaled marking half upper bound: {float(marking_half_upper):.12f}")
    print(f"unscaled switch half upper bound: {float(switching_half_upper):.12f}")
    print(f"net lower bound in units of 2 exp(gamma): {float(net_lower):.12f}")


if __name__ == "__main__":
    main()
