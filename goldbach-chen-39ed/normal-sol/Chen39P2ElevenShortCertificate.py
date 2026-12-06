"""Outward rational bounds for the shortened t mark and the two inverse tails."""

from fractions import Fraction as Q
from pathlib import Path
from math import factorial
import sys

HERE = Path(__file__).resolve()
sys.path.insert(0, str(HERE.parents[2] / "tools"))
sys.path.insert(0, str(HERE.parents[1] / "astra-central" / "weight-part"))

from Chen39CofactorP2MomentCertificate import (
    EULER_HI,
    LEVEL,
    OUTPUT_SCALE,
    ceiling_scaled,
    check_euler,
    linear_functions,
    log_interval,
    mixed_bounds,
)
from Chen39CompanionInverseCertificate import companion_tail


def short_budgets(a, c, v_depth, bins=2048, level=LEVEL):
    low = (1 - a) / 3
    radius = level / 2
    assert c < a < radius <= low < Q(1, 3)
    f, F = linear_functions()
    mixed = mixed_bounds(a, c)
    depths = [Q(i, 4) for i in range(8, 37)]
    t_depth = (level - c * v_depth) / a
    f_t, f_v = f(t_depth), f(v_depth)
    F_t, F_v = F(t_depth), F(v_depth)
    baseline = f_t * F_v + F_t * f_v - F_t * F_v

    def upper(residual):
        vector = (F((residual - c * depth) / a) * F(depth)
                  for depth in depths if c * depth < residual)
        return min(mixed(residual), *vector)

    marked = one_low = zero_low = 0
    step = (low - a) / bins
    for i in range(bins):
        left = a + i * step
        right = left + step
        marked += ceiling_scaled(step * upper(level - right) / (2 * left))
        log_hi = log_interval((1 - left - low) / low)[1]
        one_low += ceiling_scaled(step * log_hi / (left * (1 - left)))

    step = (Q(1, 3) - low) / bins
    for i in range(bins):
        left = low + i * step
        log_hi = log_interval((1 - 2 * left) / left)[1]
        zero_low += ceiling_scaled(step * log_hi / (left * (1 - left)))

    factor = EULER_HI * a / (level - 2 * c)
    return (baseline, Q(marked, OUTPUT_SCALE),
            factor * Q(one_low, OUTPUT_SCALE),
            2 * factor * Q(zero_low, OUTPUT_SCALE))


def inverse_v(a, c, cap, level=LEVEL):
    radius = level / 2
    factor = (EULER_HI * c / (radius - a)
              + 2 * EULER_HI**2 * a * c / radius**2) / 2
    return factor * companion_tail(c, cap + 1, step=Q(1, 2000), last=40)


def inverse_q(a, c, kappa, cap, level=LEVEL):
    radius = level / 2
    factor = (EULER_HI * kappa / (radius - a - c)
              + 2 * EULER_HI**2 * kappa * a / (radius - c)**2) / 2
    return factor * companion_tail(kappa, cap + 1, step=Q(1, 2000), last=42)


def farey_relative_tail(rank):
    first = 2 * rank + 3
    return Q(2**48 * 24**first, factorial(first)) / (1 - Q(24, first + 1))


def outward(value, lower=False):
    scaled = 10**9 * value
    return Q(scaled.__floor__() if lower else scaled.__ceil__(), 10**9)


def certify():
    check_euler()
    a, c, depth = Q(189, 2000), Q(23, 5000), Q(61, 10)
    base, mark, one, zero = short_budgets(a, c, depth)
    v = inverse_v(a, c, 11)
    print("a, c, v_s, short cut:", a, c, depth, (1-a)/3)
    print("base lower, mark, one-low, zero-low and v upper:",
          outward(base, lower=True), *(outward(x) for x in (mark, one, zero, v)))
    print("net before q:", outward(base-mark-one-zero-v, lower=True))
    for qcap, kr, rank, level, expected in (
        (27, 2272000, 140, Q(49975, 100000), Q(15, 10000)),
        (26, 1140000, 140, Q(499999, 1000000), Q(2, 1000)),
        (25, 430000, 50, Q(49999, 100000), Q(3, 1000)),
        (24, 405000, 48, Q(499999, 1000000), Q(57, 100000)),
    ):
        q = inverse_q(a, c, Q(1, kr), qcap)
        low_tail = farey_relative_tail(rank)
        assert LEVEL + Q(8*(rank+2), kr) < level < Q(1, 2)
        assert low_tail < Q(1, 2)
        # Both upper sieve factors are at most 2 and exp(low_tail) < 2.
        margin = base - mark - one - zero - v - q - 8 * low_tail
        print("q cap, kappa denominator, q debit upper, low tail, net lower:",
              qcap, kr, outward(q), outward(low_tail), outward(margin, lower=True))
        assert margin > expected


if __name__ == "__main__":
    certify()
