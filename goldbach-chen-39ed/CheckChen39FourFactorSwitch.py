"""Outward integer bounds for the three- and four-prime switching integrals."""

from fractions import Fraction
from math import ceil, floor


SCALE = 10**14
LEVEL = Fraction(4999, 10000)
SIEVE_ERROR = Fraction(1, 10000)


def ceil_div(a, b):
    return -(-a // b)


def log_interval(v):
    """Return integer lower and upper bounds for SCALE * log(v), v >= 1."""
    assert v >= 1
    t = (v - 1) / (v + 1)
    lo, hi = floor(SCALE * t), ceil(SCALE * t)
    lo_sq, hi_sq = lo * lo // SCALE, ceil_div(hi * hi, SCALE)
    low_power, high_power = lo, hi
    low_sum, high_sum = 0, 0
    for idx in range(30):
        denom = 2 * idx + 1
        low_sum += 2 * low_power // denom
        high_sum += ceil_div(2 * high_power, denom)
        low_power = low_power * lo_sq // SCALE
        high_power = ceil_div(high_power * hi_sq, SCALE)
    high_sum += ceil_div(2 * high_power * SCALE, 61 * (SCALE - hi_sq))
    return low_sum, high_sum


def upper_integral(a, b, cells, scaled_upper):
    """Each integrand used here is nonnegative and nonincreasing."""
    if b <= a:
        return 0
    step = (b-a) / cells
    total = sum(scaled_upper(a + i*step) for i in range(cells))
    return ceil(step * total)


def switch_terms(eta, g, triple_cells=4096, four_cells=80):
    assert Fraction(1, 8) <= eta < g < Fraction(1, 3)
    assert eta + 4*g > 1 and 5*g > 1
    first, _ = log_interval(LEVEL/eta - 1)
    mark = ceil_div(log_interval(g*(LEVEL-eta)/(eta*(LEVEL-g)))[1], 2)

    def three_cost(x, start):
        log_upper = log_interval((1-x-start)/start)[1]
        return ceil(log_upper / (x*(1-x)))

    def four_cost(x, start):
        def inner(y):
            log_upper = log_interval((1-x-2*y)/y)[1]
            return ceil(log_upper / (x*y*(1-x-y)))
        return upper_integral(start, (1-x)/3, four_cells, inner)

    one3 = ceil_div(upper_integral(eta, g, triple_cells, lambda x: three_cost(x, g)), 2)
    no3 = upper_integral(g, Fraction(1, 3), triple_cells, lambda x: three_cost(x, x))
    one4 = ceil_div(upper_integral(eta, min(g, 1-3*g), four_cells, lambda x: four_cost(x, g)), 2)
    no4 = upper_integral(g, Fraction(1, 4), four_cells, lambda x: four_cost(x, x))
    net = floor((1-SIEVE_ERROR)*first - (1+SIEVE_ERROR)*(mark+one3+no3+one4+no4))
    return first, mark, one3, no3, one4, no4, net


if __name__ == "__main__":
    cases = (
        (Fraction(1, 8), Fraction(27, 100), Fraction(54, 1000)),
        (Fraction(3, 20), Fraction(1, 4), Fraction(19, 1000)),
        (Fraction(1, 6), Fraction(47, 200), Fraction(11, 10000)),
        (Fraction(67, 400), Fraction(47, 200), Fraction(4, 10000)),
    )
    print("eta, g, forward, mark, three-one, three-zero, four-one, four-zero, net; scale", SCALE)
    for eta, g, guaranteed in cases:
        row = switch_terms(eta, g)
        print(eta, g, *row, flush=True)
        assert row[-1] > SCALE * guaranteed
