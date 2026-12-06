"""Rational sieve costs for discarding rank-dependent smooth P11 points."""

from fractions import Fraction
from math import factorial


GRID = 3000
SCALE = 10**18
ROUGH = Fraction(1, 200)
SELBERG_UPPER = Fraction(13, 100)


def ceiling(value):
    return -(-value.numerator // value.denominator)


def smooth_stock(rank, upper):
    """Upper the reciprocal simplex integral with every coordinate capped."""
    if rank * upper <= 1:
        return Fraction(0)

    dimensions = rank - 1
    low_index = int(GRID * ROUGH)
    high_index = ceiling(GRID * upper) - 1
    low_sum = max(dimensions * low_index, ceiling(GRID * (1 - upper) - dimensions))
    high_sum = int(GRID * (1 - ROUGH))

    weights = {
        i: ceiling(SCALE * Fraction(2 * i + 1, 2 * i * (i + 1)))
        for i in range(low_index, high_index + 1)
    }
    coefficients = [1] + [0] * high_sum
    for count in range(dimensions):
        following = [0] * (high_sum + 1)
        for index, weight in weights.items():
            start = count * low_index
            stop = min(count * high_index, high_sum - index)
            for subtotal in range(start, stop + 1):
                following[subtotal + index] += weight * coefficients[subtotal]
        coefficients = following

    stock = Fraction(0)
    for subtotal in range(low_sum, high_sum + 1):
        last = max(ROUGH, 1 - Fraction(subtotal + dimensions, GRID))
        stock += Fraction(coefficients[subtotal], SCALE**dimensions) / last
    return stock / factorial(rank)


def cost(short_rank, upper):
    return SELBERG_UPPER * sum(
        smooth_stock(rank, Fraction(".217") if rank <= short_rank else upper)
        for rank in range(1, 12)
    )


if __name__ == "__main__":
    baseline = Fraction(".0083")
    quotient_cap = Fraction(1, 1024)
    cases = (
        (6, ".207", ".007122", quotient_cap, ".00020"),
        (7, ".205", ".007057", quotient_cap, ".00026"),
        (8, ".202", ".007842", Fraction(0), ".00045"),
    )
    for short_rank, cutoff, bound, debit, margin in cases:
        assert cost(short_rank, Fraction(cutoff)) < Fraction(bound)
        assert baseline - debit - Fraction(bound) > Fraction(margin)
        print(f"rank <= {short_rank}: .217, otherwise {cutoff}; cost < {bound}; margin > {margin}")
