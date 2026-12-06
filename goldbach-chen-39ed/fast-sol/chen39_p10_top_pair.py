"""Exact rational certificates for 39ed's revised switch and new k=11 cuts."""

from fractions import Fraction
from math import factorial

from chen39_odd_max_bands import (
    GRID, ROUGH, SCALE, ceiling, full_eleven_mass_lower, selberg_multiplier_upper,
)


def log_upper(x, terms=20):
    assert x >= 1
    z = (x - 1) / (x + 1)
    partial = sum(z ** (2*j + 1)/(2*j + 1) for j in range(terms))
    tail = z ** (2*terms + 1) / ((2*terms + 1) * (1 - z*z))
    return 2 * (partial + tail)


def triangle_stock_upper(endpoint):
    """Upper the Cai N0 or P0 integral by right-endpoint rectangles."""
    cells = 2048
    step = (endpoint - 2) / cells
    total = 0
    for j in range(1, cells + 1):
        t = 2 + j * step
        total += ceiling(SCALE * step * log_upper(t - 1, terms=12) / t)
    return Fraction(total, SCALE)


def cell_coefficients(dimensions, first, last, stop):
    """Convolve outward-rounded reciprocal cell weights by their index sum."""
    weights = {
        i: ceiling(SCALE * Fraction(2*i + 1, 2*i*(i + 1)))
        for i in range(first, last + 1)
    }
    coefficients = [1] + [0] * stop
    for d in range(dimensions):
        following = [0] * (stop + 1)
        for i, weight in weights.items():
            for previous in range(d*first, min(d*last, stop - i) + 1):
                following[previous + i] += weight * coefficients[previous]
        coefficients = following
    return coefficients


def capped_last_stock(beta, second_upper, second_lower=None):
    """Upper the largest-prime cut, with a cap or a band on the runner-up."""
    dimensions = 10
    alpha = Fraction("0.159")
    min_cell = int(GRID * ROUGH)
    large_min_cell = ceiling(Fraction(GRID, 22))
    last_cell = ceiling(GRID * second_upper) - 1
    first_sum = max(dimensions * min_cell, ceiling(GRID*(1 - beta) - dimensions))
    last_sum = int(GRID * (1 - alpha))
    all_cells = cell_coefficients(dimensions, min_cell, last_cell, last_sum)
    big_min = cell_coefficients(dimensions, large_min_cell, last_cell, last_sum)

    if second_lower is not None:
        # This difference is of identical positive box weights. The omitted
        # boxes cannot have their runner-up above the requested lower bound.
        last_small = int(GRID * second_lower) - 1
        all_small = cell_coefficients(dimensions, min_cell, last_small, last_sum)
        small_with_big_min = cell_coefficients(dimensions, large_min_cell, last_small, last_sum)
    else:
        all_small = small_with_big_min = [0] * (last_sum + 1)

    stock = Fraction(0)
    for s in range(first_sum, last_sum + 1):
        weight = all_cells[s] - big_min[s] - all_small[s] + small_with_big_min[s]
        assert weight >= 0
        last_lower = max(alpha, 1 - Fraction(s + dimensions, GRID))
        stock += Fraction(weight, SCALE**dimensions) / last_lower
    return stock / factorial(dimensions)


def dominant_pair_stock(pair_lower, second_lower):
    """Upper the stock where both top factors take up most of log X."""
    dimensions = 9
    min_cell = int(GRID * ROUGH)
    stop = int(GRID * (1 - pair_lower))
    last_cell = stop - (dimensions - 1)*min_cell
    weights = cell_coefficients(dimensions, min_cell, last_cell, stop)
    stock = Fraction(0)
    for s in range(dimensions*min_cell, stop + 1):
        prefix_lower = Fraction(s, GRID)
        prefix_upper = min(1 - pair_lower, Fraction(s + dimensions, GRID))
        second_upper = (1 - prefix_lower) / 2
        largest_lower = (1 - prefix_upper) / 2
        if second_lower < second_upper:
            second_mass = (second_upper - second_lower)*(1/second_lower + 1/second_upper)/2
            stock += Fraction(weights[s], SCALE**dimensions) * second_mass / largest_lower
    return stock / factorial(dimensions)


def residual_eleven_mass_lower():
    raised = Fraction(500009, 100000000)
    v = 1/raised
    # c_10(v-1) <= (log 200)^9 / 9! throughout the initial thin band.
    assert 7 * log_upper(Fraction(2)) + log_upper(Fraction(25, 16)) < Fraction(53, 10)
    raised_debit = (200 - v) * Fraction(53, 10)**9 / (factorial(9)*(v - 1))
    assert raised_debit < Fraction("0.00017")
    a = Fraction(1, 22)
    slack = 1 - 11*a
    balanced_debit = slack**10 / (factorial(11)*factorial(10)*a**10*(a + slack))
    full = full_eleven_mass_lower()
    assert full > Fraction("0.57711")
    remaining = full - raised_debit - balanced_debit - Fraction("0.00168")
    return remaining


def main():
    old_vector_switched_stock = triangle_stock_upper(Fraction("2.145")) + triangle_stock_upper(Fraction("2.81"))
    assert old_vector_switched_stock < Fraction("0.11")
    retained = Fraction("2.25410") + 2*(Fraction("0.0068") + Fraction("0.1479"))
    switched = Fraction("1.362") * (Fraction("1.5672") + 2*Fraction("0.11"))
    signed = retained - switched - Fraction("0.424") * Fraction("0.257")
    assert signed == Fraction("0.0203656")
    assert signed > 4*Fraction("0.00505")
    print(f"N0+P0 < 0.11, via rational upper {float(old_vector_switched_stock):.10f}")
    print(f"revised P11 signed coefficient: {float(signed):.7f}")

    top_cuts = (
        ("A", capped_last_stock(Fraction("0.32"), Fraction("0.14")), Fraction("0.00252")),
        ("B", dominant_pair_stock(Fraction("0.84"), Fraction("0.33")), Fraction("0.00165")),
        ("C", capped_last_stock(Fraction("0.17"), Fraction("0.17"), Fraction("0.14")), Fraction("0.00140")),
    )
    stock_total = Fraction(0)
    for name, measured, upper in top_cuts:
        assert measured < upper
        stock_total += upper
        print(f"new region {name}: integral {float(measured):.10f} < {float(upper):.5f}")
    assert selberg_multiplier_upper() * Fraction(1001, 1000) < Fraction("0.13")
    assert Fraction("0.13") * stock_total < Fraction("0.00073")
    count_after_debits = Fraction("0.00505") - Fraction(1, 1024) - Fraction("0.0006") - 2*Fraction("0.00073")
    assert count_after_debits > Fraction("0.002")
    print("remaining count > 0.002 Mcal after P127, old cuts, and new top-pair cuts")

    residual = residual_eleven_mass_lower()
    assert residual > Fraction("0.574")
    h = Fraction(1, 4) - Fraction(1, 10**13)
    d1 = Fraction(19, 40) - Fraction(1, 10**12)
    d2 = Fraction(1, 40)
    a = Fraction(1, 13)
    assert d1*d2/(2*(h - a/2)**2) > Fraction("0.13")
    low_tail = Fraction(3, 1) * Fraction(4, 10**17) / Fraction(1, 10**6)
    assert (1 - low_tail)*d1*d2/(2*(h + Fraction(1, 10**6))**2) > Fraction("0.094")
    assert 4*Fraction("0.094")*Fraction("0.574") > Fraction("0.215")
    print(f"preexisting right geometry leaves unfiltered k=11 mass > 0.574 (lower certificate {float(residual):.9f})")


if __name__ == "__main__":
    main()
