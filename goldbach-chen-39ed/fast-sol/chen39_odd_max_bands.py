"""Rational upper bounds for 39ed's largest-prime-factor bands.

All comparisons use integer arithmetic or Fraction. The decimal output is
only a presentation of bounds certified by the assertions in main().
"""

from fractions import Fraction
from math import factorial


GRID = 1000
SCALE = 10**18
ROUGH = Fraction(1, 200)


def ceiling(x):
    return -(-x.numerator // x.denominator)


def logarithm_two_upper():
    x = Fraction(1, 3)
    terms = 20
    partial = 2 * sum(x ** (2*j + 1) / (2*j + 1) for j in range(terms))
    tail = 2 * x ** (2*terms + 1) / ((2*terms + 1) * (1 - x*x))
    return partial + tail


def selberg_multiplier_upper():
    h = Fraction(1, 4) - Fraction(1, 10**13)
    a = Fraction(1, 13)
    d1 = Fraction(19, 40) - Fraction(1, 10**12)
    d2 = Fraction(1, 40)
    s = h/a
    log_two = logarithm_two_upper()
    assert s > 2
    dickman_lower = 3 - 2*log_two - (Fraction(11, 4) - 2*log_two)/s
    assert dickman_lower > 0
    return d1*d2/(4*h*a*dickman_lower)


def max_band_mass(k, alpha, beta):
    """Upper the unweighted stock integral with alpha <= largest <= beta."""
    dimensions = k - 1
    assert Fraction(1, k) <= alpha <= beta <= 1
    assert (GRID * ROUGH).denominator == 1
    low_index = int(GRID * ROUGH)
    low_sum = max(dimensions * low_index, ceiling(GRID*(1 - beta) - dimensions))
    high_sum = int(GRID*(1 - alpha))
    high_index = min(ceiling(GRID*beta) - 1, high_sum - (dimensions - 1)*low_index)
    if low_sum > high_sum:
        return Fraction(0)

    # By convexity of 1/x the trapezoid bounds the reciprocal mass of each
    # cell i/GRID <= x < (i+1)/GRID by (1/i + 1/(i+1))/2.
    weights = {
        i: ceiling(SCALE * Fraction(2*i + 1, 2*i*(i + 1)))
        for i in range(low_index, high_index + 1)
    }
    coefficients = [1] + [0] * high_sum
    for j in range(dimensions):
        following = [0] * (high_sum + 1)
        for i, weight in weights.items():
            start = j * low_index
            stop = min(j * high_index, high_sum - i)
            for previous in range(start, stop + 1):
                following[previous + i] += weight * coefficients[previous]
        coefficients = following

    stock = Fraction(0)
    for index_sum in range(low_sum, high_sum + 1):
        last_lower = max(alpha, 1 - Fraction(index_sum + dimensions, GRID))
        stock += Fraction(coefficients[index_sum], SCALE**dimensions) / last_lower
    return stock / factorial(dimensions)


def full_eleven_mass_lower():
    """Lower c_11(200) using the monotone Cai recurrence on a rational grid."""
    steps = 256
    stop = 200 * steps
    preceding = [0]*steps + [SCALE]*(stop + 1 - steps)
    for k in range(2, 12):
        following = [0] * (stop + 1)
        subtotal = 0
        for i in range(k*steps + 1, stop + 1):
            j = i - steps - 1
            subtotal += preceding[j] // (j + 1)
            following[i] = subtotal
        preceding = following
    return Fraction(preceding[-1], SCALE)


def main():
    multiplier = selberg_multiplier_upper()
    # Room for both the fixed low upper-weight loss and asymptotic errors.
    assert multiplier < Fraction("0.129281045")
    assert multiplier * Fraction(1001, 1000) < Fraction(13, 100)
    print(f"mixed Selberg multiplier upper before losses: {float(multiplier):.10f}")

    low_bands = (
        (3, "0.338", "0.00114"),
        (5, "0.224", "0.00084"),
        (7, "0.184", "0.00097"),
        (9, "0.164", "0.00097"),
        (11, "0.159", "0.00144"),
    )
    cap = Fraction(0)
    for k, upper, advertised in low_bands:
        stock = max_band_mass(k, Fraction(1, k), Fraction(upper))
        assert stock < Fraction(advertised)
        cap += Fraction(advertised)
        print(f"k={k:2d}, max <= {upper}: integral {float(stock):.10f} < {advertised}")
    assert cap == Fraction("0.00536")
    assert Fraction(13, 100)*cap < Fraction("0.00070")

    high_eleven = max_band_mass(11, Fraction("0.85"), Fraction(1))
    assert high_eleven < Fraction("0.00024")
    assert Fraction(13, 100)*(cap + Fraction("0.00024")) < Fraction("0.00073")
    print(f"k=11, max > 0.85: integral {float(high_eleven):.10f} < 0.00024")

    full_eleven = full_eleven_mass_lower()
    assert full_eleven > Fraction("0.57")
    print(f"unfiltered k=11: integral {float(full_eleven):.10f} > 0.57")

    available = Fraction("0.0026") - Fraction(1, 1024) - Fraction("0.0006")
    assert available - Fraction("0.00070") > Fraction("0.0003")
    assert available - Fraction("0.00073") > Fraction(1, 4000)
    print("combined budget with 0.0006 additional debit leaves > Mcal/4000, including high k=11")


if __name__ == "__main__":
    main()
