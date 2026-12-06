"""Outward rational bounds for the restricted cubic and quartic angular mass."""

from fractions import Fraction as Q
from math import ceil, floor


def sorted_three_prime_integrand_upper(x):
    # log((1-2*x)/x) = 2 atanh((1-3*x)/(1-x)).
    z = (1 - 3*x) / (1 - x)
    series = sum(z**(2*j + 1) / (2*j + 1) for j in range(6))
    tail = z**13 / (13 * (1 - z*z))
    return 2 * (series + tail) / (x * (1 - x))


def bounded_angle(lower, upper_weight, cells=4096):
    width = (Q(1, 3) - lower) / cells
    scale = 10**15
    total = 0
    for j in range(cells):
        x = lower + j * width
        # The first factor is decreasing and the nonnegative second is increasing.
        value = width * sorted_three_prime_integrand_upper(x) * upper_weight(x + width)
        total += ceil(scale * value)
    return Q(total, scale)


def unmarked_angle_lower(lower, cells=4096):
    width = (Q(1, 3) - lower) / cells
    scale = 10**15
    total = 0
    for j in range(1, cells + 1):
        x = lower + j * width
        z = (1 - 3*x) / (1 - x)
        partial = 2 * sum(z**(2*h + 1) / (2*h + 1) for h in range(6))
        total += floor(scale * width * partial / (x * (1 - x)))
    return Q(total, scale)


def upper_decimal(value, places=9):
    return f"{ceil(10**places * value) / 10**places:.{places}f}"


def lower_decimal(value, places=9):
    return f"{floor(10**places * value) / 10**places:.{places}f}"


def main():
    radius, level = Q(".24965"), Q(".4993")
    assert 2 * radius == level
    base, localized_base = Q(".038213917"), Q(".005775757")
    coefficient = 6 * Q("1.783")**3 * Q("1.002") * Q(".076")**2 * Q(".024") / radius**3
    quartic = (1 - 4*radius)**3 / (6 * radius**4)

    def large_prime_divisor_cost(x):
        return min(Q(1), 8 * (2*x - level) / (level - x))

    cubic = bounded_angle(radius, large_prime_divisor_cost)
    fee = coefficient * (cubic + 3 * quartic)
    unmarked_fee = coefficient * unmarked_angle_lower(radius)
    assert coefficient < Q(".303611")
    assert fee < Q(".03725") and base - fee > Q(".00096")
    assert unmarked_fee > Q(".0450799")
    print("unrestricted cubic charge down", lower_decimal(unmarked_fee))
    print("half-level cubic angular upper", upper_decimal(cubic))
    print("quartic angular upper per axis", upper_decimal(quartic))
    print("total fee up / net down", upper_decimal(fee), lower_decimal(base - fee))

    # One simpler alternative still fits on the optional three-smallest-factor bank.
    high = Q(".304")
    localized_fee = coefficient * bounded_angle(high, lambda x: Q(1))
    assert localized_base - localized_fee > Q(".00044")
    print("localized .304 fee up / net down", upper_decimal(localized_fee),
          lower_decimal(localized_base - localized_fee))


if __name__ == "__main__":
    main()
