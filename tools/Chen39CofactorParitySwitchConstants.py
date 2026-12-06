from fractions import Fraction
from math import factorial


def log_bounds(value: Fraction, terms: int = 16) -> tuple[Fraction, Fraction]:
    """Rational bounds for log(value), valid for value >= 1."""
    assert value >= 1
    ratio = (value - 1) / (value + 1)
    ratio_squared = ratio * ratio
    power = ratio
    partial = Fraction(0)
    for index in range(terms):
        partial += power / (2 * index + 1)
        power *= ratio_squared
    lower = 2 * partial
    return lower, lower + 2 * power / ((2 * terms + 1) * (1 - ratio_squared))


def numerator_upper(sieve_ratio: Fraction) -> Fraction:
    """Upper bound for s F(s)/(2 exp(gamma)) in the needed range."""
    if sieve_ratio <= 3:
        return Fraction(1)
    log_lower, _ = log_bounds((sieve_ratio - 1) / 2)
    return sieve_ratio - 2 - 2 * log_lower


def round_up(value: Fraction, scale: int) -> int:
    scaled = value * scale
    return -(-scaled.numerator // scaled.denominator)


def integral_bounds() -> tuple[Fraction, Fraction]:
    cut = Fraction(1, 11)
    end = Fraction(1, 3)
    level = Fraction(249, 500)
    bins = 4096
    scale = 10**12
    width = (end - cut) / bins
    marked_sum = 0
    switched_sum = 0
    for index in range(bins):
        left = cut + index * width
        right = left + width
        upper_ratio = (level - left) / cut
        lower_ratio = (level - right) / cut
        marked = numerator_upper(upper_ratio) / (left * lower_ratio)
        _, switched_log = log_bounds(2 - 3 * left)
        switched = switched_log / (left * (1 - left))
        marked_sum += round_up(marked, scale)
        switched_sum += round_up(switched, scale)
    return marked_sum * width / scale, switched_sum * width / scale


def main() -> None:
    cut = Fraction(1, 11)
    level = Fraction(249, 500)
    marked_upper, switched_upper = integral_bounds()
    log_three_lower, _ = log_bounds(Fraction(3))
    log_two_lower, log_two_upper = log_bounds(Fraction(2))
    harmonic_128 = sum(Fraction(1, k) for k in range(1, 129))
    gamma_lower = harmonic_128 - 7 * log_two_upper - Fraction(1, 256)
    gamma_upper = harmonic_128 - 7 * log_two_lower
    assert gamma_lower > 0
    exp_gamma_lower = sum(gamma_lower**k / factorial(k) for k in range(13))
    assert exp_gamma_lower > Fraction(178, 100)
    assert gamma_upper < log_two_lower

    marked_certificate = Fraction(43881, 100000)
    switched_certificate = Fraction(548, 1000)
    lower_certificate = Fraction(5493, 10000)
    assert marked_upper < marked_certificate
    assert switched_upper < switched_certificate
    assert log_three_lower / 2 > lower_certificate

    normalized_margin = lower_certificate - marked_certificate - cut * switched_certificate / level
    assert normalized_margin > 0
    margin = Fraction(178, 100) * normalized_margin
    assert margin > Fraction(18, 1000)
    vector_error = Fraction(6, 10000)
    assert margin - vector_error > Fraction(18, 1000)
    print(f"marked integral divided by 2 exp(gamma), upper sum: {float(marked_upper):.12f}")
    print(f"switched integral, upper sum: {float(switched_upper):.12f}")
    print(f"margin before vector error, lower bound: {float(margin):.12f}")
    print(f"margin after vector error, lower bound: {float(margin - vector_error):.12f}")


if __name__ == "__main__":
    main()
