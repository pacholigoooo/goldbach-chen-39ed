from fractions import Fraction
from math import ceil, factorial


def log_upper(numerator: int, denominator: int) -> Fraction:
    ratio = Fraction(numerator - denominator, numerator + denominator)
    terms = sum(2 * ratio ** (2 * j + 1) / (2 * j + 1) for j in range(24))
    return terms + 2 * ratio**49 / (49 * (1 - ratio**2))


def factor_tail_bound(factors: int, upper: int, threshold: Fraction) -> Fraction:
    grid = 2000
    lower = grid // 200
    scale = 10**14
    # A bin [j/grid,(j+1)/grid] has mass at most 1/j in du/u.
    weights = [(scale + j - 1) // j for j in range(lower, upper)]
    mass = [1]
    for _ in range(factors):
        new_mass = [0] * (len(mass) + len(weights) - 1)
        for i, coefficient in enumerate(mass):
            for j, weight in enumerate(weights):
                new_mass[i + j] += coefficient * weight
        mass = new_mass
    # The sum of the upper endpoints must reach the same threshold.
    min_index = ceil(threshold * grid) - factors * (lower + 1)
    return Fraction(sum(mass[min_index:]), scale**factors * factorial(factors))


if __name__ == "__main__":
    label_mass = factor_tail_bound(8, 50, Fraction(29, 200))
    factor = (54 * Fraction(1872, 1000) + Fraction(245, 100)) / 9
    second_mass = factor_tail_bound(9, 46, Fraction(1469, 10000))
    second_factor = (76 * Fraction(1872, 1000) + Fraction(251, 100)) / 10
    assert log_upper(13, 2) < Fraction(1872, 1000)
    assert label_mass < Fraction(6106, 10**9)
    assert factor * label_mass < Fraction(71, 10**6)
    assert second_mass < Fraction(1164, 10**9)
    assert second_factor * second_mass < Fraction(18, 10**6)
    print(f"Eight-label mass <= {float(label_mass):.12g}")
    print(f"Debit relative to M <= {float(factor * label_mass):.12g}")
    print(f"Nine-label mass <= {float(second_mass):.12g}")
    print(f"Second debit relative to M <= {float(second_factor * second_mass):.12g}")
