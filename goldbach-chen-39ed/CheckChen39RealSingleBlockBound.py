"""Certify the fixed-pool bound that retains the true companion."""

from fractions import Fraction

from CheckChen39TaggedBlockBound import log_upper, round_up


def main():
    sieve_exponent = Fraction(7, 30)
    level = Fraction(499, 1000)
    slack = level / (2 * sieve_exponent) - 1
    assert slack == Fraction(97, 1400)

    cells = 64
    first_right = Fraction(1, cells)
    assert 2 / (1 - sieve_exponent * first_right) < 3
    first_upper = (
        sieve_exponent * first_right / slack
        * (4 + log_upper(1 / (sieve_exponent * first_right)))
    )
    upper = first_upper
    extremal_cell = 0
    for cell in range(1, cells):
        left = Fraction(cell, cells)
        right = Fraction(cell + 1, cells)
        log_term = log_upper(1 / (sieve_exponent * left))
        bracket = (
            (1 - left / 2) * (1 + log_term)
            + (2 - 5 * left / 4) / (1 - sieve_exponent * left)
        )
        cell_upper = sieve_exponent * right / (slack + right) * bracket
        if cell_upper > upper:
            upper = cell_upper
            extremal_cell = cell
    assert upper < Fraction(487, 500)

    label_cutoff = Fraction(1, 10**6)
    integer_level = Fraction(995, 1000)
    assert (integer_level - label_cutoff) / (2 * sieve_exponent) - 1 > 1
    assert (integer_level - Fraction(1, 2)) / (2 * sieve_exponent) - 1 > 0
    small_labels = (
        Fraction(1001, 500) / sieve_exponent
        * label_cutoff * (2 + log_upper(sieve_exponent / label_cutoff))
    )
    assert small_labels < Fraction(3, 20000)

    total = Fraction(1001, 1000) * upper + small_labels
    assert total < Fraction(39, 40)
    print("first cell upper", round_up(first_upper))
    print("largest cell upper", round_up(upper), "cell", extremal_cell)
    print("small-label upper", round_up(small_labels))
    print("combined upper", round_up(total))


if __name__ == "__main__":
    main()
