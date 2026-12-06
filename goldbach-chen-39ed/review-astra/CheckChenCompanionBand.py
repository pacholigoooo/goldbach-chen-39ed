"""Rational lower bound for a simultaneous lower and upper least-factor cut."""

from fractions import Fraction


def log_bounds(value):
    if value < 1:
        low, high = log_bounds(1 / value)
        return -high, -low
    ratio = (value - 1) / (value + 1)
    term = ratio
    total = Fraction(0)
    for index in range(12):
        total += 2 * term / (2 * index + 1)
        term *= ratio**2
    return total, total + 2 * term / (25 * (1 - ratio**2))


def odds(value):
    return value / (1 - value)


rough = Fraction("0.28035128923")
old_cut = Fraction("0.2927368")
old_margin = Fraction("0.000000873259")
reverse_gain = Fraction("0.01469131")
triple_area = Fraction("0.01067395")
forward_gains = Fraction(2798376999695 + 1480700013435, 2**45)
ordinary_level = Fraction("0.4999")
reserve = Fraction(1, 100000)


def lower_margin(beta_max, upper_cut_min, level):
    lower_cut = beta_max + reserve
    upper_cut = upper_cut_min - reserve
    lower_area, _ = log_bounds(odds(lower_cut) / odds(rough))
    _, extra_debit = log_bounds(odds(lower_cut) / odds(old_cut))
    _, large_area = log_bounds(1 / odds(upper_cut))
    return (
        old_margin
        - Fraction(10, 3) * extra_debit
        + reverse_gain * (lower_area + triple_area)
        + forward_gains
        - 2 * large_area / level
    )


def main():
    # The combined lower-angle charge is decreasing in its upper endpoint.
    # The upper-angle charge is decreasing in its lower endpoint.
    width = Fraction(1, 10000)
    for name, level, intercept, slope in (
        ("ordinary", ordinary_level, Fraction("0.800"), Fraction(1)),
        ("Li", Fraction("0.600"), Fraction("0.860"), Fraction("1.2")),
    ):
        # The largest-factor exponent is intercept - slope * beta.
        cells = []
        for index in range(2810, 2990):
            lower_beta = index * width
            upper_cut = 1 - intercept + slope * lower_beta
            margin = lower_margin(lower_beta + width, upper_cut, level)
            cells.append((index, margin))
        index, lower = min(cells, key=lambda cell: cell[1])
        enclosure = (10**12 * lower).__floor__()
        print(f"{name}: {len(cells)} cells, worst lower beta {index}/10000")
        print(f"margin at least {enclosure}/10^12")
        assert enclosure > 4000000000

    smallest_axis = Fraction("0.477")
    slot_slack = Fraction("0.0001")
    level = Fraction("0.600")
    first_exponent = 4 * level - 3 * smallest_axis + Fraction(7, 2) * slot_slack
    second_exponent = (107 * level - 68 * smallest_axis + 91 * slot_slack) / 32
    assert first_exponent < Fraction("0.970")
    assert second_exponent < Fraction("0.994")


if __name__ == "__main__":
    main()
