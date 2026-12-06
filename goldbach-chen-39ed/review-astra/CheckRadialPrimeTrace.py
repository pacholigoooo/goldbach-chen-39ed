"""Exact feasibility of the center-dependent square minorizing the score."""

from fractions import Fraction


ROWS = [
    (5511, 6, 2, ".17", ".841", 38, ".0056", 37, 2845843),
    (41588, 8, 2, ".13", ".761", 102, ".0100", 38, 7682180),
    (309661, 10, 2, ".105", ".711", 279, ".0150", 40, 3993671),
    (309661, 10, 3, ".205", ".911", 279, ".0075", 41, 4160062),
    (309661, 10, 3, ".24", ".981", 279, ".0500", 32, 24328401),
    (309661, 10, 3, ".2499999", ".9999999", 279, ".0650", 31, 26001132),
]

EXTENDED = [
    (150, "4.702", 2, ".2499999", ".9999999", 7, ".065", 18, 27838090),
    (150, "4.702", 2, ".245", ".991", 7, ".065", 18, 5857728),
    (150, "4.702", 2, ".235", ".971", 7, ".047", 19, 2828339),
    (150, "4.702", 2, ".22", ".941", 7, ".012", 23, 9289668),
    (5511, "6", 2, ".17", ".841", 38, ".0098", 29, 14810),
    (41588, "8", 2, ".13", ".761", 102, ".015", 31, 8347134),
    (309661, "10", 2, ".105", ".711", 279, ".023", 33, 1837116),
    (309661, "10", 3, ".205", ".911", 279, ".012", 34, 2128557),
    (309661, "10", 3, ".24", ".981", 279, ".087", 28, 1363681),
    (309661, "10", 3, ".2499999", ".9999999", 279, ".085", 28, 92770391),
]


def check_row(size, ratio, centers, level, window, exponent, width, rank, lower, *, extended=False):
    radius = Fraction(level)
    companion_width = Fraction(width)
    if extended:
        extra = Fraction(".08")
        reserve = extra / radius
        center_width = 1 - companion_width
        divisor_level = radius + extra
        assert Fraction(window) > max(Fraction(1, 3) + 2 * divisor_level, 3 * divisor_level)
    else:
        reserve = companion_width
        center_width = 1 - companion_width - reserve
    assert 0 < center_width and Fraction(window) > Fraction(1, 2) + 2 * radius
    radial_energy = Fraction(exponent * size * (size + 2 * exponent), 2 * (2 * exponent - 1))
    companion_cost = radial_energy / (size * radius * companion_width) + 2
    bracket = radius - companion_cost / (reserve * 2 ** (rank + 1))
    assert bracket > 0
    margin = center_width * Fraction(ratio) * bracket - (centers - 1)
    units = margin.numerator * 10**9 // margin.denominator
    assert units == lower and units > 0
    print(f"k={size}, centers={centers}, companion rank<={rank}, net>={units}/10^9")


if __name__ == "__main__":
    for parameters in ROWS:
        check_row(*parameters)
    for parameters in EXTENDED:
        check_row(*parameters, extended=True)
