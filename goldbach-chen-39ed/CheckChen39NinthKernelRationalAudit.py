"""Exact rational certificates for the ninth-degree directed kernels."""

from fractions import Fraction as F
from math import comb, factorial


def multiply(left, right):
    product = [F(0)] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            product[i + j] += a * b
    return product


def value(coefficients, point):
    return sum(coefficient * point**degree for degree, coefficient in enumerate(coefficients))


def half_interval_integral(coefficients, lower=F(0), upper=F(1, 2)):
    total = F(0)
    for k, coefficient in enumerate(coefficients):
        for j in range(k + 1):
            power = k + j + 1
            total += coefficient * (-1)**j * comb(k, j) * (upper**power - lower**power) / power
    return total


def check_kernel(rho, numerator, denominator, expected_integral):
    degrees = (3, 5, 7, 9)
    assert sum(numerator) == denominator
    coefficients = [F(a, denominator) for a in numerator]
    symmetric_powers = (
        (0, -3, 0, 0, 0),
        (0, -5, 5, 0, 0),
        (0, -7, 14, -7, 0),
        (0, -9, 27, -30, 9),
    )
    combined = [sum(a * b[k] for a, b in zip(coefficients, symmetric_powers)) for k in range(5)]
    scale = 3 / (F(6, 35) - F(9, 35) * rho + F(3, 20) * rho**2)
    factored = multiply([0, scale], multiply([F(1, 4), -1], [rho**2, -2 * rho, 1]))
    assert combined == factored
    assert half_interval_integral(combined[1:]) == expected_integral

    taylor = [sum(a * comb(d, i) for a, d in zip(numerator, degrees)) for i in range(10)]
    assert taylor[0] == denominator and all(a < 0 for a in taylor[1:])
    assert numerator[2] > 0 and numerator[1] < 0 and numerator[3] < 0
    assert numerator[0] + F(numerator[1], 16) + F(numerator[3], 4096) > 0
    return scale, combined


def main():
    check_kernel(F(1, 10), (39515, -71232, 51900, -14000), 6183, F(5, 1374))
    scale, _ = check_kernel(F(1, 8), (24395, -44268, 32640, -8960), 3807, F(11, 2538))
    assert scale / 16384 == F(35, 27072)
    rho = F(11, 60)
    scale, combined = check_kernel(rho, (140035, -257908, 195600, -56000), 21727, F(1415, 130362))
    assert scale == F(504000, 21727)
    assert F(233, 10**6) < half_interval_integral(combined[1:], F(337, 2000)) < F(234, 10**6)

    assert F(factorial(7), factorial(5) * 6) == 7
    assert F(factorial(9), factorial(7) * 6) == 12
    assert F(factorial(9), 2 * factorial(5) * 36) == 42
    assert F(factorial(9), factorial(5)) * (F(1, 120) - F(1, 72)) == -F(84, 5)
    assert F(195600, 56000) == F(489, 140) < F(7, 2)

    linear = F(3, 16) - rho / 2
    constant = rho * (1 - rho) / 5 - F(3, 80)
    assert linear == F(23, 240)
    assert constant + linear / 4 - F(7, 24 * 16) + F(7, 60 * 64) == -F(1, 288000)
    assert F(7, 60) * (F(1, 8) - F(1, 23)) == F(7, 736) > F(1, 120)
    assert linear - F(7, 20) * F(7, 25) < 0
    assert linear - F(7, 12) * F(1, 4) + F(7, 30) * F(4, 25) < 0

    other = [F(0)] * 10
    for degree, coefficient in zip((3, 5, 7, 9), (1220, -2256, 1725, -500)):
        other[degree] = F(coefficient, 189)
    assert sum((-1)**j * comb(5, j) * value(other, F(5 - j, 5)) for j in range(6)) == F(8192, 21875)
    print("Verified finite-scale correction, ninth-degree factorizations, exact integrals, and all-rank rational margins.")


if __name__ == "__main__":
    main()
