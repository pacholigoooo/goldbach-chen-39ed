"""Exact truncations of T^6 Delta^5 in the basis of powers of Delta modulo 2."""

from math import isqrt


def powers_of_delta(degree, precision):
    mask = (1 << (precision + 1)) - 1
    squares = [j * j for j in range(1, isqrt(precision) + 1, 2)]
    power = 1
    for exponent in range(degree + 1):
        yield exponent, power
        product = 0
        for square in squares:
            product ^= power << square
        power = product & mask


def least_exponent(series):
    if not series:
        raise ValueError("The first discrepancy lies beyond the truncation.")
    return (series & -series).bit_length() - 1


def delta_unit_coefficient(power, degree):
    """Return [T^degree](Delta/T)^power modulo 2, including negative powers."""
    if degree < 0:
        return 0
    modulus = 1
    while 8 * modulus <= degree:
        modulus *= 2
    power %= modulus
    mask = (1 << (degree + 1)) - 1
    value = 1
    spacing = 1
    while power:
        if power & 1:
            product = 0
            for j in range(1, isqrt(degree // spacing + 1) + 1, 2):
                product ^= value << (spacing * (j * j - 1))
            value = product & mask
        power >>= 1
        spacing *= 2
    return (value >> degree) & 1


def check(degrees):
    precision = 8 * max(degrees) + 1024
    powers = dict(powers_of_delta(max(degrees), precision + 6))
    mask = (1 << (precision + 1)) - 1
    shifted = (powers[5] << 6) & mask
    # Delta^5 = Delta(T) Delta(T^4) by Frobenius in characteristic two.
    direct = 0
    odds = range(1, isqrt(precision) + 1, 2)
    for x in odds:
        for y in odds:
            exponent = 6 + x * x + 4 * y * y
            if exponent > precision:
                break
            direct ^= 1 << exponent
    assert shifted == direct

    # Right-shifting starts at nonnegative exponents and removes the Laurent term T^-3.
    backward = powers[3] >> 6
    for name, series, row in (("forward", shifted, 3), ("backward", backward, 5)):
        residual = series
        count = 0
        for exponent, power in powers.items():
            assert least_exponent(power) == exponent
            coefficient = (residual >> exponent) & 1
            if name == "forward":
                independent = delta_unit_coefficient(5 - exponent, exponent - 11)
            else:
                independent = delta_unit_coefficient(3 - exponent, exponent + 3)
                independent ^= delta_unit_coefficient(-exponent, exponent + 3)
            assert coefficient == independent
            if coefficient:
                assert exponent % 8 == row
                count += 1
                residual ^= power & mask
            if exponent in degrees:
                mismatch = least_exponent(residual)
                assert mismatch > exponent and mismatch % 8 == row
                print(name, exponent, count, mismatch)


if __name__ == "__main__":
    check({11, 31, 63, 127, 255, 511, 1023})
