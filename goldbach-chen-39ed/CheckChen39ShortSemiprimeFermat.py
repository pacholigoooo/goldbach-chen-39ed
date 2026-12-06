"""Audit the one-base exclusion on whole dyadic intervals using integer bounds."""

from fractions import Fraction
from math import gcd


def certified_dyads(numerator, denominator, first):
    """For 2^h <= X < 2^(h+1), use r <= R and ell >= 2^h/(7R)."""
    r_bound = 0
    h = first
    while True:
        cap = 1 << ((h + 1) * numerator)
        while (r_bound + 1) ** denominator <= cap:
            r_bound += 1
        assert r_bound**denominator <= cap < (r_bound + 1) ** denominator
        mersenne_bound = (1 << (r_bound - 1)) - 1
        if 7 * r_bound * mersenne_bound >= 1 << h:
            return h, r_bound
        h += 1


def check():
    for numerator, denominator, expected_stop, expected_bound, base_exponent in [
        (89, 5000, 502, 495, Fraction(51, 50)),
        (9, 400, 378, 369, Fraction(41, 40)),
    ]:
        stop, bound = certified_dyads(numerator, denominator, 32)
        assert (stop, bound) == (expected_stop, expected_bound)
        delta = Fraction(numerator, denominator)
        margin = (1 - delta) * (1 - 1 / base_exponent) - delta
        assert margin > 0
        print(f"delta={delta}: 2^32 <= X < 2^{stop}; first inconclusive R={bound}; "
              f"smooth-product exponent margin={margin}")

    # Away from the certified size separation, base 2 really can admit a semiprime.
    r, ell = 11, 31
    m = r * ell
    assert pow(2, m - 1, m) == 1 and pow(3, m - 1, m) != 1
    assert (2 ** (r - 1) - 1) % ell == 0
    liars = sum(pow(a, m - 1, m) == 1 for a in range(1, m))
    assert liars == gcd(r - 1, ell - 1) ** 2
    print(f"Arithmetic control: m={m}, exactly {liars} passing residue classes.")


if __name__ == "__main__":
    check()
