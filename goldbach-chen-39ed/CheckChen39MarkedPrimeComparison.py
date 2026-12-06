"""Check the finite marked-prime model, local densities, and two physical 39ed rows."""

from fractions import Fraction
from itertools import product
from math import gcd, isqrt, lcm, prod


def sieve(limit):
    flags = bytearray(b"\x01") * (limit + 1)
    flags[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p * p :: p] = bytes((limit - p * p) // p + 1)
    return flags, [p for p, value in enumerate(flags) if value]


def factor(n, primes):
    factors = []
    assert primes[-1] >= isqrt(n)
    for p in primes:
        if p * p > n:
            break
        while n % p == 0:
            factors.append(p)
            n //= p
    if n > 1:
        factors.append(n)
    return factors


def check_marked(x, bands, z, flags, primes):
    rows = set()
    for choice in product(*bands):
        a = prod(choice)
        for u in primes:
            q = a * u - 6
            if q > 2 * x:
                break
            if u > z and x < q and flags[q]:
                assert q not in rows
                rows.add(q)
    independent = set()
    for q in primes:
        if x < q <= 2 * x:
            factors = factor(q + 6, primes)
            if len(factors) == len(bands) + 1 and factors[-1] > z:
                if all(sum(p in band for p in factors) == 1 for band in bands):
                    independent.add(q)
    assert independent == rows and rows
    return len(rows)


def check_local_factors(primes):
    # One full period per rational density. The prime variable is a reduced residue.
    for a, ell in product((1, 7, 11, 7 * 11), (2, 3, 5, 7, 11, 13, 17)):
        residues = [b for b in range((-6) % a, a * ell, a) if gcd(b, a * ell) == 1]
        hits = sum((b + 6) // a % ell == 0 for b in residues)
        expected = 0 if 6 % ell == 0 else Fraction(1, ell if a % ell == 0 else ell - 1)
        assert Fraction(hits, len(residues)) == expected
    z = 11
    small = [p for p in primes if p <= z]
    modulus = prod(small)
    survival = prod(Fraction(p - 1, p) for p in small)
    for d in (1, 5, 13, 65, 119):
        period = lcm(d, modulus)
        hits = sum(gcd(t, modulus) == 1 for t in range(1, period + 1, d))
        phi = sum(gcd(t, d) == 1 for t in range(1, d + 1))
        model_to_prime = Fraction(hits * phi, period) / survival
        assert model_to_prime == prod(Fraction(p - 1, p) for p in primes if z < p <= d and d % p == 0)


def check_progression_classes(primes):
    for d in (1, 8, 9, 25, 35, 49, 65, 1050, 7350):
        count = sum(gcd(c * (c + 6), d) == 1 for c in range(d))
        phi = sum(gcd(c, d) == 1 for c in range(d))
        local_factors = (Fraction(p - 1, p - 2) for p in primes if 3 < p <= d and d % p == 0)
        adjustment = prod(local_factors, start=Fraction(1))
        assert Fraction(1, count) == adjustment / phi
    for n in range(4, 210, 6):
        base = 47 if n % 5 in (1, 4) else 11
        choices = []
        for q in range(base, 1050, 150):
            left = (n - q, n - q + 2)
            right = (q, q + 2, q + 6, q + 8)
            if all(v % 7 for v in (*left, *right)):
                assert all(gcd(v, 30) == 1 for v in (*left, *right[:3]))
                assert (q + 8) % 25 == (5 if base == 47 else 19)
                choices.append(q)
        assert choices


def check_cubic_pair(primes):
    x, n = 141358604036, 247942992196
    assert x + x // 2 < n <= 2 * x and n % 30 == 16
    for q, expected in ((120720247847, [4909, 4951, 4967]), (117799954247, [117799954253])):
        p, m = n - q, q + 6
        assert 5 * x // 6 < q <= 7 * x // 8 - 8 and q % 1050 == 647
        forms = [factor(v, primes) for v in (p, p + 2, q, q + 2, m, q + 8)]
        assert forms[0] == [p] and forms[2] == [q] and forms[4] == expected
        assert all(len(forms[i]) <= 2 for i in (1, 3, 5))
        all_factors = [r for row in forms for r in row]
        assert len(all_factors) == len(set(all_factors))
        assert expected[0] ** 1000 > m ** 333
        print(f"n={n} q={q} q+6 factors={expected}")


def main():
    x = 2**18
    flags, primes = sieve(2 * x + 8)
    check_local_factors(primes)
    check_progression_classes(primes)
    bands = ((7, 11, 13), (17, 19), (23, 29))
    for k in (2, 3):
        count = check_marked(x, bands[:k], 31, flags, primes)
        print(f"x={x} q+6 exact rank={k + 1} marked prime rows={count}")
    check_cubic_pair(primes)


if __name__ == "__main__":
    main()
