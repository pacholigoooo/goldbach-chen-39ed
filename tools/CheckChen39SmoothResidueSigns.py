"""Verify the fixed-progression split of the original, signed smooth shell."""

from fractions import Fraction
from functools import cache
from itertools import combinations
from math import gcd, prod


@cache
def factors(n):
    found = []
    p = 2
    while p * p <= n:
        while n % p == 0:
            found.append(p)
            n //= p
        p += 1
    return tuple(found + ([n] if n > 1 else []))


@cache
def phi(n):
    return n // prod(set(factors(n))) * prod(p - 1 for p in set(factors(n)))


@cache
def mobius(n):
    primes = factors(n)
    return (-1) ** len(primes) if len(primes) == len(set(primes)) else 0


def check_progressions():
    wheel, base = 210, 11
    step, prime_base = 5 * wheel, 5 * base - 2
    checks = 0
    for modulus in (1, 11, 13, 17, 11 * 13):
        physical_modulus = step * modulus
        for a in range(modulus):
            prime_residue = prime_base + step * a
            if gcd(prime_residue, physical_modulus) != 1:
                continue
            w_residue = base + wheel * a
            compatible = gcd(w_residue, modulus)
            for low, high, y in ((7, 82, 11), (75, 304, 23), (315, 581, 29)):
                direct = Fraction(0)
                by_divisor = Fraction(0)
                for d in range(low + 1, high + 1):
                    if not mobius(d) or max(factors(d)) >= y or gcd(d, step) != 1:
                        continue
                    g = gcd(d, modulus)
                    if w_residue % g:
                        continue
                    e = d // g
                    # Construct the unique allowed physical class modulo step*modulus*e.
                    shift = (-(prime_residue + 2) * pow(physical_modulus, -1, e)) % e if e > 1 else 0
                    representative = prime_residue + physical_modulus * shift
                    assert (representative + 2) % d == 0
                    assert gcd(representative, physical_modulus * e) == 1
                    direct += Fraction(mobius(d) * phi(physical_modulus), phi(physical_modulus * e))
                for g in range(1, compatible + 1):
                    if compatible % g or not mobius(g) or any(p >= y for p in factors(g)):
                        continue
                    for e in range(low // g + 1, high // g + 1):
                        if gcd(e, physical_modulus) == 1 and all(p < y for p in factors(e)):
                            by_divisor += Fraction(mobius(g) * mobius(e), phi(e))
                assert direct == by_divisor, (modulus, a, low, direct, by_divisor)
                checks += 1
    return checks


def check_differences():
    cases = 0
    for m in range(8):
        weights = tuple(range(1, m + 1))
        for low in range(sum(weights) + 1, sum(weights) + 13):
            for high in range(low + 1, low + 10):
                difference = Fraction(0)
                for k in range(m + 1):
                    for subset in combinations(weights, k):
                        shift = sum(subset)
                        difference += (-1) ** k * (Fraction(1, high - shift) - Fraction(1, low - shift))
                assert (-1) ** (m + 1) * difference > 0
                gap = low - sum(weights)
                assert abs(difference) <= Fraction(1, gap)
                if weights:
                    assert abs(difference) <= Fraction(min(weights), gap**2)
                cases += 1
    low, high = Fraction(2, 5), Fraction(9, 20)
    assert 1 / high - 1 / low == Fraction(-5, 18)
    assert 1 / low**2 - 1 / high**2 == Fraction(425, 324)
    shift = Fraction(1, 1000)
    assert (1 / high - 1 / low) - (1 / (high - shift) - 1 / (low - shift)) == Fraction(1415, 1074906)
    return cases


def int_root(n, k):
    low, high = 0, 1 << ((n.bit_length() + k - 1) // k)
    while high - low > 1:
        middle = (low + high) // 2
        if middle**k <= n:
            low = middle
        else:
            high = middle
    return low


def check_prime_rows():
    matched = 0
    for scale in (10**6, 10**7):
        low, high = int_root(scale**2, 5), int_root(scale**9, 20)
        # Strict P < scale^(1/3) is equivalent to P^3 < scale.
        first = (scale // 2 - 53) // 1050 + 1
        last = (scale - 53) // 1050
        by_primes = {}
        for i in range(first, last + 1):
            if len(factors(53 + 1050 * i)) != 1:
                continue
            prime_factors = sorted(p for p in set(factors(11 + 210 * i)) if p**3 < scale)
            total = 0
            for k in range(1, len(prime_factors) + 1):
                total += (-1) ** k * sum(low < prod(s) <= high for s in combinations(prime_factors, k))
            by_primes[i] = total
        by_divisors = dict.fromkeys(by_primes, 0)
        for d in range(low + 1, high + 1):
            if not mobius(d) or gcd(d, 1050) != 1 or max(factors(d)) ** 3 >= scale:
                continue
            residue = -55 * pow(1050, -1, d) % d
            for i in range(first + (residue - first) % d, last + 1, d):
                if i in by_divisors:
                    by_divisors[i] += mobius(d)
        assert by_primes == by_divisors and any(by_primes.values())
        matched += len(by_primes)
    return matched


if __name__ == "__main__":
    print(f"{check_progressions()} exact progression sums; {check_differences()} signed finite differences")
    print(f"{check_prime_rows()} genuine prime rows matched after reversing the divisor sum")
