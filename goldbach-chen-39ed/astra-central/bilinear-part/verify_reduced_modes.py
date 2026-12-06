"""Exact finite check of the folded frequencies on a true right inventory."""

from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, prod


def primes_upto(limit):
    marked = bytearray([1]) * (limit + 1)
    marked[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if marked[p]:
            start = p * p
            marked[start::p] = bytes((limit - start) // p + 1)
    return [p for p in range(limit + 1) if marked[p]]


def factor_list(n, primes):
    factors = []
    for p in primes:
        if p * p > n:
            break
        while n % p == 0:
            factors.append(p)
            n //= p
    if n > 1:
        factors.append(n)
    return factors


def run():
    x = 30_000_000
    primes = primes_upto(isqrt(2 * x) + 1)
    small = (11, 13, 17)
    all_subsets = [part for size in range(4) for part in combinations(small, size)]
    modulus = prod(small)
    assert modulus <= isqrt(x)

    left, right = 5 * x // 6, 7 * x // 8
    first = left + 1 + (347 - (left + 1)) % 1050
    inventory = []
    for q in range(first, right + 1, 1050):
        forms = [q, q + 6, (q + 8) // 5, q + 2]
        factors = [factor_list(value, primes) for value in forms]
        if all(len(row) == 1 for row in factors[:3]) and len(factors[3]) <= 2:
            if len(set(sum(factors, []))) == len(sum(factors, [])):
                if all(gcd(value, modulus) == 1 for value in forms):
                    inventory.append(q)
    assert inventory, 'The chosen finite window must have actual right witnesses'

    n_min = x + x // 2 + 1
    n_start = n_min + (64 - n_min) % 1050
    for n in range(n_start, n_start + 12 * 1050, 1050):
        raw_count = sum(gcd((n - q) * (n - q + 2), modulus) == 1 for q in inventory)
        model = Fraction(1)
        expected_mode = {}
        for p in small:
            collisions = len({0, (-2) % p, (-6) % p, (-8) % p} & {n % p, (n + 2) % p})
            model *= 1 - Fraction(2 - collisions, p - 4)
            expected_mode[p] = Fraction(8 - p * collisions, p - 4)

        actual_folded = Fraction(0)
        model_folded = Fraction(0)
        for part in all_subsets:
            k = prod(part)
            complement = [p for p in small if p not in part]
            weight = Fraction((-1) ** len(part), k)
            weight *= prod(1 - Fraction(2, p) for p in complement)
            actual_folded += weight * sum(
                prod(p * int((n - q) % p in (0, p - 2)) - 2 for p in part)
                for q in inventory
            )
            model_folded += weight * prod(expected_mode[p] for p in part)
        assert actual_folded == raw_count
        assert model_folded == model

    print(f'X={x}, wheel=1050, target row=64, right row=347')
    print(f'{len(inventory)} actual right witnesses, D={modulus}, 12 targets')
    print('actual and model reduced-denominator identities agree in exact rational arithmetic')


if __name__ == '__main__':
    run()
