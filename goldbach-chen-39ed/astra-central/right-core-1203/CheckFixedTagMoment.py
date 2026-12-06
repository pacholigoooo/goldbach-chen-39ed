"""Exact arithmetic checks for the fixed-first-tag moment argument."""

from fractions import Fraction
from itertools import product
from math import comb, isqrt, prod

from CheckInteriorBase import PREFIX_LOWER, TAIL_UPPER, score


def check_local_overlap():
    primes = [p for p in range(11, 100)
              if all(p % d for d in range(2, isqrt(p) + 1))]
    pairs_checked = 0
    for prime in primes:
        right = {h % prime for h in (0, -2, -6, -8)}
        assert len(right) == 4
        left = [{n, (n + 2) % prime} - right for n in range(prime)]
        free = prime - len(right)
        for n, m in product(range(prime), repeat=2):
            a, b = len(left[n]), len(left[m])
            common = len(left[n] & left[m])
            joint_free = free - len(left[n] | left[m])
            assert free * joint_free - (free - a) * (free - b) == free * common - a * b
            difference = (n - m) % prime
            upper = 2 if difference == 0 else int(difference in (2, prime - 2))
            assert common <= upper
            assert joint_free > 0
            pairs_checked += 1
    return pairs_checked


def check_crt():
    primes = (11, 13, 17)
    modulus = prod(primes)
    targets = (0, 1, 2, 4, 10, 23, 31, 46, 93, 210, 226, 431)
    for target in targets:
        forbidden = {0, -2, -6, -8, target, target + 2}
        local = [{a % p for a in forbidden} for p in primes]
        count = sum(all(b % p not in roots for p, roots in zip(primes, local))
                    for b in range(modulus))
        assert count == prod(p - len(roots) for p, roots in zip(primes, local))
    shifts = [47 + h * modulus for h in (0, 3, 19, 48, 71)]
    for prime in primes:
        assert len({(q + j) % prime for q in shifts for j in (0, -2)}) == 2
    return len(targets)


def check_weighted_incidence():
    """Check the two summation orders, Jensen, and the pair-deletion bound."""
    cells = ((0, 4, 8, 12), (1, 5, 9), (2, 6, 10, 14, 18))
    points = set().union(*cells)
    neighborhoods = [{q for q in points if (q + 2 * n) % 7 not in (0, 2)}
                     for n in range(13)]
    tuple_checks = 0
    for k in (2, 3, 4):
        by_target = by_tuple = total_weight = Fraction()
        for cell in cells:
            weight = Fraction(1, len(cell) ** (k - 1))
            for items in product(cell, repeat=k):
                by_tuple += weight * sum(all(q in row for q in items)
                                         for row in neighborhoods)
                total_weight += weight
                tuple_checks += 1
        assert total_weight == len(points)
        for row in neighborhoods:
            subtotal = Fraction()
            for cell in cells:
                actual = tuple(q for q in cell if q in row)
                subtotal += Fraction(len(actual) ** k, len(cell) ** (k - 1))
                close_pairs = sum(abs(q - qq) <= 4 for q, qq in product(actual, repeat=2))
                bad = sum(any(abs(items[i] - items[j]) <= 4
                              for i in range(k) for j in range(i))
                          for items in product(actual, repeat=k))
                assert bad <= comb(k, 2) * close_pairs * len(actual) ** (k - 2)
            assert subtotal >= Fraction(len(row) ** k, len(points) ** (k - 1))
            by_target += subtotal
        assert by_target == by_tuple
    return tuple_checks


def check_budget_and_exponents():
    raw = score(100000, True) + TAIL_UPPER - PREFIX_LOWER
    assert raw == 998955167000 - 705092585055 - 275201790948 + 4398674542 - 54395175 + 1439253
    assert raw == 23006509617
    upper_cost = 24330049607 - 241145424
    assert upper_cost == 24088904183
    assert upper_cost - raw == 1082394566
    powers = [Fraction(x) for x in (".0045", ".0065", ".020", ".0245", ".2", ".002")]
    first_min, second_min, first_max, second_max, wheel_max, near = powers
    assert 1 - first_max - wheel_max - second_max > near
    assert second_min > near
    assert 1 - 2 * first_min == Fraction(".991")
    assert 1 - second_min == Fraction(".9935")
    return raw, upper_cost, upper_cost - raw


if __name__ == "__main__":
    print("Local overlap residue pairs:", check_local_overlap())
    print("CRT target residue sets:", check_crt())
    print("Explicit weighted tuples:", check_weighted_incidence())
    print("Raw lower, (10,10) upper, budget difference (1e-12):",
          *check_budget_and_exponents())
