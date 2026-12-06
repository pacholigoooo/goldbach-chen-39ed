"""Finite checks for the reflected A/B pairing and its root collisions."""

from argparse import ArgumentParser
from collections import Counter
from math import isqrt


def least_factors(limit):
    factors = list(range(limit + 1))
    for prime in range(2, isqrt(limit) + 1):
        if factors[prime] == prime:
            for value in range(prime * prime, limit + 1, prime):
                if factors[value] == value:
                    factors[value] = prime
    return factors


def check_targets(max_target):
    factors = least_factors(max_target + 8)

    def prime(value):
        return value >= 2 and factors[value] == value

    def chen(value):
        if not prime(value):
            return False
        companion = value + 2
        return prime(companion // factors[companion]) or prime(companion)

    def core(value):
        return prime(value) and prime(5 * value - 2)

    targets = overlaps = 0
    for n in range(46, max_target + 1, 30):
        direct_a = set()
        direct_b = set()
        for q in range(6, n - 5):
            p = n - q
            if chen(p) and chen(q) and chen(q + 6):
                assert q % 30 in (17, 23)
                (direct_a if q % 30 == 17 else direct_b).add((p, q))

        reflected_a = set()
        reflected_b = set()
        base = failed_base = union = intersection = 0
        s = (n + 4) // 5
        for u in range(5, s - 4, 6):
            v = s - u
            if not (core(u) and chen(5 * v + 4)):
                continue
            base += 1
            has_a = chen(5 * u - 8)
            has_b = core(v)
            if has_a:
                reflected_a.add((5 * v + 4, 5 * u - 8))
            if has_b:
                reflected_b.add((5 * u - 2, 5 * v - 2))
            if has_a and has_b:
                assert (5 * u - 2, 5 * v - 2) == ((5 * u - 8) + 6, (5 * v + 4) - 6)
                intersection += 1
            union += has_a or has_b
            failed_base += not (has_a or has_b)

        assert reflected_a == direct_a and reflected_b == direct_b, n
        assert union == len(direct_a) + len(direct_b) - intersection, n
        assert union == base - failed_base, n
        targets += 1
        overlaps += intersection
    return targets, overlaps


def check_roots(max_prime):
    factors = least_factors(max_prime)
    comparisons = 0
    for left, right, max_at_special, max_other in (
        ((0, 2, 8), (-2, 0, 4), 2, 2),
        ((0, 2, 6, 8), (-2, 0, 4, 6), 4, 2),
    ):
        cross_differences = Counter(a - b for a in left for b in right)
        for prime in range(17, max_prime + 1):
            if factors[prime] != prime:
                continue
            left_mod = {a % prime for a in left}
            for t in range(prime):
                right_mod = {(t + b) % prime for b in right}
                count = len(left_mod & right_mod)
                predicted = sum(k for d, k in cross_differences.items() if d % prime == t)
                assert count == predicted
                assert count <= (max_at_special if t == 2 else max_other)
                if len(left) == 4 and t == 2:
                    assert count == 4
                comparisons += 1
    return comparisons


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-target", default=12_016, type=int)
    parser.add_argument("--max-prime", default=503, type=int)
    args = parser.parse_args()
    targets, overlaps = check_targets(args.max_target)
    comparisons = check_roots(args.max_prime)
    print(f"targets={targets} crossed_overlaps={overlaps} root_checks={comparisons}")

