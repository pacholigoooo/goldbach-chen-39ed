"""Audit the two physical mod-5 branches of the original hard row and their square factors."""

from collections import Counter
from functools import lru_cache
from math import gcd, isqrt, prod

from CheckChen39FiniteCenteredCoverage import (
    FIRST_TARGET, LAST_TARGET, RIGHT_HIGH, RIGHT_LOW, prime_and_p2_tables, trial_factors,
)


def hard_row_census():
    first = FIRST_TARGET + (16 - FIRST_TARGET) % 30
    last = LAST_TARGET - (LAST_TARGET - 16) % 30
    size = (last - first) // 30 + 1
    limit = max(last - RIGHT_LOW + 2, RIGHT_HIGH + 8)
    primes, p2 = prime_and_p2_tables(limit)
    seen = bytearray(size)
    totals = [0, 0, 0]
    stock_b = []
    for q in range(RIGHT_LOW + (5 - RIGHT_LOW) % 6, RIGHT_HIGH + 1, 6):
        if not (primes[q] and primes[q + 6] and p2[q + 2] and p2[q + 8]):
            continue
        if q % 5 not in (2, 3):
            # q=1 mod 5 forces the large left p divisible by 5.
            assert q % 5 == 1
            continue
        branch_b = q % 5 == 3
        flags = 2 if branch_b else 1
        right_factors = [q, q + 6] + trial_factors(q + 2) + trial_factors(q + 8)
        whole_right = prod(right_factors)
        right_sf = len(set(right_factors)) == len(right_factors)
        if branch_b:
            stock_b.append(q)
            assert isqrt(q + 8) ** 2 != q + 8
        for j, p in enumerate(range(first - q, last - q + 1, 30)):
            if not (primes[p] and p2[p + 2]):
                continue
            n = p + q
            seen[j] |= flags
            totals[int(branch_b)] += 1
            left_companion, free_right = p + 2, q + 2
            actual_sf = (right_sf and isqrt(left_companion) ** 2 != left_companion
                         and gcd(p * left_companion, whole_right) == 1)
            if branch_b:
                u, v = (q + 2) // 5, (p + 2) // 5
                core = (p, v, q, u, q + 6)
                assert primes[u] and primes[v] and gcd(prod(core), q + 8) == 1
                assert (len(set(core)) == 5) == (p != q)
                assert not actual_sf
            else:
                u = (q + 8) // 5
                core = (5, p, q, q + 6, u)
                assert len(set(core)) == 5 and primes[u]
                assert gcd(prod(core), left_companion * free_right) == 1
                shared = gcd(left_companion, free_right)
                assert shared == 1 or (primes[shared] and (n + 4) % shared == 0)
                expected = (isqrt(left_companion) ** 2 != left_companion
                            and isqrt(free_right) ** 2 != free_right and shared == 1)
                assert actual_sf == expected
            if actual_sf:
                seen[j] |= 4
                totals[2] += 1

    counts = {
        "A only": sum(x & 3 == 1 for x in seen),
        "B only": sum(x & 3 == 2 for x in seen),
        "both": sum(x & 3 == 3 for x in seen),
        "neither": sum(x == 0 for x in seen),
        "strict missing": sum(not x & 4 for x in seen),
        "B adds to strict": sum(bool(x & 2) and not x & 4 for x in seen),
        "still missing after B": sum(not x & 6 for x in seen),
    }
    assert tuple(counts.values()) == (13_518, 169, 54_227, 86, 335, 237, 98)
    assert totals == [392_874, 120_668, 386_286] and len(stock_b) == 34
    assert len({p + q for i, p in enumerate(stock_b) for q in stock_b[i + 1:]}) == 543
    print("Hard targets:", size, "actual A/B and whole-product squarefree rows:", totals)
    print(counts)
    index = next(j for j, bits in enumerate(seen) if bits & 3 == 2)
    assert first + 30 * index == 6_013_516


def verify_two_square_example():
    scale, n = 520_000_000, 889_662_346
    p, q = 443_565_713, 446_096_633
    assert p + q == n and n % 30 == 16 and n % 24 == 10 and n % 7 == 6
    assert scale + scale // 2 < n <= 2 * scale
    for m, root in [(p, 21_061), (q, 21_121)]:
        assert 5 * scale // 6 < m and m + 8 <= 7 * scale // 8
        assert m % 30 == 23 and m + 8 == root * root
        assert trial_factors(m + 2) == [5, (m + 2) // 5]
        assert all(trial_factors(x) == [x] for x in (m, m + 6, root))
    N = n + 16
    primitive = []
    for a in range(1, isqrt(N) + 1):
        b = isqrt(N - a * a)
        if a * a + b * b == N and b and gcd(a, b) == 1:
            primitive.append((a, b))
    assert primitive == [(15_911, 25_229), (21_061, 21_121),
                         (21_121, 21_061), (25_229, 15_911)]
    slopes = {a * pow(b, -1, N) % N for a, b in primitive}
    assert len(slopes) == 4 and all((k * k + 1) % N == 0 for k in slopes)
    assert trial_factors(N // 2) == [41, 10_849_541]
    print("Both orientations genuinely have prime-square companions:", p, q, "target", n)


def check_local_square_classes():
    # Each entry lists the impossible target classes n, after merging both orientations.
    expected = {7: {0, 1, 2, 3, 4, 5}, 11: {6}, 13: set(), 17: {5, 7},
                19: {3}, 23: {7}, 29: set()}
    for prime, missing in expected.items():
        allowed = {s * s % prime for s in range(1, prime)} - {v % prime for v in (2, 6, 8)}
        achievable = {(a + b - 16) % prime for a in allowed for b in allowed}
        assert set(range(prime)) - achievable == missing
    roots = {s for s in range(70) if s % 2 and s * s % 5 == 1 and s * s % 7 == 4}
    positive_gaps = {(b - a) % 70 for a in roots for b in roots if a != b}
    assert min(positive_gaps) == 10
    assert [n for n in range(840) if n % 30 == 16 and n % 24 == 10 and n % 7 == 6] == [706]


def check_single_direction_normalization():
    X, H = 1_000_000, 800
    lower, upper = X + X // 2 + 1, 2 * X
    prime, p2 = prime_and_p2_tables(upper + 8)

    @lru_cache(maxsize=None)
    def factors(m):
        return tuple(trial_factors(m))

    stats = Counter()
    raw, strict, corrected = set(), set(), set()
    square_witnesses = Counter()
    by_row = Counter()
    for q in range((lower - H) // 2, (upper + H) // 2 + 1):
        if q % 6 != 5 or not (prime[q] and prime[q + 6] and p2[q + 2] and p2[q + 8]):
            continue
        left_lo, left_hi = max(lower - q, q - H), min(upper - q, q + H)
        for p in range(left_lo + (5 - left_lo) % 6, left_hi + 1, 6):
            if not (prime[p] and p2[p + 2]):
                continue
            n = p + q
            assert 40 <= min(p, q) and max(p, q) <= 2 * min(p, q)
            assert n % 6 == 4 and lower <= n <= upper and abs(p - q) <= H
            raw.add(n)
            stats["pairs"] += 1
            by_row[n % 30] += 1
            if p in (q, q + 6):
                stats["center equal"] += 1
                corrected.add(n)
                continue
            a, b, c = p + 2, q + 2, q + 8
            d, e = gcd(a, b), gcd(a, c)
            assert gcd(b, c) == gcd(d, e) == 1
            assert (n + 4) % d == (n + 10) % e == 0
            assert (p - q) % (6 * d) == (p - q - 6) % (6 * e) == 0
            assert d == 1 or e == 1
            facs = [factors(m) for m in (a, b, c)]
            all_factors = (p, q, q + 6, *facs[0], *facs[1], *facs[2])
            if len(set(all_factors)) == len(all_factors):
                strict.add(n)
            g = gcd(a, b * c)
            assert g == d * e
            adjusted = (p, q, q + 6, *factors(a // g),
                        *factors(b // d), *factors(c // e))
            squarefree = len(set(adjusted)) == len(adjusted)
            if g > 1:
                stats["shared tag"] += 1
            if squarefree:
                corrected.add(n)
                stats["accepted noncoincident"] += 1
            else:
                bad_roots = [isqrt(m) for m in (a, b, c) if isqrt(m) ** 2 == m]
                assert bad_roots and all(prime[s] and 2*s*s-H-16 <= n <= 2*s*s+H-4
                                         for s in bad_roots)
                square_witnesses[n] += 1
            # Under this gap cap none of the prime squares can share with a different companion.
            assert squarefree == all(len(set(f)) == len(f) for f in facs)
    assert sorted(by_row.items()) == [(4, 2504), (10, 3764), (16, 1161), (22, 3598), (28, 3484)]
    assert stats == {"pairs": 14511, "accepted noncoincident": 13670, "center equal": 840, "shared tag": 756}
    assert (len(raw), len(strict), len(corrected)) == (12621, 11370, 12620)
    assert square_witnesses == {1552666: 1} and raw - corrected == {1552666}

    n = 1552666
    nearest = []
    for q in range((n - 4800) // 2, (n + 4800) // 2 + 1):
        p = n - q
        if not (prime[p] and prime[q] and prime[q + 6] and p2[p + 2] and p2[q + 2] and p2[q + 8]):
            continue
        a, b, c = p + 2, q + 2, q + 8
        d, e = gcd(a, b), gcd(a, c)
        adjusted = (p, q, q + 6, *factors(a // (d * e)), *factors(b // d), *factors(c // e))
        if p in (q, q + 6) or len(set(adjusted)) == len(adjusted):
            nearest.append((abs(p - q), p, q))
    assert min(nearest) == (4800, 778733, 773933)
    print("All five rows, gap <= 800:", stats["pairs"], "true pairs;",
          len(raw), "raw targets;", len(corrected), "after normalization")


if __name__ == "__main__":
    hard_row_census()
    verify_two_square_example()
    check_local_square_classes()
    check_single_direction_normalization()
