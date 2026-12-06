"""Minimum uniform endpoint gaps for the original five Chen rows at X = 1,000,000."""

from bisect import bisect_left
from math import gcd, isqrt

from CheckChen39FiniteCenteredCoverage import prime_and_p2_tables, trial_factors


def nearest_witnesses(n, right_pool, primes, p2):
    split = bisect_left(right_pool, (n + 1) // 2)
    left, right = split - 1, split
    first_raw = first_normalized = None
    while left >= 0 or right < len(right_pool):
        lower_gap = n - 2 * right_pool[left] if left >= 0 else float("inf")
        upper_gap = 2 * right_pool[right] - n if right < len(right_pool) else float("inf")
        if lower_gap <= upper_gap:
            q = right_pool[left]
            left -= 1
        else:
            q = right_pool[right]
            right += 1
        p = n - q
        if max(p, q) > 2 * min(p, q):
            break
        if not (primes[p] and p2[p + 2]):
            continue
        witness = (abs(p - q), p, q)
        if first_raw is None:
            first_raw = witness
        if p in (q, q + 6):
            if first_normalized is None:
                first_normalized = witness
            continue
        a, b, c = p + 2, q + 2, q + 8
        for m, other in ((a, b * c), (b, a), (c, a)):
            root = isqrt(m)
            if root * root == m and other % root:
                break
        else:
            if first_normalized is None:
                first_normalized = witness
            if gcd(a, b * c) == 1:
                return first_raw, first_normalized, witness
    raise AssertionError(f"No full-squarefree witness in the balanced window at {n}")


def check_nearest_gaps():
    scale = 1_000_000
    lo, hi = scale + scale // 2 + 1, 2 * scale
    primes, p2 = prime_and_p2_tables(hi + 8)
    pool = [q for q in range(5, 2 * hi // 3 + 1, 6)
            if primes[q] and primes[q + 6] and p2[q + 2] and p2[q + 8]]
    worst = [0, 0, 0]
    extremizers = [[], [], []]
    within_800 = [0, 0, 0]
    targets = range(lo + (4 - lo) % 6, hi + 1, 6)
    for n in targets:
        for i, (gap, p, q) in enumerate(nearest_witnesses(n, pool, primes, p2)):
            within_800[i] += gap <= 800
            if gap > worst[i]:
                worst[i] = gap
                extremizers[i].clear()
            if gap == worst[i]:
                extremizers[i].append((n, p, q))
    assert len(targets) == 83_333 and len(pool) == 2693
    assert within_800 == [12621, 12620, 11370]
    assert worst == [191712, 191712, 213642]
    assert extremizers == [[(1971706, 1081709, 889997)], [(1971706, 1081709, 889997)],
                           [(1843516, 1028579, 814937)]]
    for row in extremizers:
        for n, p, q in row:
            assert p + q == n and all(trial_factors(m) == [m] for m in (p, q, q + 6))
            assert all(len(trial_factors(m)) <= 2 for m in (p + 2, q + 2, q + 8))
    print("Targets:", len(targets), "least uniform gaps (original, normalized, full squarefree):", worst)
    print("Unique targets attaining the three radii:", [row[0][0] for row in extremizers])


if __name__ == "__main__":
    check_nearest_gaps()
