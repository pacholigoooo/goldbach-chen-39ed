"""Certify sharp common right windows for 340000 original 39ed targets."""

from bisect import bisect_right
from itertools import groupby
from math import isqrt, prod


FIRST_SCALE = 4_000_000
LAST_SCALE = 4_020_000
RIGHT_LOW = 5 * LAST_SCALE // 6 + 1
RIGHT_HIGH = 7 * FIRST_SCALE // 8 - 8
EXPECTED_RADII = (138_515, 184_685, 209_165)
FIRST_TARGET = 4 + 6 * ((FIRST_SCALE + FIRST_SCALE // 2 - 4) // 6 + 1)
LAST_TARGET = 4 + 6 * ((2 * LAST_SCALE - 4) // 6)
TARGET_COUNT = (LAST_TARGET - FIRST_TARGET) // 6 + 1


def prime_and_p2_tables(limit):
    primes = bytearray(b"\x01") * (limit + 1)
    primes[:2] = bytes(2)
    for factor in range(2, isqrt(limit) + 1):
        if primes[factor]:
            primes[factor * factor::factor] = bytes((limit - factor * factor) // factor + 1)
    ordered = [i for i in range(2, limit + 1) if primes[i]]
    p2 = primes.copy()
    for i, r in enumerate(ordered):
        if r * r > limit:
            break
        for s in ordered[i:bisect_right(ordered, limit // r)]:
            p2[r * s] = 1
    return primes, p2


def trial_factors(n):
    factors = []
    factor = 2
    while factor * factor <= n:
        while n % factor == 0:
            n //= factor
            factors.append(factor)
        factor = 3 if factor == 2 else factor + 2
    return factors + ([n] if n > 1 else [])


def factor_row(n, q):
    p = n - q
    inputs = [p, p + 2, q, q + 2, q + 6, q + 8]
    factors = [trial_factors(x) for x in inputs]
    assert list(map(prod, factors)) == inputs
    if any(len(factors[i]) != 1 for i in (0, 2, 4)):
        return None
    if any(len(factors[i]) > 2 for i in (1, 3, 5)):
        return None
    flat = [r for group in factors for r in group]
    return factors if len(flat) == len(set(flat)) else None


def eligible_rights(lo, hi, primes, p2):
    # Prime left and right summands above 3 on n=4 mod 6 must both be 5 mod 6.
    start = lo + (5 - lo) % 6
    rights = []
    for q in range(start, hi + 1, 6):
        if not (primes[q] and primes[q + 6] and p2[q + 2] and p2[q + 8]):
            continue
        factors = [q, q + 6] + trial_factors(q + 2) + trial_factors(q + 8)
        if len(set(factors)) == len(factors):
            radius = max(RIGHT_LOW - q, 0, q - RIGHT_HIGH)
            rights.append((radius, q, factors))
    return sorted(rights)


def valid_left_lanes(q, right_factors, left_flags):
    p0 = FIRST_TARGET - q
    start = p0 // 6
    flags = left_flags[start:start + TARGET_COUNT]
    assert len(flags) == TARGET_COUNT
    for r in right_factors:
        inverse = pow(6, -1, r)
        for shift in (0, 2):
            offset = (-(p0 + shift) * inverse) % r
            if offset < TARGET_COUNT:
                flags[offset::r] = bytes((TARGET_COUNT - 1 - offset) // r + 1)
    # Each target occupies the low bit of one byte, with no overlaps or carries.
    return int.from_bytes(flags, "little")


def check():
    assert (FIRST_TARGET, LAST_TARGET, TARGET_COUNT) == (6_000_004, 8_039_998, 340_000)
    max_radius = EXPECTED_RADII[-1]
    lo, hi = RIGHT_LOW - max_radius, RIGHT_HIGH + max_radius
    limit = max(LAST_TARGET - lo + 2, hi + 8)
    primes, p2 = prime_and_p2_tables(limit)
    left_flags = bytearray(primes[p] and p2[p + 2] for p in range(5, limit - 1, 6))
    for s in range(3, isqrt(limit) + 1):
        p = s * s - 2
        if p % 6 == 5 and p <= limit - 2:
            left_flags[p // 6] = 0

    rights = eligible_rights(lo, hi, primes, p2)
    full = int.from_bytes(b"\x01" * TARGET_COUNT, "little")
    levels = [full, 0, 0, 0]
    radii = []
    for radius, group in groupby(rights, key=lambda row: row[0]):
        before = levels.copy()
        for _, q, right_factors in group:
            added = valid_left_lanes(q, right_factors, left_flags)
            for k in (3, 2, 1):
                levels[k] |= levels[k - 1] & added
        if radius == 0:
            missed = [TARGET_COUNT - row.bit_count() for row in levels[1:]]
            assert missed == [335, 2028, 6459]
            print("Common window, targets with fewer than 1/2/3 squarefree rows:", missed)
        for k in (1, 2, 3):
            if levels[k] == full and before[k] != full:
                missing = full ^ before[k]
                bit = (missing & -missing).bit_length() - 1
                assert bit % 8 == 0
                n = FIRST_TARGET + 6 * (bit // 8)
                # At the sharp endpoint, refactor both sides of every eligible row by trial.
                winners = [(d, q) for d, q, _ in rights if d <= radius and factor_row(n, q)]
                assert len(winners) >= k and sum(d < radius for d, _ in winners) < k
                boundary = [(q, factor_row(n, q)) for d, q in winners if d == radius]
                radii.append(radius)
                print(f"k={k}, sharp radius={radius}, boundary target={n}, rows={boundary}")
    assert tuple(radii) == EXPECTED_RADII and all(row == full for row in levels)
    print(f"All {TARGET_COUNT} targets have three distinct squarefree representations "
          f"with {lo} <= q <= {hi}.")


if __name__ == "__main__":
    check()
