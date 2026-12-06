"""Exact moment certificates for three or four sites spaced six apart."""

from itertools import combinations_with_replacement
from math import isqrt


def columns(k):
    tests = [0] + [1 << i for i in range(k)]
    tests += [(1 << i) | (1 << j) for i in range(k) for j in range(i + 2, k)]
    return [[int(mask & test == test) for test in tests] for mask in range(1 << k)]


def minimum(data):
    if len(data) == 5:
        size, a, b, c, ac = data
        return max(0, a + b + c - size - ac)
    size, a, b, c, d, ac, ad, bd = data
    free_middle = max(0, a + b + c + d - size - ac - ad - bd)
    forced_ends = max(0, ac + ad - a, ad + bd - d)
    return free_middle + forced_ends


def check_all_small_tables(k):
    cols = columns(k)
    extrema = {}
    for size in range(6):
        for sample in combinations_with_replacement(range(1 << k), size):
            data = tuple(sum(cols[m][j] for m in sample) for j in range(len(cols[0])))
            hits = sum(bool(m & (m >> 1)) for m in sample)
            extrema[data] = min(extrema.get(data, hits), hits)
    assert all(minimum(data) == hits for data, hits in extrema.items())
    print(f"{k} sites, {len(extrema)} distinct feasible moment vectors, sizes 0 through 5")


def small_factor_filter(value, cutoff):
    """Only divisibility by primes <= cutoff is used when forming the bank."""
    companion = value + 2
    known = 0
    for p in range(2, cutoff + 1):
        if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        if value % p == 0:
            return False
        while companion % p == 0:
            companion //= p
            known += 1
    return known + int(companion > 1) <= 2


def prime_factors(n):
    result = []
    divisor = 2
    while divisor * divisor <= n:
        while n % divisor == 0:
            result.append(divisor)
            n //= divisor
        divisor += 1
    if n > 1:
        result.append(n)
    return result


def chen(n):
    return n >= 2 and prime_factors(n) == [n] and len(prime_factors(n + 2)) <= 2


def sample(n, k, cutoff, residue):
    scale = 500_000
    lo, hi = 5 * scale // 6 + 1, 7 * scale // 8
    cols = columns(k)
    data = [0] * len(cols[0])
    actual = 0
    for x in range(lo + (residue - lo) % 30, hi - 6 * (k - 1) + 1, 30):
        right = [x + 6 * i for i in range(k)]
        left = [n - q for q in right[:-1]]
        if not all(small_factor_filter(t, cutoff) for t in right + left):
            continue
        mask = sum(1 << i for i, q in enumerate(right)
                   if chen(q) and (i == k - 1 or chen(n - q)))
        for j, value in enumerate(cols[mask]):
            data[j] += value
        actual += bool(mask & (mask >> 1))
    lb = minimum(data)
    assert 0 < lb <= actual <= data[0]
    print(f"n={n}, k={k}, cutoff={cutoff}, moments={data}, minimum={lb}, observed={actual}")


if __name__ == "__main__":
    for k in (3, 4):
        check_all_small_tables(k)
    sample(959_716, 3, 19, 17)
    sample(754_390, 4, 17, 11)
    sample(849_100, 4, 31, 11)
