"""Finite test of same-weight score and both norm equations on the hard branches."""

from array import array
from itertools import combinations
from math import isqrt


def least_factors(limit):
    least = array("I", [0]) * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if least[p] == 0:
            for m in range(p * p, limit + 1, p):
                if least[m] == 0:
                    least[m] = p
    return least


def check(limit, least, length):
    cases = [0, 0, 0, 0]
    overlaps = [0, 0, 0]
    zero_norm = [0, 0, 0]
    true_count = signed = 0
    for branch, shift in [(17, 8), (23, 2)]:
        for q in range(branch, limit, 30):
            values = [q, q + 6, (q + shift) // 5]
            if values[2] < 65536:
                continue
            flags = [not least[m] for m in values]
            passes = [prime or least[m] > isqrt(m) - isqrt(isqrt(m * length * length))
                      for m, prime in zip(values, flags)]
            score = sum(flags[i] and all(passes[j] for j in range(3) if i != j)
                        for i in range(3)) - 2 * all(passes)
            genuine = int(all(flags))
            pairs = 0
            if all(passes):
                cases[3 - sum(flags)] += 1
            for pair, (i, j) in enumerate(combinations(range(3), 2)):
                if not (passes[i] and passes[j] and not flags[i] and not flags[j]):
                    continue
                r, s = least[values[i]], values[i] // least[values[i]]
                a, b = (r + s) // 2, (s - r) // 2
                r, s = least[values[j]], values[j] // least[values[j]]
                c, d = (r + s) // 2, (s - r) // 2
                mul = 5 if j == 2 else 1
                shift_pair = values[i] - mul * values[j]
                norm = a * a - mul * c * c - shift_pair
                assert norm == b * b - mul * d * d
                assert norm != 0 or (mul == 5 and b == d == 0)
                assert isqrt(values[i] - 1) + 1 <= a <= isqrt(values[i] - 1) + 1 + length
                assert isqrt(values[j] - 1) + 1 <= c <= isqrt(values[j] - 1) + 1 + length
                overlaps[pair] += 1
                zero_norm[pair] += norm == 0
                pairs += 1
            assert 0 <= genuine - score <= pairs
            true_count += genuine
            signed += score
    return dict(J=length, all_pass_by_false_count=cases, overlap_by_pair=overlaps,
                zero_norm_by_pair=zero_norm, genuine=true_count, directed=signed)


if __name__ == "__main__":
    N = 2_000_000
    sieve = least_factors(N + 6)
    for J in [1, 4, 8, 16]:
        print(check(N, sieve, J))
