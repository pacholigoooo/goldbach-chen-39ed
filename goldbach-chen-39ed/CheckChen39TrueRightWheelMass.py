"""Count exact low-wheel masses for the four genuine 39ed right progressions."""

import argparse
import csv
from fractions import Fraction
from math import gcd, isqrt, prod
from pathlib import Path

import numpy as np
from sympy import isprime, primerange


WHEEL = 1050
ROWS = (347, 353, 647, 653)
FIELDS = ("X", "row", "y", "classes", "true_rights", "minimum", "maximum",
          "min_over_G_numerator", "min_over_G_denominator", "normalized_worst_row")


def true_rights(scale, row, primes):
    lo, hi = 5 * scale // 6, 7 * scale // 8
    first = lo + 1 + (row - lo - 1) % WHEEL
    size = (hi - first) // WHEEL + 1
    forced = 8 if row % 5 == 2 else 2
    free = 10 - forced
    quotient = (first + forced) // 5
    assert (first + forced) % 5 == 0 and gcd(quotient, WHEEL) == 1
    assert quotient > primes[-1] and gcd((first + free) * first * (first + 6), WHEEL) == 1
    roots, factor_roots = [], []
    for p in primes:
        if WHEEL % p == 0:
            continue
        inverse = pow(WHEEL, -1, p)
        indices = tuple((-(first + shift) * inverse) % p for shift in (0, 6, forced))
        roots.append((p, indices))
        if p**3 <= hi + free:
            factor_roots.append((p, (-(first + free) * inverse) % p))
    result = []
    for start in range(0, size, 12_000_000):
        count = min(size - start, 12_000_000)
        flags = np.ones(count, dtype=np.bool_)
        any_factor = np.zeros(count, dtype=np.uint32)
        for p, indices in roots:
            for i in indices:
                flags[(i - start) % p :: p] = False
        for p, i in factor_roots:
            any_factor[(i - start) % p :: p] = p
        indices = np.flatnonzero(flags)
        for idx, s in zip(indices.tolist(), any_factor[indices].tolist()):
            q = first + (start + idx) * WHEEL
            if not s or isprime((q + free) // s):
                result.append(q)
    return np.array(result, dtype=np.int64)


def local_numerators(local):
    numbers = np.array([1], dtype=np.int32)
    for p in local:
        row = [p - len({0, (-2) % p, (-6) % p, (-8) % p, r, (r + 2) % p})
               for r in range(p)]
        numbers = (numbers[:, None] * np.array(row, dtype=np.int32)).reshape(-1)
    return numbers


def project(rights, local):
    period = prod(local)
    indices = np.zeros(len(rights), dtype=np.int64)
    for p in local:
        indices = indices * p + rights % p
    counts = np.zeros(period, dtype=np.int32)
    np.add.at(counts, indices, 1)
    counts = counts.reshape(local)
    for axis in range(len(local)):
        total = counts.sum(axis=axis, keepdims=True, dtype=np.int32)
        counts = (total - counts) - np.roll(counts, -2, axis=axis)
    counts = counts.reshape(-1)
    assert counts.sum(dtype=np.int64) == int(len(rights)) * prod(p - 2 for p in local)
    return counts


def find_min_ratio(counts, numbers):
    best = 0
    for start in range(0, len(counts), 1_000_000):
        stop = min(len(counts), start + 1_000_000)
        candidate = start + int(np.argmin(counts[start:stop] / numbers[start:stop]))
        if int(counts[candidate]) * int(numbers[best]) < int(counts[best]) * int(numbers[candidate]):
            best = candidate
    # Certify the proposed minimum in integer arithmetic over every target residue.
    for start in range(0, len(counts), 1_000_000):
        stop = min(len(counts), start + 1_000_000)
        differences = (counts[start:stop].astype(np.int64) * int(numbers[best])
                       - numbers[start:stop].astype(np.int64) * int(counts[best]))
        assert differences.min() >= 0
    return best


def direct_count(rights, local, index):
    residues = np.unravel_index(index, local)
    period = prod(local)
    allowed = np.ones(len(rights), dtype=np.bool_)
    lift = 0
    for p, residue in zip(local, residues):
        r = int(residue)
        digits = rights % p
        allowed &= (digits != r) & (digits != (r + 2) % p)
        q = period // p
        lift += r * q * pow(q, -1, p)
    return int(allowed.sum()), lift % period


def check(scale, row, rights, local, numbers):
    counts = project(rights, local)
    low_index, high_index = int(counts.argmin()), int(counts.argmax())
    worst = find_min_ratio(counts, numbers)
    direct, lift = direct_count(rights, local, worst)
    assert direct == counts[worst]
    assert direct_count(rights, local, low_index)[0] == counts[low_index]
    assert direct_count(rights, local, high_index)[0] == counts[high_index]
    ratio = Fraction(int(counts[worst]) * prod(p - 4 for p in local), int(numbers[worst]))
    return (scale, row, max(local), len(counts), len(rights), int(counts[low_index]),
            int(counts[high_index]), ratio.numerator, ratio.denominator, lift)


if __name__ == "__main__":
    args = argparse.ArgumentParser()
    args.add_argument("scales", nargs="+", type=int)
    args.add_argument("--output", type=Path)
    args.add_argument("--y", type=int, choices=[19, 23, 29], default=29)
    args.add_argument("--rows", nargs="+", type=int, choices=ROWS, default=ROWS)
    options = args.parse_args()
    local = tuple(map(int, primerange(11, options.y + 1)))
    nums = local_numerators(local)
    results = []
    print(*FIELDS, sep="\t", flush=True)
    for x in options.scales:
        primes = tuple(map(int, primerange(2, isqrt(7 * x // 8 + 8) + 2)))
        for r in options.rows:
            stock = true_rights(x, r, primes)
            record = check(x, r, stock, local, nums)
            results.append(record)
            print(*record, sep="\t", flush=True)
    if options.output:
        with options.output.open("w", encoding="utf-8", newline="") as out:
            writer = csv.writer(out, delimiter="\t", lineterminator="\n")
            writer.writerow(FIELDS)
            writer.writerows(results)
