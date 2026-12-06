"""Independently check full-prefix coverage metadata and physical edge witnesses."""

import argparse
import csv
import json
from math import isqrt
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_chen_window import check_factor_table, chen_table


def prime_table(limit):
    flags = bytearray(b"\1") * (limit + 1)
    flags[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            start = p * p
            flags[start::p] = bytes((limit - start) // p + 1)
    return tuple(n for n in range(2, limit + 1) if flags[n])


def factors(n, primes):
    output = []
    for p in primes:
        if p * p > n:
            break
        while n % p == 0:
            output.append(p)
            n //= p
    if n > 1:
        output.append(n)
    return output


def trial_chen(n, primes):
    return n >= 2 and len(factors(n, primes)) == 1 and len(factors(n + 2, primes)) <= 2


def trial_record(n, q, primes):
    p = n - q
    assert 0 <= q <= n and all(trial_chen(x, primes) for x in (p, q, q + 6))
    return [p, q, q + 6]


def trial_all(n, primes):
    return [trial_record(n, q, primes) for q in range(n + 1)
            if trial_chen(q, primes) and trial_chen(q + 6, primes) and trial_chen(n - q, primes)]


def probable_prime(n):
    """Miller–Rabin prefilter. The accepted witnesses also pass full trial division."""
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 7, 61):
        if a % n == 0:
            continue
        residue = pow(a, d, n)
        if residue in (1, n - 1):
            continue
        for _ in range(s - 1):
            residue = residue * residue % n
            if residue == n - 1:
                break
        else:
            return False
    return True


def quick_chen(n, primes):
    if not probable_prime(n):
        return False
    m = n + 2
    if probable_prime(m):
        return True
    for p in primes:
        if p * p > m:
            break
        if m % p == 0:
            return probable_prime(m // p)
    return False


def check_partition(report, rows):
    top, last = report["top"], report["last_target"]
    assert last == top - (top - 4) % 6
    assert report["targets"] == (last - 4) // 6 + 1
    following = 4
    counts = [0, 0, 0, 0]
    seeds_total = 0
    for row in rows:
        low, high = row["first_n"], row["last_n"]
        assert low == following and high >= low and (high - low) % 6 == 0
        capped = [row[f"capped_{i}"] for i in range(4)]
        assert sum(capped) == (high - low) // 6 + 1
        assert 0 <= row["complete_from_seeds"] <= capped[3]
        seeds_total += row["complete_from_seeds"]
        counts = [a + b for a, b in zip(counts, capped)]
        following = high + 6
    assert following == last + 6 and counts == report["capped_counts"]
    assert seeds_total == report["at_least_three_from_seeds"]
    assert report["targets"] - seeds_total == report["fallback_targets"]
    assert max(row["last_seed_with_progress"] for row in rows) == report["largest_used_seed"]


def recheck_small_prefix(report, ceiling, primes):
    full_small = chen_table(ceiling + 6)
    check_factor_table(full_small)
    right = [q for q in range(2, ceiling + 1) if full_small[q] and full_small[q + 6]]
    deficiencies = []
    special = []
    for n in range(4, ceiling + 1, 6):
        hits = []
        for q in right:
            if q > n:
                break
            if full_small[n - q]:
                hits.append([n - q, q, q + 6])
                if len(hits) == 3:
                    break
        if len(hits) < 3:
            assert hits == trial_all(n, primes)
            deficiencies.append({"n": n, "p_q_t": hits})
        if any(p == 3 for p, _, _ in hits) and len(hits) <= 3:
            special.append({"n": n, "p_q_t": hits})
    assert deficiencies == [row for row in report["below_three"] if row["n"] <= ceiling]
    return special


def recheck_numpy_windows(report, rows, right):
    import numpy as np
    from check_segmented_39 import left_block, odd_primes

    top = report["top"]
    last = (report["last_target"] - 4) // 6
    threshold = (report["least_target_with_at_least_three_thereafter"] - 4) // 6
    max_shift = (max(right) + 1) // 6
    base = odd_primes(isqrt(top + 8))
    prime_list = [int(2 * j + 1) for j in np.flatnonzero(base) if j >= 2]
    quotient = odd_primes((top + 8) // 5)
    record = report["largest_used_seed_record"]["n"]
    centers = (rows[min(1, len(rows) - 1)]["first_n"], record, report["last_target"])
    total = 0
    for n in centers:
        k = (n - 4) // 6
        k0, k1 = max(threshold, k - 16_384), min(last, k + 16_383)
        j0 = max(0, k0 - max_shift)
        left = left_block(j0, k1 - 1, prime_list, quotient, audit=True)
        full = (1 << (k1 - k0 + 1)) - 1
        once = twice = thrice = 0
        for q in right:
            shift = j0 + (q + 1) // 6 - k0
            hits = (left << shift if shift >= 0 else left >> -shift) & full
            thrice |= twice & hits
            twice |= once & hits
            once |= hits
            if thrice == full:
                break
        assert thrice == full, (6 * k0 + 4, 6 * k1 + 4)
        total += k1 - k0 + 1
    return total


def verify(report_path, csv_path, small_top, numpy_windows):
    report = json.loads(report_path.read_text(encoding="utf-8-sig"))
    with csv_path.open(encoding="utf-8-sig", newline="") as file:
        rows = [{key: int(value) for key, value in row.items()} for row in csv.DictReader(file)]
    check_partition(report, rows)
    primes = prime_table(isqrt(report["top"] + 8))
    small_top = min(small_top, report["last_target"])
    specials = recheck_small_prefix(report, small_top, primes)

    deficient = {row["n"]: row["p_q_t"] for row in report["below_three"]}
    counts = [sum(len(xs) == i for xs in deficient.values()) for i in range(3)]
    assert counts == report["capped_counts"][:3]
    assert report["last_zero"] == max((n for n, xs in deficient.items() if not xs), default=None)
    assert report["last_below_three"] == max(deficient, default=None)
    for key, last_bad in (("least_target_with_at_least_one_thereafter", report["last_zero"]),
                          ("least_target_with_at_least_three_thereafter", report["last_below_three"])):
        threshold = 4 if last_bad is None else last_bad + 6
        assert report[key] == (threshold if threshold <= report["last_target"] else None)
    for n, witnesses in deficient.items():
        if n > small_top:
            assert witnesses == trial_all(n, primes)

    ceiling = min(report["seed_ceiling"], report["top"])
    seed_flags = chen_table(ceiling + 6)
    right = [q for q in range(5, ceiling + 1, 6) if seed_flags[q] and seed_flags[q + 6]]
    assert len(right) == report["seed_count"]
    recorded = report["edge_witnesses"] + report["fallback_samples"]
    if record := report["largest_used_seed_record"]:
        recorded += [record]
        assert record["p_q_t"][-1][1] == report["largest_used_seed"]
    for entry in recorded:
        assert len({q for _, q, _ in entry["p_q_t"]}) == len(entry["p_q_t"])
        for p, q, t in entry["p_q_t"]:
            assert [p, q, t] == trial_record(entry["n"], q, primes)
    small_fallbacks = []
    for entry in report["fallback_samples"]:
        n = entry["n"]
        if n <= small_top:
            assert trial_all(n, primes)[:3] == entry["p_q_t"]
            small_fallbacks.append(n)

    edges = {row[key] for row in rows for key in ("first_n", "last_n")}
    rng = Random(39_202_612_03)
    edges.update(6 * rng.randrange(report["targets"]) + 4 for _ in range(256))
    for n in sorted(edges - deficient.keys()):
        hits = []
        for q in right:
            if q + 5 > n:
                break
            if quick_chen(n - q, primes):
                hits.append(trial_record(n, q, primes))
                if len(hits) == 3:
                    break
        if len(hits) < 3 and all(trial_chen(t, primes) for t in (3, n - 3, n + 3)):
            hits.append(trial_record(n, n - 3, primes))
        assert len(hits) == 3, n

    sampled = 0
    if numpy_windows and report["largest_used_seed_record"] and report["least_target_with_at_least_three_thereafter"]:
        active_seed_ceiling = report["largest_used_seed"]
        sampled = recheck_numpy_windows(report, rows, [q for q in right if q <= active_seed_ceiling])
    print(json.dumps({"coverage_blocks": len(rows), "independent_small_prefix": small_top,
                      "trial_checked_boundary_and_random_targets": len(edges - deficient.keys()),
                      "full_trial_small_fallbacks": small_fallbacks,
                      "independent_numpy_target_count": sampled, "small_p_equals_three_records": specials,
                      "n226_companion": factors(47 + 2, primes) if report["top"] >= 226 else None},
                     ensure_ascii=False))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("coverage", type=Path)
    parser.add_argument("--small-top", type=int, default=100_000)
    parser.add_argument("--numpy-windows", action="store_true")
    args = parser.parse_args()
    verify(args.report, args.coverage, args.small_top, args.numpy_windows)
