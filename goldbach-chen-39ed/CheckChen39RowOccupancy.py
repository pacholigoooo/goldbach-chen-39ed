"""Certify the mean number of target residue classes without a usable true Chen pair.

Run with --rows to print the fixed candidate sets for an independent checker.
All probability bounds use integer upper rounding.
"""

import json
import sys
from collections import Counter
from functools import lru_cache
from math import gcd

from CheckChen39FiniteCenteredCoverage import prime_and_p2_tables, trial_factors


BASE = 2310
COUNT = 32
T = 3
UNIT = 1 << 200
SEARCH_LIMIT = 500_000
TAIL = 10_000


def ceil_ratio(num, den):
    return (num + den - 1) // den


def choose_endpoints(candidates, small_primes):
    # Balance the two excluded residues at each of the first primes outside BASE.
    available = candidates[:160]
    loads = {p: [0] * p for p in small_primes}
    selected = []
    for _ in range(COUNT):
        def score(q):
            return sum((3 ** loads[p][q % p] + 3 ** loads[p][(q - 2) % p] - 2)
                       * 1_000_000 // (p * p) for p in small_primes)
        q = min(available, key=score)
        available.remove(q)
        selected.append(q)
        for p in small_primes:
            loads[p][q % p] += 1
            loads[p][(q - 2) % p] += 1
    return selected


@lru_cache(maxsize=None)
def collision_primes(gap):
    assert gap >= 6 and gap % 6 == 0
    return frozenset(p for v in (gap - 2, gap, gap + 2) for p in trial_factors(v) if p > 11)


def regular_upper(primes):
    extra = 2 * COUNT * (T - 1)
    value = ceil_ratio(UNIT, T ** COUNT)
    for p in primes:
        value = ceil_ratio(value * (p * p + extra), p * p)
    # Sum of 1/m^2 for integers m > TAIL is at most 1/TAIL.
    return ceil_ratio(value * TAIL, TAIL - extra)


def residue_upper(selected, regular):
    irregular = {p for i, q in enumerate(selected) for r in selected[:i]
                 for p in collision_primes(abs(q - r))}
    regular_extra = 2 * len(selected) * (T - 1)
    value = regular
    capacities = []
    for p in sorted(irregular):
        loads = Counter(b % p for q in selected for b in (q, q - 2))
        capacities.append(max(loads.values()))
        extra = sum(T ** n - 1 for n in loads.values())
        assert extra >= regular_extra
        value = ceil_ratio(value * (p * p + extra), p * p + regular_extra)
    # At every other prime the 64 roots are distinct, so a row loses at most one endpoint.
    capacities = sorted(capacities + [1] * 5, reverse=True)
    margins = [len(selected) - sum(capacities[:k]) for k in range(6)]
    return value, margins


def verify_physical_example(selected):
    n, modulus = 15_000_107_236, 13 * 17 * 19
    assert n % BASE == 2116 and n % modulus == 2740
    assert sum(gcd((n - q) * (n - q + 2), modulus) == 1 for q in selected) == 18

    def chen(m):
        return trial_factors(m) == [m] and len(trial_factors(m + 2)) <= 2

    assert all(not chen(n - q) for q in selected)
    q = 5297
    assert q not in selected and chen(n - q) and chen(q) and chen(q + 6)
    assert trial_factors(n - q + 2) == [11, 1363645631]

    loads = {p: Counter(b % p for q in selected for b in (q, q - 2)) for p in (13, 17, 19)}
    direct = sum(T ** sum(v[r % p] for p, v in loads.items()) for r in range(modulus))
    by_prime = 1
    for p, v in loads.items():
        by_prime *= sum(T ** v[r] for r in range(p))
    assert direct == by_prime == 22_300_614_231


def verify_actual_endpoint_partition(prime, p2):
    x = 32_768
    def chen(n):
        return n >= 2 and prime[n] and p2[n + 2]

    endpoints = [q for q in range(2, 2*x + 1) if chen(q) and chen(q + 6)]
    hits, witnesses, forced, exceptional = set(), 0, 0, []
    for n in range(x + x // 2 + 1, 2*x + 1):
        if n % 6 != 4:
            continue
        for q in endpoints:
            if q >= n:
                break
            p = n - q
            if not chen(p):
                continue
            hits.add(n)
            witnesses += 1
            colliding = [t for t in (5, 7, 11) if n % t == q % t]
            if colliding:
                assert colliding == [p]
                forced += 1
            if q % 6 != 5:
                assert p == 3
                exceptional.append((n, p, q))
    assert (len(endpoints), len(hits), witnesses, forced) == (351, 2731, 173918, 106)
    assert exceptional == [(56734, 3, 56731)]


def certify():
    prime, p2 = prime_and_p2_tables(SEARCH_LIMIT + 8)
    pool = [q for q in range(5, SEARCH_LIMIT + 1, 6)
            if prime[q] and prime[q + 6] and p2[q + 2] and p2[q + 8]]
    verify_actual_endpoint_partition(prime, p2)
    small = [p for p in range(13, 74) if prime[p]]
    regular = regular_upper(p for p in range(13, TAIL + 1) if prime[p])
    rows, worst, worst_row = {}, 0, None
    uniform_margins = [COUNT] * 6
    for a in range(4, BASE, 6):
        candidates = [q for q in pool if gcd((a - q) * (a - q + 2), BASE) == 1]
        chosen = choose_endpoints(candidates, small)
        assert len(set(chosen)) == COUNT
        u, margins = residue_upper(chosen, regular)
        uniform_margins = [min(v, w) for v, w in zip(uniform_margins, margins)]
        if u > worst:
            worst, worst_row = u, a
        rows[a] = chosen

    used = set().union(*rows.values())
    for q in used:
        assert all(trial_factors(m) == [m] for m in (q, q + 6))
        assert all(len(trial_factors(m)) <= 2 for m in (q + 2, q + 8))
    assert len(rows) == 385 and worst_row == 2116
    assert len(used) == 717 and max(used) == 499397
    assert uniform_margins == [32, 25, 19, 13, 8, 3]
    assert worst * 6_000_000_000 < UNIT
    verify_physical_example(rows[worst_row])
    if "--rows" in sys.argv[1:]:
        print(json.dumps(rows, separators=(",", ":")))
    else:
        print("Base classes:", len(rows), "true endpoints used:", len(used), "largest:", max(used))
        print("Worst base class:", worst_row, "upper numerator:", worst, "denominator:", UNIT)
        print("All rows have upper bound < 1 / 6,000,000,000")
        print("Guaranteed survivors for 0 through 5 extra prime factors:", uniform_margins)
    return rows


if __name__ == "__main__":
    certify()
