"""Recertify selected prefix windows by direct 64-bit factor counts and additive counts."""

import csv
import json
import sys
from math import isqrt
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent))
from check_chen_window import chen_table
from CheckHeckeWindowModulus import prime_table, trial_factors


def factor_counts(first, length, primes):
    """Count all prime factors of each physical 6-spaced integer, including repeats."""
    last = first + 6*(length-1)
    remaining = np.arange(first, last+1, 6, dtype=np.uint64)
    multiplicity = np.zeros(length, dtype=np.uint8)
    for d in primes:
        if d*d > last:
            break
        if d < 5:
            continue
        offset = -first*pow(6, -1, d) % d
        if offset >= length:
            continue
        residual = remaining[offset::d]
        count = multiplicity[offset::d]
        residual //= d
        count += 1
        while True:
            repeats = residual % d == 0
            if not repeats.any():
                break
            residual[repeats] //= d
            count[repeats] += 1
    return multiplicity + (remaining > 1)


def exact_window(target, last, q_values, primes, half=4096):
    mid = (target-4)//6
    lo, hi = mid-half, min((last-4)//6, mid+half)
    shifts = [(q+1)//6 for q in q_values]
    p_start = lo-max(shifts)
    p_end = hi-min(shifts)
    first = 6*p_start+5
    length = p_end-p_start+1
    n_values = hi-lo+1
    left = (factor_counts(first,length,primes) == 1) & (factor_counts(first+2,length,primes) <= 2)
    sums = np.zeros(n_values, dtype=np.uint16)
    for shift in shifts:
        i = lo-shift-p_start
        sums += left[i:i+n_values]
    low, high = int(sums.min()), int(sums.max())
    assert low >= 3
    return {'first_target': 6*lo+4, 'last_target': 6*hi+4, 'targets': n_values,
            'exact_seed_min': low, 'first_min_target': 6*(lo+int(sums.argmin()))+4,
            'exact_seed_max': high, 'seed_witnesses': int(sums.sum(dtype=np.uint64))}


def main():
    report = json.loads((ROOT/'twenty-billion-prefix.json').read_text(encoding='utf-8-sig'))
    alternate = json.loads((ROOT/'twenty-billion-independent.json').read_text(encoding='utf-8-sig'))
    assert all(report[k] == alternate[k] for k in ('targets', 'top', 'seed_count', 'capped_counts'))
    assert alternate['residual_targets'] == [r['n'] for r in report['fallback_samples']]
    limit = report['top']
    table = prime_table(isqrt(limit+8))
    primes = [d for d in range(2,len(table)) if table[d]]
    root_seeds = chen_table(report['seed_ceiling']+6)
    seeds = [q for q in range(5,report['seed_ceiling']+1,6) if root_seeds[q] and root_seeds[q+6]]
    assert len(seeds) == report['seed_count'] == 3604
    extrema = []
    for row in alternate['small_seed_extrema']:
        n, k = row['n'], row['k']
        q_list = []
        for q in seeds:
            if q > row['q']:
                break
            p = n-q
            if trial_factors(p,primes) == [(p,1)] and sum(e for _,e in trial_factors(p+2,primes))<=2:
                q_list.append(q)
        assert len(q_list) == k and q_list == row['first_seeds'] and q_list[-1] == row['q']
        extrema.append({'k':k, 'n':n, 'all_seeds_through_cutoff':q_list})
    probes = []
    for p, factors, good in ((4_295_360_519, [(65_539,2)], True),
                             (4_295_491_589, [(65_537,1),(65_543,1)], True),
                             (6_606_457_283, [(5,1),(20_161,1),(65_537,1)], False)):
        cf = trial_factors(p+2,primes)
        assert trial_factors(p,primes) == [(p,1)] and cf == factors
        assert (sum(e for _,e in cf) <= 2) == good
        probes.append({'p':p,'p_plus_two':cf,'chen':good})
    with (ROOT/'twenty-billion-windows.csv').open(encoding='utf-8-sig',newline='') as f:
        rows = list(csv.DictReader(f))
    centers = (750_000_004, 4_294_967_296, 4_295_360_524, 6_606_457_288,
               10_000_000_000, report['largest_used_seed_record']['n'], report['last_target'])
    windows = [exact_window(n,report['last_target'],seeds,primes) for n in centers]
    assert all(windows[i]['last_target'] < windows[i+1]['first_target'] for i in range(len(windows)-1))
    print(json.dumps({'coverage_blocks':len(rows), 'integer_type': 'uint64', 'seed_count':len(seeds),
                      'total_disjoint_targets':sum(w['targets'] for w in windows),
                      'prime_factor_probes':probes, 'independent_extremum_check':extrema, 'windows':windows},indent=2))


if __name__ == '__main__':
    main()
