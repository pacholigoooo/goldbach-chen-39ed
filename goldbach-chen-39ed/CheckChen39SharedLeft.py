"""Compute a joint lower certificate from the bare right counts and left pair counts."""

from math import isqrt

import numpy as np


def chen_table(limit):
    prime = np.ones(limit + 3, dtype=bool)
    prime[:2] = False
    for p in range(2, isqrt(limit + 2) + 1):
        if prime[p]:
            prime[p*p::p] = False
    factors = np.flatnonzero(prime)
    p2 = prime.copy()
    for i, p in enumerate(factors):
        if p*p > limit + 2:
            break
        end = factors.searchsorted((limit + 2)//p, side="right")
        p2[p * factors[i:end]] = True
    return prime, prime[:-2] & p2[2:]


def moment_cap(histogram, chosen):
    count = sum(histogram)
    if count == 0:
        return 0
    first = sum(i*f for i, f in enumerate(histogram))
    second = sum(i*i*f for i, f in enumerate(histogram))
    cap = first
    for j in range(len(histogram)):
        square = second - 2*j*first + j*j*count
        t = isqrt(square // count)
        abs_cap = (square + count*t*(t+1)) // (2*t+1)
        excess_cap = (first - j*count + abs_cap) // 2
        cap = min(cap, j*chosen + excess_cap)
    return cap


def test(scale, cutoff, modulus=1050):
    prime, chen = chen_table(2*scale+10)
    candidates = np.arange(scale+(29-scale) % 30, 9*scale//8+1, 30)
    for p in np.flatnonzero(prime[:cutoff+1]):
        candidates = candidates[(candidates%p != 0) & ((candidates+2)%p != 0)]
    targets = np.arange(3*scale//2+1+(16-3*scale//2-1) % modulus, 2*scale+1, modulus)
    left = chen[candidates]
    total, chosen = len(candidates), int(left.sum())
    xor_count = np.zeros(total, dtype=int)
    left_pairs = 0
    separate = 0
    observed = 0
    upper_by_target = []
    separate_targets = observed_targets = 0
    for n in targets:
        a, b = chen[n-candidates], chen[n-candidates+6]
        au, bu = int((left & a).sum()), int((left & b).sum())
        ab = int((a & b).sum())
        left_pairs += au + bu
        individual = max(0, au+bu-chosen, au+ab-int(a.sum()), bu+ab-int(b.sum()))
        actual = int((left & a & b).sum())
        separate += individual
        observed += actual
        separate_targets += individual > 0
        observed_targets += actual > 0
        upper_by_target.append(min(au, bu, ab))
        xor_count += a ^ b
    hist = list(map(int, np.bincount(xor_count, minlength=len(targets)+1)))
    hist_cap = sum(map(int, sorted(xor_count, reverse=True)[:chosen]))
    caps = (moment_cap(hist, chosen), hist_cap)
    lower = [max(0, (left_pairs-cap+1)//2) for cap in caps]
    assert lower[0] <= lower[1] <= observed and separate <= observed
    cumulative = np.cumsum(sorted(upper_by_target, reverse=True))
    cert_targets = [int(cumulative.searchsorted(value)) + 1 if value else 0 for value in lower]
    assert max(cert_targets + [separate_targets]) <= observed_targets
    print("X, cutoff, modulus, targets, left samples, true left", scale, cutoff,
          modulus, len(targets), total, chosen)
    print("separate lower, two-moment lower, histogram lower, actual hits",
          separate, *lower, observed)
    print("certified distinct targets (separate, moments, histogram), actual",
          separate_targets, *cert_targets, observed_targets)
    return separate, *lower, observed


if __name__ == "__main__":
    test(500_000, 31, 30)
    test(1_000_000, 61, 30)
