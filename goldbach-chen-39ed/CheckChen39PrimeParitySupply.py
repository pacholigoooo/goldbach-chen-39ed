"""Recompute the constants, signs, anchor collisions and true 39ed row counts."""

from fractions import Fraction
from math import isqrt

import numpy as np

from CheckChen39FermatWindow import integer_root, sieves


def small_primes(limit):
    flags = bytearray(b"\x01") * (limit + 1)
    flags[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = bytes(1 + (limit - p*p)//p)
    return [p for p in range(5, limit + 1) if flags[p]]


def certificate(cutoff=10007):
    p1 = p3 = Fraction(1)
    for p in small_primes(cutoff):
        d = p * (p - 1)
        p1 *= Fraction(d - 1, d)
        p3 *= Fraction(d - 3, d)
    p3_lower = p3 * (1 - Fraction(3, cutoff))
    c = Fraction(2, 3) * p3_lower - p1 / 2
    lane_margin = 2*p3_lower - p1
    assert c > Fraction(139, 5000)
    assert lane_margin > Fraction(53, 100)
    print(f"Y={cutoff} certified c >= {int(c*10**9)}/10^9; "
          f"2*P3-P1 >= {int(lane_margin*10**9)}/10^9")


def truth_tables(limit):
    least, prime, omega = sieves(limit)
    mu = np.ones(limit + 1, dtype=np.int8)
    mu[0] = 0
    for p in map(int, np.flatnonzero(prime)):
        mu[p::p] *= -1
        if p*p <= limit:
            mu[p*p::p*p] = 0
    sf = np.ones(limit + 1, dtype=bool)
    sf[0] = False
    for p in np.flatnonzero(prime[:isqrt(limit) + 1]):
        sf[p*p::p*p] = False
    assert np.array_equal(mu, np.where(sf, np.where(omega % 2, -1, 1), 0))
    cap = integer_root(limit, 3) + 1
    cube = np.minimum(least, cap).astype(np.int64)**3
    cube_test = cube > np.arange(limit + 1)
    assert np.array_equal(prime[2:], ((mu == -1) & cube_test)[2:])
    return prime, omega, sf, mu, cube_test


def check_window(x, tables):
    prime, omega, sf, mu, cube_test = tables
    end = 2*x
    lo = x + x//2
    q = np.flatnonzero(prime[lo+1:end-4]) + lo+1
    v = mu[q+6].astype(np.int64)
    chi = np.where(q % 6 == 1, 1, -1)
    assert np.all((q % 6 == 1) | (q % 6 == 5))
    all_sf = sf[q+2] & sf[q+6] & sf[q+8]
    n = q + np.where(chi == 1, 3, 5)
    assert np.all((n > lo) & (n <= end) & (n % 6 == 4))
    is_true = prime[q+6] & (omega[q+2] <= 2) & (omega[q+8] <= 2)
    assert 4*np.sum((chi == -1) & (v == -1)) == np.sum(v*v-v-chi*v*v+chi*v)
    print(f"X={x:,} primes={len(q):,} squarefree={sum(map(int, all_sf)):,} "
          f"chi_mu_sum={int(np.dot(chi, v)):+,}")
    for sign in (-1, 1):
        hits = all_sf & (v == sign)
        values, counts = np.unique(n[hits], return_counts=True)
        duplicates = values[counts == 2]
        assert np.all(counts <= 2)
        assert np.all(prime[duplicates-5] & prime[duplicates-3])
        true = hits & is_true
        assert len(np.unique(n[true])) == np.sum(true)  # These intervals start beyond 16.
        print(f"  sign={sign:+} eligible={np.sum(hits):,} targets={len(values):,} "
              f"collisions={len(duplicates):,} genuine={np.sum(true):,} "
              f"all_omega_gt_2={np.sum(hits & (omega[q+2] > 2) & (omega[q+6] > 2) & (omega[q+8] > 2)):,}")
    chen = prime[:-2] & (omega[2:] <= 2)
    allq = np.flatnonzero(chen[:end+1] & (omega[8:end+9] <= 2))
    targets = list(range(lo + 1 + (4-(lo+1))%6, end+1, 6))
    for target in [targets[0], targets[len(targets)//2], targets[-1]]:
        qrow = allq[allq <= target]
        qrow = qrow[chen[target-qrow]]
        qneg = qrow[mu[qrow+6] == -1]
        charged = qneg[~cube_test[qneg+6]]
        clean = np.setdiff1d(qneg, charged)
        # Enumerate left witnesses directly from the original definition.
        p = np.arange(target+1)
        truth = np.sort(target-p[chen[p] & chen[target-p] & chen[target-p+6]])
        assert np.array_equal(clean, truth)
        print(f"  n={target:,} negatives={len(qneg):,} charged={len(charged):,} true={len(truth):,}")
        right = np.flatnonzero(prime[(5*x)//6+1:(7*x)//8-7]) + (5*x)//6+1
        right = right[(right % 6 == 5) & chen[target-right]]
        left = target-right
        forms = [left, left+2, right, right+2, right+6, right+8]
        valid = np.logical_and.reduce([sf[t] for t in forms])
        for i, t in enumerate(forms):
            for other in forms[:i]:
                valid &= np.gcd(t, other) == 1
        neg_count = np.sum(valid & (mu[right+6] == -1))
        pos_count = np.sum(valid & (mu[right+6] == 1))
        assert neg_count + pos_count == np.sum(valid)
        print(f"    physical window, true Chen left, six-form product squarefree: "
              f"- {neg_count:,}, + {pos_count:,}")


def check_anchor_intersection(tables):
    prime, omega, _, _, _ = tables
    chen = prime[:-2] & (omega[2:] <= 2)
    targets = np.arange(10, len(chen)-3, 6)
    both = chen[targets-3] & chen[targets+3] & chen[targets-5] & chen[targets+1]
    assert targets[both].tolist() == [10, 16]


if __name__ == "__main__":
    certificate()
    xs = [2**16, 2**20]
    tables = truth_tables(2*max(xs)+8)
    check_anchor_intersection(tables)
    for size in xs:
        check_window(size, tables)
