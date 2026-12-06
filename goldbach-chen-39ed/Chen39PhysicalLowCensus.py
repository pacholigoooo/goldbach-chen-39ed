"""Exact low-frequency and full two-root counts for the four physical 39ed rows."""

from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path
import sys

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent / "astra-central"))
from Chen39RightParityCensus import factors_in_progression, primes_up_to


def true_rights(x, wheel, cutoff):
    # In the 47 mod 150 rows, remove the one prescribed factor 5.
    hard = wheel % 150 == 47
    scale = 5 if hard else 1
    lower, upper = 5 * x // 6, 7 * x // 8
    first = lower + 1 + (wheel - lower - 1) % 1050
    primes = primes_up_to(isqrt(upper + 8))
    chunks = []
    for start in range(first, upper + 1, 1050 * 500000):
        size = min(500000, (upper - start) // 1050 + 1)
        q = start + 1050 * np.arange(size, dtype=np.int64)
        q_order, _, _ = factors_in_progression(start, 1050, size, primes)
        t_order, _, _ = factors_in_progression(start + 6, 1050, size, primes)
        v_order, v_min, v_sf = factors_in_progression(start + 2, 1050, size, primes)
        u_order, u_min, u_sf = factors_in_progression((start + 8) // scale, 1050 // scale, size, primes)
        mask = ((q_order == 1) & (t_order == 1) & v_sf & u_sf
                & (v_order <= 2) & (u_order <= (1 if hard else 2))
                & (v_min > cutoff) & (u_min > cutoff))
        chunks.append(q[mask])
    return np.concatenate(chunks)


def count_row(x, wheel, primes):
    modulus = prod(primes)
    local_mass = prod(p - 2 for p in primes)
    assert modulus ** 2 <= x and gcd(modulus, 1050) == 1
    cutoff = primes[-1]
    y = isqrt(isqrt(isqrt(x)))
    assert y < primes[0] * primes[1]
    right = true_rights(x, wheel, cutoff)
    size = len(right)
    targets = np.arange(modulus, dtype=np.int64)
    full = np.full(modulus, size, dtype=np.int64)
    # Low frequencies are zero and the single-prime denominators at most Y.
    # Scale by the CRT period so that this rational projection is exact.
    low_num = np.full(modulus, size * local_mass, dtype=np.int64)
    for count in range(1, len(primes) + 1):
        for subset in combinations(primes, count):
            d = prod(subset)
            residues = np.arange(d, dtype=np.int64)
            roots = residues[(residues * (residues + 2)) % d == 0]
            assert len(roots) == 2**count
            hist = np.bincount(right % d, minlength=d)
            bad = sum(np.roll(hist, int(u)) for u in roots)
            full += (-1)**count * bad[targets % d]
            if count == 1 and d <= y:
                low_num += d * (local_mass // (d - 2)) * (size - bad[targets % d])
                low_num -= local_mass * size
    assert sum(map(int, full)) == local_mass * size
    assert sum(map(int, low_num)) == modulus * local_mass * size
    # Verify the projection, including the sign of both congruences, directly
    # on the full convolution for each retained prime denominator.
    for p in primes:
        if p <= y:
            for r in range(p):
                assert sum(map(int, low_num[r::p])) == modulus * sum(map(int, full[r::p]))
    for n in {0, 1, modulus - 1, int(np.argmin(full)), int(np.argmin(low_num))}:
        direct = np.ones(size, dtype=bool)
        for p in primes:
            direct &= ((n - right) % p != 0) & ((n - right + 2) % p != 0)
        assert np.count_nonzero(direct) == full[n]
    assert int(low_num.min()) > 0
    # Every periodic class is reached in the actual target interval on
    # each compatible class mod 1050.
    assert (2*x - (x + x//2)) // 1050 >= modulus
    tail_num = modulus * full - low_num
    print(f"X={x} wheel={wheel} Z={cutoff} D={modulus} Y={y} true_rights={size} "
          f"full_min={int(full.min())} full_max={int(full.max())} "
          f"low_min={Fraction(int(low_num.min()),modulus)} "
          f"min_to_mean={Fraction(int(low_num.min()),local_mass*size)} "
          f"max_abs_tail={Fraction(int(np.max(np.abs(tail_num))),modulus)}", flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("X", type=int, nargs="+")
    parser.add_argument("--wheels", type=int, nargs="+", choices=[11, 311, 347, 647],
                        default=[11, 311, 347, 647])
    args = parser.parse_args()
    for x in args.X:
        if not 10**9 <= x <= 10**13:
            parser.error("X must lie between 10^9 and 10^13")
        primes = (11, 13, 17, 19) if (11*13*17*19)**2 <= x else (11, 13, 17)
        for wheel in args.wheels:
            count_row(x, wheel, primes)
