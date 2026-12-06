"""Verify genuine witnesses in disjoint interior q-bands with full-product squarefreeness."""

import argparse
import json
from functools import cache
from math import gcd, isqrt

import numpy as np

from check_segmented_39 import left_flags, odd_primes, offset, trial_chen
from check_chen_window import trial_factors


def factors_of(n, primes):
    # All four right forms are coprime to 6.
    factors = []
    for d in primes:
        if d * d > n:
            break
        while n % d == 0:
            factors.append(d)
            n //= d
    if n > 1:
        factors.append(n)
    return factors


def right_band(lo, hi, raw, base, primes, cut):
    selected = []
    for residue in (11, 47):
        for q in range(lo + (residue - lo) % 150, hi, 150):
            j = (q - 5) // 6 - base
            if not (raw[j] and raw[j + 1]):
                continue
            if any((q + h) % 7 == 0 for h in (0, 2, 6, 8)) or (q + 8) % 25 == 0:
                continue
            a = factors_of(q + 2, primes)
            b = factors_of(q + 8, primes)
            stripped = b[1:] if b[0] == 5 else b
            if any(d <= cut for d in a + stripped):
                continue
            factors = [q, q + 6] + a + b
            if len(factors) != len(set(factors)):
                continue
            selected.append((q, tuple(d for d in factors if d > cut)))
    return sorted(selected)


def direct_witness(n, q, cut, scale):
    p = n - q
    if not all(trial_chen(v) for v in (p, q, q + 6)):
        return False
    if not (scale < p <= 2 * scale and scale < q <= 2 * scale):
        return False
    raw = [trial_factors(v) for v in (p, p + 2, q, q + 2, q + 6, q + 8)]
    product = sum(raw, [])
    stripped = [d for d in raw[-1] if d != 5]
    return (len(product) == len(set(product)) and q % 150 in (11, 47) and
            all(7 not in f for f in raw[2:]) and (q + 8) % 25 != 0 and
            all(d > cut for d in sum(raw[:-1], []) + stripped))


def test_band(kfirst, kstop, selected, left, base, scale, cut, batch):
    missed = 0
    examples = []
    record = None
    for start in range(kfirst, kstop, batch):
        missing = np.arange(start, min(start + batch, kstop), dtype=np.int64)
        for i, (q, divisors) in enumerate(selected):
            if missing.size < 160:
                remaining = []
                for v in missing:
                    k = int(v)
                    for qr, ds in selected[i:]:
                        p = 6 * k + 4 - qr
                        if left[(p - 5) // 6 - base] and all(p % d not in (0, d - 2) for d in ds):
                            if record is None or qr > record[1]:
                                record = (6 * k + 4, qr)
                            break
                    else:
                        remaining.append(k)
                missing = np.asarray(remaining, dtype=np.int64)
                break
            found = left[missing - (q + 1) // 6 - base]
            pos = np.flatnonzero(found)
            if pos.size:
                p = 6 * missing[pos] + 4 - q
                keep = np.ones(pos.size, dtype=np.bool_)
                for d in divisors:
                    residue = p % d
                    keep &= (residue != 0) & (residue != d - 2)
                found[pos] = keep
                if keep.any() and (record is None or q > record[1]):
                    record = (int(p[np.argmax(keep)]) + q, q)
                missing = missing[~found]
        missed += missing.size
        examples.extend(6 * int(k) + 4 for k in missing[:max(0, 3 - len(examples))])
    if record and not direct_witness(*record, cut, scale):
        raise ArithmeticError(f"Independent complete witness check failed at {record}")
    return dict(right_candidates=len(selected), missing=missed, first_missing=examples,
                last_used_q_witness=record)


@cache
def inverse_six(d):
    return pow(6, -1, d)


def check_band_by_translates(kfirst, kstop, selected, left, base, batch):
    """Independent bit-set coverage, rejecting cross-collisions by residue classes."""
    packed = np.packbits(left, bitorder="little").tobytes()
    unresolved = 0
    for start in range(kfirst, kstop, batch):
        length = min(kstop - start, batch)
        missing = (1 << length) - 1
        for q, divisors in selected:
            first = start - (q + 1)//6 - base
            if not 0 <= first <= len(left) - length:
                raise ArithmeticError("A translated left window escaped the block")
            section = packed[first//8:(first+length+7)//8]
            hits = missing & (int.from_bytes(section, "little") >> (first % 8))
            if not hits:
                continue
            if hits.bit_count() <= 14:
                product = q*(q+2)*(q+6)*(q+8)
                while hits:
                    low = hits & -hits
                    p = 6*(start+low.bit_length()-1)+4-q
                    if gcd(p*(p+2), product) == 1:
                        missing ^= low
                    hits ^= low
            else:
                forbidden = np.zeros((length+7)//8, dtype=np.uint8)
                for d in divisors:
                    inv = inverse_six(d)
                    for e in (4, 6):
                        k = ((q-e)*inv - start) % d
                        # d is odd. Each group of eight successive hits visits all
                        # eight bit positions, then repeats after d whole bytes.
                        for i in range(k, min(k+8*d, length), d):
                            forbidden[i//8::d] |= 1 << (i % 8)
                missing &= ~(hits & ~int.from_bytes(forbidden.tobytes(), "little"))
            if not missing:
                break
        unresolved += missing.bit_count()
    return unresolved


def check(x, cut, bands, batch, audit, audit_coverage=False):
    if not (x >= 10000 and 7 <= cut < (3 * x // 5) and 1 <= bands <= 100
            and 0 < batch and 2 * x + 8 < 2**32):
        raise ValueError("Out of supported range")
    scale = 3 * x // 5
    j0 = (scale - 5) // 6 + 1
    j1 = (2 * scale - 5) // 6
    left = np.empty(j1 - j0 + 1, dtype=np.bool_)
    primes = [int(2 * i + 1) for i in np.flatnonzero(odd_primes(isqrt(2 * scale + 2))) if i >= 2]
    quotients = odd_primes((2 * scale + 2) // 5)
    for start in range(j0, j1 + 1, 2**20):
        end = min(j1 + 1, start + 2**20)
        left[start-j0:end-j0] = left_flags(start, end - 1, primes, quotients, audit)
    kfirst = (x + x // 2 - 4) // 6 + 1
    kstop = (2 * x - 4) // 6 + 1
    # Every possible p belongs to (N,2N] simultaneously for all n and all these q.
    lo = 6 * (kstop - 1) + 4 - 2 * scale
    hi = 6 * kfirst + 4 - scale
    cuts = [lo + i * (hi - lo) // bands for i in range(bands + 1)]
    if not (scale < lo < hi and hi + 6 <= 2 * scale):
        raise ArithmeticError("The common q interval escaped the physical block")
    rights = [right_band(a, b, left, j0, primes, cut) for a, b in zip(cuts, cuts[1:])]
    first = 6 * j0 + 5
    for d in primes:
        if d > cut:
            break
        left[offset(first + 2, d)::d] = False
    for v in range(isqrt(first + 1) + 1, isqrt(6 * j1 + 7) + 1):
        if v * v % 6 == 1:
            left[(v*v - 7)//6 - j0] = False
    results = [test_band(kfirst, kstop, right, left, j0, scale, cut, batch) for right in rights]
    if audit_coverage:
        for group, result in zip(rights, results):
            independent = check_band_by_translates(kfirst, kstop, group, left, j0, batch)
            if independent != result["missing"]:
                raise ArithmeticError(f"Coverage methods disagree: {independent}, {result['missing']}")
    return dict(X=x, N=scale, targets=kstop - kfirst, cut=cut, band_edges=cuts,
                bands=results, independent_factor_count=audit, independent_coverage=audit_coverage)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("X", type=int)
    p.add_argument("--cut", type=int, default=31)
    p.add_argument("--bands", type=int, default=2)
    p.add_argument("--batch", type=int, default=2**18)
    p.add_argument("--audit", action="store_true")
    p.add_argument("--audit-coverage", action="store_true")
    args = p.parse_args()
    print(json.dumps(check(args.X, args.cut, args.bands, args.batch, args.audit, args.audit_coverage)))
