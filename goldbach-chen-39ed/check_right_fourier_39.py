"""Certify a continuous Fourier upper bound for signed, one-dimensional 39ed witnesses."""

import argparse
import json
from decimal import Decimal, Inexact, MAX_EMAX, MIN_EMIN, localcontext
from itertools import combinations
from math import gcd, isqrt

import numpy as np

from check_segmented_39 import left_flags, odd_primes, trial_chen
from check_chen_window import trial_factors


def coefficient_product(biased, max_coefficient):
    size = len(biased)
    if size < 4000:
        width = biased.dtype.itemsize
        product = int.from_bytes(biased.tobytes(), "little") * int.from_bytes(biased[::-1].tobytes(), "little")
        return np.frombuffer(product.to_bytes((2*size-1)*width, "little"), dtype=f"<u{width}")
    # libmpdec uses fast exact transforms for long products. Base 10^digits
    # strictly exceeds every convolution coefficient, so carries cannot mix them.
    digits = len(str(max_coefficient))
    packed = np.char.zfill(biased.astype(f"S{digits}"), digits)
    with localcontext() as ctx:
        ctx.prec = (2*size-1)*digits + 1
        ctx.Emax, ctx.Emin = MAX_EMAX, MIN_EMIN
        ctx.traps[Inexact] = True
        a = Decimal(packed.tobytes().decode("ascii"))
        b = Decimal(packed[::-1].tobytes().decode("ascii"))
        raw = format(a*b, "f").zfill((2*size-1)*digits)
    if len(raw) != (2*size-1)*digits:
        raise ArithmeticError("Decimal convolution did not fit its certified coefficient width")
    return np.frombuffer(raw.encode("ascii"), dtype=f"S{digits}").astype(np.uint64)


def autocorrelation_bound(values):
    """Exact signed aperiodic correlations, obtained from one carry-free integer product."""
    size = len(values)
    if size == 0:
        return 0
    shift = max(0, -int(min(values)))
    maximum = int(max(values)) + shift
    max_coefficient = size * maximum**2
    if max_coefficient >= 2**64:
        raise OverflowError("Coefficient width must exceed 64 bits")
    width = 4 if max_coefficient < 2**32 else 8
    biased = (values + shift).astype(f"<u{width}")
    coeff = coefficient_product(biased, max_coefficient)
    prefix = np.concatenate(([0], np.cumsum(values, dtype=np.int64)))
    # The signed accumulator fits in int64 even after subtracting the three bias terms.
    if 8 * size * max(1, shift, maximum)**2 >= 2**63:
        raise OverflowError("Signed debiasing calls for a wider accumulator")
    h = np.arange(size, dtype=np.int64)
    corr = (coeff[size-1:].astype(np.int64) - shift * (prefix[size-h] + prefix[size] - prefix[h])
            - shift**2 * (size-h))
    if any(corr[k] != values[:size-k] @ values[k:] for k in {0, 1, size//3, size-1} if k < size):
        raise ArithmeticError("Kronecker correlation and direct products disagree")
    absolute_sum = int(corr[0]) + 2 * sum(abs(int(v)) for v in corr[1:])
    # |sum v_j e(j*t)|^2 <= C_0+2*sum_{h>0} |C_h| at every real frequency.
    return isqrt(absolute_sum) + int(isqrt(absolute_sum)**2 != absolute_sum)


def permitted(q, wide):
    five = q % 30 == 11 or (q % 30 == 17 and (q + 8) % 25 != 0)
    return (five if wide else q % 150 in (11, 47)) and all((q+h) % 7 != 0 for h in (0, 2, 6, 8))


def clean_reference(q, cut, wide):
    last = (q + 8) // 5 if (q + 8) % 5 == 0 else q + 8
    return (trial_chen(q) and permitted(q, wide) and (q + 8) % 25 != 0 and
            all(min(trial_factors(t)) > cut for t in (q, q + 2, q + 6, last)))


def four_row_certificate(rows):
    targets = range(4, 1050, 6)
    full_mask = (1 << len(targets)) - 1
    masks = {}
    cost = {}
    for row in rows:
        r = row["residue"]
        masks[r] = sum(1 << j for j, t in enumerate(targets)
                       if gcd((t-r)*(t-r+2), 210) == 1)
        cost[r] = row["certified_bound"]
    covers = [(a,b,c,d) for a,b,c,d in combinations(sorted(masks), 4)
              if masks[a] | masks[b] | masks[c] | masks[d] == full_mask]
    chosen = min(covers, key=lambda rs: (max(cost[r] for r in rs), sum(cost[r] for r in rs), rs))
    # Independent lookup in the same residues used by the Lean definition of leftSlot.
    for t in targets:
        if not any(all(((t+1050-r) % 1050+h) % p for p in (2,3,5,7) for h in (0,2))
                   for r in chosen):
            raise ArithmeticError(f"No selected progression covers target {t}")
    return dict(residues=chosen, covers_of_size_four=len(covers), target_classes=len(targets),
                certified_maximum=max(cost[r] for r in chosen),
                sum_of_bounds=sum(cost[r] for r in chosen))


def certify(x, cut, clean_sinks=True, wide=False):
    n = 3 * x // 5
    if not (x >= 10000 and 7 <= cut <= isqrt(2*n + 8) and 2*n + 8 < 2**32):
        raise ValueError("Unsupported scale or cutoff")
    first, last = (n - 5) // 6 + 1, (2*n - 5) // 6
    base_primes = odd_primes(isqrt(2*n + 8))
    primes = [int(2*i+1) for i in np.flatnonzero(base_primes) if i >= 2]
    quotient = odd_primes((2*n+8)//5)
    anchor = np.empty(last-first+2, dtype=np.bool_)
    for a in range(first, last+2, 2**20):
        b = min(a+2**20, last+2)
        anchor[a-first:b-first] = left_flags(a, b-1, primes, quotient, True)
    rows = []
    for residue in range(1050):
        if not permitted(residue, wide):
            continue
        q0 = n+1 + (residue-n-1) % 1050
        q = np.arange(q0, 2*n+1, 1050, dtype=np.int64)
        pos = (q-5)//6-first
        truth = anchor[pos] & anchor[pos+1]
        ref = anchor[pos].copy()
        stripped = (q+8)//5 if (residue+8) % 5 == 0 else q+8
        ref &= (q+8) % 25 != 0
        for d in primes:
            if d > cut:
                break
            ref &= ((q+2) % d != 0) & ((q+6) % d != 0) & (stripped % d != 0)
        for j in {0, len(q)//5, len(q)//2, len(q)-1}:
            if 0 <= j < len(q):
                v = int(q[j])
                if ref[j] != clean_reference(v, cut, wide) or truth[j] != (trial_chen(v) and trial_chen(v+6)):
                    raise ArithmeticError(f"Independent factorization failed at {v}")
        sources = np.flatnonzero(ref)
        sinks = np.flatnonzero(truth & ref if clean_sinks else truth)
        weight = ref.astype(np.int64)
        if len(sinks) and len(sources):
            j = np.searchsorted(sinks, sources)
            left, right = sinks[np.maximum(0, j-1)], sinks[np.minimum(j, len(sinks)-1)]
            nearest = np.where(abs(sources-left) <= abs(sources-right), left, right)
            np.add.at(weight, nearest, -1)
        if not np.array_equal(weight[~truth], ref[~truth].astype(np.int64)):
            raise ArithmeticError("A negative correction left the true right support")
        m = min(autocorrelation_bound(weight), int(abs(weight).sum()))
        method = "nearest"
        if len(sinks):
            # For a fixed set of sinks, constant signed values on it minimize
            # the squared norm subject to total mass zero and fixed outside values.
            uniform = len(sinks) * ref.astype(np.int64)
            uniform[sinks] = -(len(sources) - int(ref[sinks].sum()))
            if int(uniform.sum()) != 0 or not np.array_equal(
                    uniform[~truth], len(sinks) * ref[~truth].astype(np.int64)):
                raise ArithmeticError("Invalid rational row correction")
            numerator = min(autocorrelation_bound(uniform), int(abs(uniform).sum()))
            bound = (numerator + len(sinks) - 1) // len(sinks)
            if bound < m:
                method, m = "uniform", bound
        rows.append(dict(residue=residue, reference=len(sources), matched_true=len(sinks),
                         total_signed_mass=int(weight.sum()), method=method, certified_bound=m))
    result = dict(X=x, N=n, cut=cut, clean_sinks=clean_sinks, reference=sum(r["reference"] for r in rows),
                  certified_fourier_sup=sum(r["certified_bound"] for r in rows), rows=rows)
    if wide:
        result["four_row_certificate"] = four_row_certificate(rows)
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("X", type=int)
    p.add_argument("--cut", type=int, default=31)
    p.add_argument("--all-sinks", action="store_true", help="include genuine endpoints outside the reference")
    p.add_argument("--wide", action="store_true", help="find the best four-class cover across all 27 rows")
    a = p.parse_args()
    print(json.dumps(certify(a.X, a.cut, not a.all_sinks, a.wide)))
