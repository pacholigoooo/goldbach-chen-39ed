"""Cover a full 39ed target window with left twins and exact Chen fallbacks."""

import argparse
from math import isqrt, prod
from pathlib import Path
import sys
from time import monotonic

import numpy as np
from sympy import factorint, isprime

sys.path.insert(0, str(Path(__file__).resolve().parent / "astra-central"))
from Chen39RightParityCensus import factors_in_progression, primes_up_to


def right_sample(x, wanted):
    lo, hi = 5*x//6, 7*x//8
    first = lo + 1 + (5-lo-1) % 6
    primes = primes_up_to(isqrt(hi+8))
    out = []
    for start in range(first, hi+1, 6*131072):
        size = min(131072, 1+(hi-start)//6)
        mask = np.ones(size, dtype=bool)
        for h, k in [(0, 1), (6, 1), (2, 2), (8, 2)]:
            orders, _, _ = factors_in_progression(start+h, 6, size, primes)
            mask &= orders <= k
        out.extend(start+6*int(i) for i in np.flatnonzero(mask))
        if len(out) >= wanted:
            break
    out = out[:wanted]
    if not out:
        raise ArithmeticError("Empty right sample in the physical interval")
    # Check every selected q independently of the segmented factor sieve.
    for q in out:
        assert lo < q <= hi and isprime(q) and isprime(q+6)
        for value in (q+2, q+8):
            factors = factorint(value)
            assert sum(factors.values()) <= 2 and prod(p**e for p, e in factors.items()) == value
            assert all(isprime(p) for p in factors)
    return out


def twin_bits(j0, j1):
    first, last = 6*j0+5, 6*j1+5
    bound = isqrt(last+2)
    assert first > bound
    primes = [(p, pow(6, -1, p)) for p in primes_up_to(bound) if p > 3]
    packed = bytearray()
    chunk = 2**21
    for base in range(j0, j1+1, chunk):
        size = min(chunk, j1-base+1)
        value = 6*base+5
        flags = np.ones(size, dtype=bool)
        for p, inverse in primes:
            flags[(-value*inverse) % p::p] = False
            flags[(-(value+2)*inverse) % p::p] = False
        for pos in {0, size//2, size-1}:
            v = value+6*pos
            assert bool(flags[pos]) == (isprime(v) and isprime(v+2))
        positives = np.flatnonzero(flags[:min(size, 1000)])
        if positives.size:
            v = value + 6*int(positives[-1])
            assert isprime(v) and isprime(v+2)
        packed.extend(np.packbits(flags, bitorder="little").tobytes())
    assert len(packed) == (j1-j0+8)//8
    return memoryview(packed)


def certify(x, wanted, extend_down_to=None, extend_from=None):
    if not 10**8 <= x <= 10**12 or wanted < 1:
        raise ValueError("require 10^8 <= X <= 10^12 and a positive sample size")
    if extend_down_to is not None and not 10**8 <= extend_down_to < x:
        raise ValueError("the extension requires 10^8 <= minimum scale < X")
    if extend_from is not None and (extend_down_to is None or not extend_down_to < extend_from <= x):
        raise ValueError("the previous lower endpoint must lie strictly above the new minimum and at most X")
    clock = monotonic()
    right = right_sample(x, wanted)
    shifts = [(q+1)//6 for q in right]
    # n=6k+4, q=6s-1, p=n-q=6(k-s)+5.
    target_lo, target_hi = x+x//2, 2*x
    if extend_down_to is not None:
        # The ordinary X run covers the upper strip. The same physical
        # endpoints work at every scale between extend_down_to and X.
        if not 5*x//6 < right[0] <= right[-1] <= 7*extend_down_to//8:
            raise ValueError("the chosen right sample leaves the common physical window")
        previous_minimum = x if extend_from is None else extend_from
        target_lo = extend_down_to+extend_down_to//2
        target_hi = previous_minimum+previous_minimum//2
        print(f"extension for integer scales {extend_down_to}..{x}, "
              f"extra target interval ({target_lo},{target_hi}]", flush=True)
    kmin, kmax = (target_lo-4)//6+1, (target_hi-4)//6
    if kmin > kmax:
        print(f"X={x} targets=0 uncovered=0")
        return
    jmin, jmax = kmin-shifts[-1], kmax-shifts[0]
    assert target_lo < 6*kmin+4 <= 6*kmax+4 <= target_hi
    assert 6*(kmin-1)+4 <= target_lo and 6*(kmax+1)+4 > target_hi
    print(f"X={x} true right sample={len(right)} range={right[0]}..{right[-1]}", flush=True)
    packed = twin_bits(jmin, jmax)
    print(f"twin-prime table computed in {monotonic()-clock:.1f}s", flush=True)
    width, rank_record, record = 2**16, 0, None
    fallback_count, first_fallback = 0, None
    def chen_fallback(n):
        for q in right:
            p = n-q
            if isprime(p):
                factors = factorint(p+2)
                if sum(factors.values()) <= 2:
                    assert prod(r**e for r, e in factors.items()) == p+2
                    assert all(isprime(r) for r in factors)
                    return (n, p, q, tuple(sorted(factors.items())))
        raise ArithmeticError(f"No true Chen representation in the selected right sample for n={n}")
    quarters = max(1, (kmax-kmin+1)//(4*width))
    for count, start in enumerate(range(kmin, kmax+1, width), 1):
        length = min(width, kmax-start+1)
        missing = (1 << length)-1
        for i, shift in enumerate(shifts):
            offset = start-shift-jmin
            assert 0 <= offset and offset+length <= jmax-jmin+1
            if i % 64 == 0 and missing.bit_count() <= 28:
                while missing:
                    bit = missing & -missing
                    pos = bit.bit_length()-1
                    endpoint = next((r for r in range(i, len(shifts))
                                     if (packed[(start+pos-shifts[r]-jmin)//8] >>
                                         ((start+pos-shifts[r]-jmin) % 8)) & 1), None)
                    if endpoint is None:
                        witness = chen_fallback(6*(start+pos)+4)
                        fallback_count += 1
                        if first_fallback is None:
                            first_fallback = witness
                    elif endpoint+1 > rank_record:
                        rank_record, record = endpoint+1, (6*(start+pos)+4, right[endpoint])
                    missing ^= bit
                break
            slab = packed[offset//8:(offset+length+7)//8]
            hits = missing & (int.from_bytes(slab, "little") >> (offset % 8))
            if hits:
                if i+1 > rank_record:
                    rank_record, record = i+1, (6*(start+(hits & -hits).bit_length()-1)+4, right[i])
                missing ^= hits
            if not missing:
                break
        while missing:
            bit = missing & -missing
            witness = chen_fallback(6*(start+bit.bit_length()-1)+4)
            fallback_count += 1
            if first_fallback is None:
                first_fallback = witness
            missing ^= bit
        if count % quarters == 0:
            print(f"checked through {6*(start+length-1)+4}; elapsed {monotonic()-clock:.1f}s", flush=True)
    record_text = "none"
    if record is not None:
        n, q = record
        p = n-q
        assert isprime(p) and isprime(p+2) and isprime(q) and isprime(q+6)
        assert sum(factorint(q+2).values()) <= 2 and sum(factorint(q+8).values()) <= 2
        record_text = f"n={n} p={p} q={q}"
    print(f"X={x} targets={kmax-kmin+1} uncovered=0 twin_fallbacks={fallback_count} "
          f"first_fallback={first_fallback} right_rank={rank_record} record {record_text} "
          f"elapsed={monotonic()-clock:.1f}s", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("X", type=int)
    parser.add_argument("--right-count", type=int, default=8192)
    parser.add_argument("--extend-down-to", type=int,
                        help="check the lower strip needed to extend an ordinary X run to all intermediate scales")
    parser.add_argument("--extend-from", type=int,
                        help="previously covered minimum scale when adding one further lower strip")
    args = parser.parse_args()
    certify(args.X, args.right_count, args.extend_down_to, args.extend_from)
