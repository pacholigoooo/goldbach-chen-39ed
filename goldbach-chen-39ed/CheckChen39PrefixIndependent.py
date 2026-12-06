"""Check three distinct original representations on a finite prefix by factoring p+2."""

import argparse
import json
import sys
from math import isqrt

import numpy as np

from check_chen_window import chen_table
from check_segmented_39 import odd_primes, offset, progression_omega, trial_chen


UINT32_PREFIX = 2**32 - 9


def certify(top, cutoff, block_size=2**22):
    if not 4 <= top <= 2**32 or cutoff < 5:
        raise ValueError("expected 4 <= top <= 2**32 and cutoff >= 5")
    if top > UINT32_PREFIX:
        result = certify(UINT32_PREFIX, cutoff, block_size)
        first = UINT32_PREFIX + 1
        edges = {}
        for n in range(first + (4-first) % 6, top + 1, 6):
            witnesses = []
            for q in range(2, min(n, cutoff) + 1):
                if trial_chen(q) and trial_chen(q+6) and trial_chen(n-q):
                    witnesses.append(q)
                    if len(witnesses) == 3:
                        break
            if len(witnesses) < 3:
                raise ArithmeticError(f"trial division did not certify three witnesses at {n}")
            edges[n] = witnesses
        result.update(top=top, targets=result["targets"] + len(edges),
                      at_least_three=result["at_least_three"] + len(edges), boundary_witnesses=edges)
        return result
    limit = min(cutoff, top)
    right_flags = chen_table(limit + 6)
    right = [q for q in range(5, limit + 1, 6) if right_flags[q] and right_flags[q + 6]]
    shifts = [(q + 1) // 6 for q in right]
    maximum_shift = max(shifts, default=0)
    root_flags = odd_primes(isqrt(top + 3))
    primes = [int(2*j+1) for j in np.flatnonzero(root_flags) if j >= 2]
    size = (top - 4) // 6 + 1
    below = {}
    saturated = 0

    for first_k in range(0, size, block_size):
        end_k = min(size, first_k + block_size)
        first_j = max(0, first_k - maximum_shift)
        first_p = 6*first_j + 5
        length = end_k - first_j
        prime = np.ones(length, dtype=np.bool_)
        for d in primes:
            if d*d > first_p + 6*(length-1):
                break
            prime[offset(first_p, d, d*d)::d] = False
        # Count every prime power dividing p+2 by actual repeated division.
        # This does not use the native checker's table of prime quotients.
        omega = progression_omega(first_p + 2, length, primes)
        flags = prime & (omega <= 2)
        packed = np.packbits(flags, bitorder="little").tobytes()

        for begin in range(first_k, end_k, 2**16):
            stop = min(end_k, begin + 2**16)
            left_byte = max(0, (begin - first_j - maximum_shift) // 8)
            right_byte = (stop - first_j + 7) // 8
            left = int.from_bytes(packed[left_byte:right_byte], "little")
            origin = first_j + 8*left_byte
            mask = (1 << (stop-begin)) - 1
            one = two = three = 0
            for i, shift in enumerate(shifts):
                displacement = begin - origin - shift
                hits = (left >> displacement if displacement >= 0 else left << -displacement) & mask
                three |= two & hits
                two |= one & hits
                one |= hits
                if i % 16 == 15 and (mask ^ three).bit_count() <= 4:
                    break
            passed = three.bit_count()
            saturated += passed
            pending = mask ^ three
            while pending:
                bit = pending & -pending
                pending -= bit
                k = begin + bit.bit_length() - 1
                n = 6*k+4
                found = []
                for q, shift in zip(right, shifts):
                    if k < shift:
                        break
                    if flags[k-shift-first_j]:
                        found.append(q)
                        if len(found) == 3:
                            break
                # q = 1 (mod 6) forces p = 3. The other possible prime
                # residues q = 2,3 do not satisfy the right conditions.
                if len(found) < 3 and trial_chen(n-3) and trial_chen(n+3):
                    found.append(n-3)
                if len(found) == 3:
                    saturated += 1
                elif n <= limit:
                    exact = [q for q in range(n+1)
                             if trial_chen(q) and trial_chen(q+6) and trial_chen(n-q)]
                    if sorted(found) != exact:
                        raise ArithmeticError((n, found, exact))
                    below[n] = exact
                else:
                    raise ArithmeticError(f"finite seed pool insufficient at {n}")
        if (first_k // block_size) % 20 == 19:
            print(f"checked {end_k:,} of {size:,}", file=sys.stderr, flush=True)
    if saturated + len(below) != size:
        raise ArithmeticError("target partition does not add up")
    return dict(top=top, targets=size, cutoff=limit, seeds=len(right),
                at_least_three=saturated, below_three=below)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("top", type=int)
    parser.add_argument("--cutoff", type=int, default=600000)
    args = parser.parse_args()
    print(json.dumps(certify(args.top, args.cutoff), sort_keys=True))
