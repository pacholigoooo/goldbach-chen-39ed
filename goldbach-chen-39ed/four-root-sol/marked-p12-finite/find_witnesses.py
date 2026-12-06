"""Find candidates for the same-target P12 comparison by a segmented sieve."""

import argparse
import json
import sys
from itertools import count
from math import isqrt
from pathlib import Path

import numpy as np


HERE = Path(__file__).resolve().parent
LOCAL_FLINT = HERE.parents[2] / "tools/audit39public/certified-primes-lib"
if LOCAL_FLINT.is_dir():
    sys.path.insert(0, str(LOCAL_FLINT))
from flint import ctx, fmpz


ctx.threads = 1
X = 2**228
WHEEL = 1050
WHEEL_RESIDUE = 647
SEARCH_PRIME_BOUND = 15_000
SEGMENT = 2**20


def small_primes(limit):
    sieve = bytearray(b"\1") * (limit + 1)
    sieve[:2] = b"\0\0"
    for prime in range(2, isqrt(limit) + 1):
        if sieve[prime]:
            first = prime**2
            sieve[first::prime] = bytes((limit - first) // prime + 1)
    return [prime for prime in range(2, limit + 1) if sieve[prime]]


def progression(near, conditions):
    residue, modulus = 0, 1
    for value, factor in conditions:
        adjust = (value - residue) * pow(modulus, -1, factor) % factor
        residue += modulus * adjust
        modulus *= factor
    return near + (residue - near) % modulus, modulus


def prime_forms(forms, search_limit):
    """Yield indices, reporting tentative primes only."""
    offsets = []
    for prime in small_primes(SEARCH_PRIME_BOUND):
        roots = set()
        for start, step in forms:
            if step % prime:
                roots.add(-start * pow(step, -1, prime) % prime)
            elif start % prime == 0:
                raise ValueError(f"constant nonprime form modulo {prime}")
        offsets.extend((prime, root) for root in roots)

    for bottom in range(0, search_limit, SEGMENT):
        flags = np.ones(min(SEGMENT, search_limit - bottom), dtype=np.bool_)
        for prime, root in offsets:
            flags[(root - bottom) % prime::prime] = False
        for offset in np.flatnonzero(flags):
            index = bottom + int(offset)
            if all(fmpz(start + step * index).is_probable_prime() for start, step in forms):
                yield index


def next_prime(start):
    return next(p for p in count(start | 1, 2) if fmpz(p).is_prime())


def right_candidates(false, tag, search_limit):
    near = 17 * X // 20
    congruences = [(WHEEL_RESIDUE, WHEEL), (-2, tag)]
    center_factor = 11 if false else 1
    if false:
        congruences.append((-6, center_factor))
    first, step = progression(near, congruences)
    forms = [
        (first, step),
        ((first + 8) // 5, step // 5),
        ((first + 6) // center_factor, step // center_factor),
        ((first + 2) // tag, step // tag),
    ]
    for index in prime_forms(forms, search_limit):
        q = first + step * index
        yield {
            "q": q,
            "u": (q + 8) // 5,
            "w_factors": [11, (q + 6) // 11] if false else [q + 6],
            "v_factors": [tag, (q + 2) // tag],
        }


def left_candidates(q_false, q_true, search_limit):
    near = 51 * X // 50
    start, step = progression(near, [(29, 30), (6, 7)])
    shift = q_false - q_true
    forms = [(start + delta, step) for delta in (0, 2, shift, shift + 2)]
    for index in prime_forms(forms, search_limit):
        yield start + step * index


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search-limit", type=int, default=2**27)
    parser.add_argument("--output", type=Path, default=HERE / "witnesses.json")
    args = parser.parse_args()
    tag = next_prime(2**22)
    false = next(right_candidates(True, tag, args.search_limit))
    print("false right", false, flush=True)
    true = next(right_candidates(False, tag, args.search_limit))
    print("true right", true, flush=True)
    p = next(left_candidates(false["q"], true["q"], args.search_limit))
    target = p + false["q"]
    for row in (false, true):
        row["p"] = target - row["q"]
    print("common target", target, flush=True)
    data = {"X": X, "n": target, "false": false, "true": true}
    args.output.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
