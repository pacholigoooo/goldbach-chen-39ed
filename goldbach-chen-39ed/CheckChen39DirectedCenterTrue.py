"""Independently count genuine points on the hard wheel using four prime sieves."""

import argparse
from math import isqrt

import numpy as np
from sympy import isprime, primerange


def at_most_two(n, small_primes):
    for p in small_primes:
        if p**3 > n:
            return True
        if n % p == 0:
            return isprime(n // p)
    return True


def count(scale, percent=175):
    step = 1050
    n0 = scale * percent // 100
    target = n0 - (n0 - 16) % step
    left = 5 * scale // 6 + 1
    first = left + (647 - left) % step
    count_q = (7 * scale // 8 - first) // step + 1
    # q+8 already contains 5. Primality of its quotient handles 5 squared as well.
    starts = (first, first+6, target-first, (first+8)//5)
    strides = (step, step, -step, step//5)
    prime_limit = isqrt(2*scale+8) + 1
    assert min(starts) > prime_limit and target-7*scale//8 > prime_limit
    primes = tuple(map(int, primerange(2, prime_limit+1)))
    small = tuple(p for p in primes if p**3 <= 2*scale+8)
    exclusions = []
    for p in primes:
        roots = set()
        for a, d in zip(starts, strides):
            if d % p:
                roots.add(-a * pow(d, -1, p) % p)
            else:
                assert a % p
        if roots:
            exclusions.append((p, tuple(roots)))

    seen = true = 0
    chunk = 16_000_000
    for base in range(0, count_q, chunk):
        flags = np.ones(min(chunk,count_q-base), dtype=np.bool_)
        for p, roots in exclusions:
            for r in roots:
                flags[(r-base)%p::p] = False
        indices = np.flatnonzero(flags)
        seen += len(indices)
        for index in indices:
            q = first + (base+int(index))*step
            true += at_most_two(q+2,small) and at_most_two(target-q+2,small)
    return target, seen, true


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("scales", nargs="+", type=int)
    args = parser.parse_args()
    for x in args.scales:
        n, four, actual = count(x)
        print(f"X={x} n={n} four_prime={four} genuine={actual}", flush=True)
