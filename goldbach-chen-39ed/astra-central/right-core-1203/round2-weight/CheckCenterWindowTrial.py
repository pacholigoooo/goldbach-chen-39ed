"""Independent direct audit of selected targets in the common right window."""

import argparse
from functools import cache
from math import isqrt


def is_prime32(n):
    """Deterministic strong Miller–Rabin for the values in the finite window."""
    assert n < 4_759_123_141
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    odd, twos = n - 1, 0
    while odd % 2 == 0:
        odd //= 2
        twos += 1
    for base in (2, 7, 61):
        if base % n == 0:
            continue
        x = pow(base, odd, n)
        if x in (1, n - 1):
            continue
        for _ in range(twos - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


@cache
def trial_primes(bound):
    # Only the divisor table is cached; the tested progression is streamed.
    flags = bytearray(b"\1") * (bound + 1)
    flags[0:2] = b"\0\0"
    for p in range(2, isqrt(bound) + 1):
        if flags[p]:
            for i in range(p * p, bound + 1, p):
                flags[i] = 0
    return tuple(i for i, flag in enumerate(flags) if flag)


def factor(n, primes):
    assert n >= 2 and primes[-1] ** 2 > n
    result = []
    for p in primes:
        if p * p > n:
            break
        while n % p == 0:
            result.append(p)
            n //= p
    if n > 1:
        result.append(n)
    return tuple(result)


def progressions(n):
    row, seventh = n % 30, n % 7
    if row in (4, 16, 28):
        return (647 if seventh in (2, 4) else 347), 8
    if row in (10, 22):
        return (653 if seventh in (1, 3) else 353), 2
    raise ValueError(f"target {n} is outside the original target classes")


def audit_target(n, x, through, trial_only=False):
    residue, fixed = progressions(n)
    left = 5 * through // 6 + 7
    right = 7 * x // 8 - 6
    start = left + (residue - left) % 1050
    primes = trial_primes(2 * isqrt(max(n, through) + 10) + 100)
    primality = (lambda v: factor(v, primes) == (v,)) if trial_only else is_prime32
    hits = []
    for q in range(start, right + 1, 1050):
        p, u = n - q, (q + fixed) // 5
        if not all(map(primality, (p, q, q + 6, u))):
            continue
        free = q + (10 - fixed)
        p_companion, q_companion = factor(p + 2, primes), factor(free, primes)
        if len(p_companion) > 2 or len(q_companion) > 2:
            continue
        pieces = ((p,), p_companion, (q,), (q + 6,), (5, u), q_companion)
        labels = tuple(v for piece in pieces for v in piece)
        if len(set(labels)) != len(labels):
            continue
        # Independently check each emitted prime by trial division even
        # when Miller–Rabin is only serving as the initial filter.
        assert all(factor(v, primes) == (v,) for v in labels)
        assert left <= q <= right and 5 * u == q + fixed
        hits.append((p, q, p_companion, q_companion, u))
    return hits


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="+", type=int)
    parser.add_argument("--x", type=int, default=2_000_000_000)
    parser.add_argument("--through", type=int, default=2_040_000_000)
    parser.add_argument("--halves", action="store_true")
    parser.add_argument("--trial-only", action="store_true")
    args = parser.parse_args()
    bounds = [(args.x, args.through)]
    if args.halves:
        middle = (args.x + args.through) // 2
        bounds.extend(((args.x, middle), (middle, args.through)))
    for n in args.n:
        for x, through in bounds:
            hits = audit_target(n, x, through, args.trial_only)
            print(n, x, through, "count", len(hits), "first witnesses", hits[:3],
                  flush=True)
