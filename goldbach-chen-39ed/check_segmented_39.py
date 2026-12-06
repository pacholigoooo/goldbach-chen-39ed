"""Cover all n=6k+4 in a finite prefix by exact shared Chen witnesses."""

import argparse
import json
from math import isqrt

import numpy as np

from check_chen_window import chen_table, trial_factors


def odd_primes(limit):
    table = np.ones((limit + 1) // 2, dtype=np.bool_)
    if table.size:
        table[0] = False
    for p in range(3, isqrt(limit) + 1, 2):
        if table[p // 2]:
            table[p * p // 2::p] = False
    return table


def offset(first, divisor, lower=0):
    """First array offset with divisor | first+6*i and first+6*i >= lower."""
    start = max(0, (lower - first + 5) // 6)
    return start + (-(first + 6 * start) * pow(6, -1, divisor)) % divisor


def progression_omega(first, length, primes):
    """Count prime factors with multiplicity via repeated exact division."""
    last = first + 6 * (length - 1)
    rem = np.arange(first, last + 1, 6, dtype=np.uint32)
    counts = np.zeros(length, dtype=np.uint8)
    for d in primes:
        if d * d > last:
            break
        power = d
        while power <= last:
            start = offset(first, power)
            rem[start::power] //= d
            counts[start::power] += 1
            power *= d
    return counts + (rem > 1)


def left_flags(j0, j1, primes, prime_quotient, audit):
    first = 6 * j0 + 5
    length = j1 - j0 + 1
    last = first + 6 * (length - 1)
    prime = np.ones(length, dtype=np.bool_)
    factor = np.zeros(length, dtype=np.uint16)
    for d in primes:
        if d * d > last + 2:
            break
        prime[offset(first, d, d * d)::d] = False
        factor[offset(first + 2, d, d * d)::d] = d
    pos = np.flatnonzero(prime & (factor != 0))
    quotient = (first + 2 + 6 * pos) // factor[pos]
    prime[pos] = prime_quotient[quotient // 2]
    if audit:
        exact = ((progression_omega(first, length, primes) == 1) &
                 (progression_omega(first + 2, length, primes) <= 2))
        if not np.array_equal(prime, exact):
            raise ArithmeticError(f"Factorizations disagree at p={first+6*np.flatnonzero(prime != exact)[0]}")
    return prime


def left_block(j0, j1, primes, prime_quotient, audit):
    flags = left_flags(j0, j1, primes, prime_quotient, audit)
    return int.from_bytes(np.packbits(flags, bitorder="little").tobytes(), "little")


def trial_chen(p):
    return p >= 2 and len(trial_factors(p)) == 1 and len(trial_factors(p + 2)) <= 2


def certify(top, endpoint_limit, block, audit):
    if not 4 <= top <= 2**32 - 3 or block <= 0 or endpoint_limit < 5:
        raise ValueError("Expected 4 <= top <= 2**32-3, endpoint limit >= 5, and positive block size")
    endpoint_limit = min(top, endpoint_limit)
    chen = chen_table(endpoint_limit + 6)
    right = [q for q in range(2, endpoint_limit + 1) if chen[q] and chen[q + 6]]
    if audit:
        # A least prime divisor characterizes primality of t and of its quotient.
        from check_chen_window import check_factor_table
        check_factor_table(chen)
    base = odd_primes(isqrt(top + 2))
    primes = [int(2 * i + 1) for i in np.flatnonzero(base) if i >= 2]
    # p+2 is 1 modulo 6. Each composite p+2 has a divisor >=5.
    quotient_table = odd_primes((top + 2) // 5)
    targets = (top - 4) // 6 + 1
    largest_q = 0
    record = None
    for k0 in range(1, targets, block):
        k1 = min(targets, k0 + block) - 1
        j0 = max(0, k0 - (endpoint_limit + 1) // 6)
        left = left_block(j0, k1 - 1, primes, quotient_table, audit)
        missing = (1 << (k1 - k0 + 1)) - 1
        for q in right:
            if q % 6 == 5:
                # n=6k+4, p=6j+5, q=6s+5 imply k=j+s+1.
                shift = j0 + (q + 1) // 6 - k0
                hits = missing & (left << shift if shift >= 0 else left >> -shift)
            else:
                # Here p=3 is the only possibility. q=2,3 are never right endpoints.
                k = (q - 1) // 6
                hits = missing & (1 << (k - k0)) if k0 <= k <= k1 else 0
            if hits:
                if q > largest_q:
                    n = 6 * (k0 + (hits & -hits).bit_length() - 1) + 4
                    if not all(trial_chen(v) for v in (n - q, q, q + 6)):
                        raise ArithmeticError(f"Invalid shared witness for {n}")
                    largest_q, record = q, (n, n - q, q, q + 6)
                missing ^= hits
                if not missing:
                    break
        if missing:
            n = 6 * (k0 + (missing & -missing).bit_length() - 1) + 4
            raise ArithmeticError(f"No witness within the searched endpoint cutoff for n={n}")
    if any(trial_chen(q) and trial_chen(q + 6) and trial_chen(4 - q) for q in range(5)):
        raise ArithmeticError("n=4 unexpectedly has a representation")
    return dict(top=top, eligible=targets, covered=targets - 1, exceptions=[4],
                max_min_q=largest_q, record_n_p_q_qplus6=record, endpoint_limit=endpoint_limit,
                independent_factor_count=audit)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("top", type=int)
    parser.add_argument("--endpoint-limit", type=int, default=500000)
    parser.add_argument("--block", type=int, default=2**20)
    parser.add_argument("--audit", action="store_true")
    args = parser.parse_args()
    print(json.dumps(certify(args.top, args.endpoint_limit, args.block, args.audit)))
