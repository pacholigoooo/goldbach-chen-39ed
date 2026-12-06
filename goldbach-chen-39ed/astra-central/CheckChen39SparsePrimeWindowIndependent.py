"""Independent sorted-prime-product and bitset check of the finite original windows."""

from functools import cache
from math import gcd, isqrt

import numpy as np

from CheckChen39ActualSmallPrimeSupply import WHEEL, segmented_factor_rows, squarefree_factors


SCALE = 10**9
N_LO = 1_500_000_001
N_HI = 2_100_000_000


def trial_primes(limit):
    known = [2]
    for n in range(3, limit + 1, 2):
        for p in known:
            if p * p > n:
                known.append(n)
                break
            if n % p == 0:
                break
    return known


def packed_primes(limit, primes):
    """Bit j records whether 2*j+1 is prime."""
    nbits = (limit + 1) // 2
    table = np.zeros((nbits + 7) // 8, dtype=np.uint8)
    block = 1 << 19
    for start in range(0, nbits, block):
        size = min(block, nbits - start)
        lo = 2 * start + 1
        hi = lo + 2 * (size - 1)
        segment = np.ones(size, dtype=np.bool_)
        if start == 0:
            segment[0] = False
        for p in primes[1:]:
            if p * p > hi:
                break
            first = max(p * p, lo + (-lo) % p)
            if first % 2 == 0:
                first += p
            segment[(first - lo) // 2::p] = False
        packed = np.packbits(segment, bitorder="little")
        table[start // 8:start // 8 + len(packed)] = packed
    return table


def progression_hit(lo, r, inverse_r_mod_wheel):
    quotient = (lo + r - 1) // r
    quotient += (lo * inverse_r_mod_wheel - quotient) % WHEEL
    return (quotient * r - lo) // WHEEL


def left_products(base, size, prime_rows, table):
    assert gcd(base * (base + 2), WHEEL) == 1
    p_prime = np.ones(size, dtype=np.bool_)
    least = np.zeros(size, dtype=np.uint16)
    for r, inverse in prime_rows:
        p_prime[progression_hit(base, r, inverse)::r] = False
        least[progression_hit(base + 2, r, inverse)::r] = r
    selected = np.flatnonzero(p_prime & (least > 0))
    divisor = least[selected]
    other = (base + 2 + WHEEL * selected) // divisor
    assert np.all(other % 2) and np.all(divisor >= 11)
    other_prime = (table[other >> 4] >> ((other >> 1) & 7)) & 1
    p_prime[selected] = (other_prime != 0) & (divisor != other)
    return p_prime


@cache
def inverse_wheel(r):
    return pow(WHEEL, -1, r)


def wheel(n):
    choices = (347, 647) if n % 5 in {1, 4} else (11, 311)
    return choices[int(n % 7 in {2, 4})]


def main():
    hi_p = N_HI - 5 * SCALE // 6 + 2
    primes = trial_primes(isqrt(hi_p))
    table = packed_primes(hi_p // 11, primes)
    prime_rows = [(r, pow(r, -1, WHEEL)) for r in reversed(primes) if WHEEL % r]
    stocks = {}
    for b in (11, 311, 347, 647):
        entries = segmented_factor_rows(SCALE, b, primes)
        stocks[b] = [(q, [q, q + 6] + squarefree_factors(q + 2, primes) + squarefree_factors(q + 8, primes))
                     for q, _, good in entries if good]
    minimum = None
    total = missing = checksum = 0
    for a in range(4, WHEEL, 6):
        stock = stocks[wheel(a)]
        first = N_LO + (a - N_LO) % WHEEL
        length = 1 + (N_HI - first) // WHEEL
        base = first - stock[-1][0]
        size = length + (stock[-1][0] - stock[0][0]) // WHEEL
        left = left_products(base, size, prime_rows, table)
        remaining = (1 << length) - 1
        for q, tags in reversed(stock):
            if remaining == 0:
                break
            start = first - q
            offset = (start - base) // WHEEL
            good = left[offset:offset + length].copy()
            for r in tags:
                if WHEEL % r == 0:
                    continue
                inverse = inverse_wheel(r)
                good[-start * inverse % r::r] = False
                good[-(start + 2) * inverse % r::r] = False
            mask = int.from_bytes(np.packbits(good, bitorder="little").tobytes(), "little")
            hits = remaining & mask
            if hits:
                index = (hits & -hits).bit_length() - 1
                item = (q, first + WHEEL * index)
                minimum = item if minimum is None else min(minimum, item)
                checksum += q * hits.bit_count()
                remaining ^= hits
        missing += remaining.bit_count()
        total += length
    observed = (total, missing, minimum, checksum)
    expected = (100_000_000, 0, (843_231_197, 1_581_363_376), 87_414_150_854_048_750)
    print("sorted prime products; bitset coverage", observed)
    assert observed == expected


if __name__ == "__main__":
    main()
