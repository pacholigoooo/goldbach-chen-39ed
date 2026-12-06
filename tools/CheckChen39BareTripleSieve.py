"""Exact wheel, pre-sieve and Richert support checks for the two prime triples."""

import argparse
from collections import defaultdict
from fractions import Fraction
from math import gcd, isqrt, prod


def segment(lo, hi, primes):
    values = bytearray([1]) * (hi - lo + 1)
    for p in primes:
        first = max(p*p, ((lo+p-1)//p)*p)
        if first <= hi:
            values[first-lo::p] = bytes((hi-first)//p+1)
    for i in range(lo, min(hi+1, 2)):
        values[i-lo] = 0
    return values


def factors(value, primes):
    result = []
    for p in primes:
        if p*p > value:
            break
        while value % p == 0:
            result.append(p)
            value //= p
    if value > 1:
        result.append(value)
    return result


def row(n):
    offset = 17 if n % 5 in (1, 3, 4) else 23
    for j in range(1, 35, 5):
        q = 30*j + offset
        m = q + (2 if offset == 17 else 8)
        if all(q % p and (q+6) % p and (6*j+5) % p and m % p
               and n % p != q % p and (n+2) % p != q % p for p in (5, 7)):
            return offset, j
    raise AssertionError(f"Missing wheel for {n}")


def reverse_masses(scale, offset, lo, hi, large, small_lo, small, base):
    """Keep both actual reverse prime forms, then factor the remaining integer."""
    total_twice = outer_twice = 0
    for q in range(lo+(offset-lo) % 30, hi+1, 30):
        j = (q-offset)//30
        kept_prime = q+6 if offset == 17 else q
        if not (large[kept_prime-lo] and small[6*j+5-small_lo]):
            continue
        m = q + (2 if offset == 17 else 8)
        fs = factors(m, base)
        if len(fs) != 3:
            continue
        r, s, u = fs
        if r**10 < scale or r**3 >= scale or s**3 < scale:
            continue
        weight_twice = 1 if s == u else 2
        total_twice += weight_twice
        if large[m-2-lo]:
            outer_twice += weight_twice
    return Fraction(total_twice, 2), Fraction(outer_twice, 2)


def main(scale=10**8):
    lo, hi = 5*scale//6+1, 7*scale//8
    root = isqrt(hi+8)
    base = []
    for n in range(2, root+1):
        if all(n % p for p in base if p*p <= n):
            base.append(n)
    large = segment(lo, hi+8, base)
    small_lo = (lo+2)//5
    small = segment(small_lo, (hi+8)//5, base)
    stocks = defaultdict(list)
    pooled = defaultdict(list)
    rough_positive = square = 0
    for offset in (17, 23):
        for q in range(lo+(offset-lo) % 30, hi+1, 30):
            j = (q-offset)//30
            r = 6*j+5
            if not (large[q-lo] and large[q+6-lo] and small[r-small_lo]):
                continue
            m = q + (2 if offset == 17 else 8)
            f = factors(m, base)
            assert prod(f) == m and (q+8 if offset == 17 else q+2) == 5*r
            is_p2 = len(f) <= 2
            pooled[offset].append((q, m, is_p2))
            if j % 5 != 1:
                continue
            stocks[offset, j % 35].append((q, m, is_p2))
            if f[0]**22 < scale**3:
                continue
            if len(f) != len(set(f)):
                square += 1
                continue
            medium = [p for p in f if p**55 < scale**27]
            exponent = 27*len(medium)-26
            if exponent < 0 or scale**exponent < prod(medium)**55:
                assert is_p2
                rough_positive += 1
    if scale == 10**8:
        assert rough_positive == 187
    primes = (11, 13, 17)
    period = prod(primes)
    clean = [gcd(r*(r+2), period) == 1 for r in range(period)]
    for offset in (17, 23):
        banned = (0, -6, -8 if offset == 17 else -2)
        companion = -2 if offset == 17 else -8
        allowed = [q for q in range(period)
                   if all(q % p != r % p for r in (*banned, companion) for p in primes)]
        for n in range(period):
            expected = prod(p-len({r % p for r in (*banned, companion, n, n+2)}) for p in primes)
            assert sum(clean[(n-q) % period] for q in allowed) == expected
    selected = {row(n) for n in range(35)}
    minima = []
    for key in sorted(selected):
        triple = stocks[key]
        small_ok = [q for q, m, p2 in triple if gcd(m, period) == 1 and p2]
        counts = [sum(clean[(n-q) % period] for q in small_ok) for n in range(period)]
        assert sum(counts) == len(small_ok)*prod(p-2 for p in primes)
        minima.append(min(counts))
        print(f"q=30j+{key[0]}, j={key[1]} mod 35: {len(triple)} true triples, "
              f"{sum(p2 for _, _, p2 in triple)} with actual P2, "
              f"{len(small_ok)} P2 surviving three primes, minimum per target {min(counts)}")
    print(f"All 35 target rows; {len(selected)} selected right rows, "
          f"{2*period} complete CRT model counts, minimum physical small-sieve count {min(minima)}")
    wheel = (7, 11, 13)
    full_period = prod(wheel)
    left_clean = [gcd(n*(n+2), full_period) == 1 for n in range(full_period)]
    for offset in (17, 23):
        triple = pooled[offset]
        banned = (0, -6, -8 if offset == 17 else -2)
        companion = -2 if offset == 17 else -8
        allowed = [q for q in range(full_period)
                   if all(q % p != r % p for r in (*banned, companion) for p in wheel)]
        true_low = [q for q, m, p2 in triple if p2 and gcd(m, full_period) == 1]
        counts = []
        for n in range(full_period):
            roots = prod(p-len({r % p for r in (*banned, companion, n, n+2)}) for p in wheel)
            assert sum(left_clean[(n-q) % full_period] for q in allowed) == roots
            counts.append(sum(left_clean[(n-q) % full_period] for q in true_low))
        assert sum(counts) == len(true_low)*prod(p-2 for p in wheel)
        print(f"Full q={offset} mod 30: {len(triple)} prime triples, {sum(p2 for _, _, p2 in triple)} "
              f"actual terminal rights, minimum {min(counts)} after both left roots and m at 7,11,13")
        mass, outer = reverse_masses(scale, offset, lo, hi, large, small_lo, small, base)
        ratio = mass / len(triple) if triple else "undefined (empty forward set)"
        print(f"Reverse q={offset} mod 30: mass {mass}, bare triples {len(triple)}, "
              f"ratio {ratio}, mass with outer prime {outer}")
    print(f"Exact positive-weight tests on {rough_positive} actual rough squarefree companions; "
          f"{square} rough non-squarefree companions kept separate")
    print(f"Richert integer margin: {3**26*15**3*5**27 - 2**3*18**27}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scale", type=int, default=10**8)
    args = parser.parse_args()
    if args.scale < 1:
        parser.error("--scale must be positive")
    main(args.scale)
