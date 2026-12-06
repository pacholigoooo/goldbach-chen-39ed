"""Make and check a finite table transporting any detected pair to a prescribed row."""
from argparse import ArgumentParser
from math import gcd, isqrt
from pathlib import Path
import json


WHEEL = 1050
BASES = (11, 101)
FORCED_FIVE = (17, 137)
OFFSETS = (0, 4, 10, 11, 12, 20, 21, 23, 25, 33, 36, 37, 41, 51, 52,
           60, 62, 63, 65, 67, 71, 76, 77, 80, 84, 88, 89, 96, 97, 99,
           104, 106, 108, 109, 114, 119, 120, 135)
GAPS = sorted({b - a for a in OFFSETS for b in OFFSETS if a < b})
RESIDUES = sorted({c + 210 * j for c in BASES + FORCED_FIVE for j in range(5)
                   if (c + 210 * j + 8) % 25})


def primes_upto(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[:2] = b'\x00\x00'
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((limit - p*p) // p + 1)
    return [p for p, prime in enumerate(flags) if prime]


def omega(n, primes):
    count = 0
    for p in primes:
        if p * p > n:
            break
        while n % p == 0:
            n //= p
            count += 1
    return count + (n > 1)


def prime_pair_progression(c, steps, primes):
    flags = bytearray([1]) * steps
    for p in primes:
        if WHEEL % p == 0:
            assert c % p and (c + 6) % p
            continue
        inv = pow(WHEEL, -1, p)
        for shift in (0, 6):
            low = max(0, (p * p - c - shift + WHEEL - 1) // WHEEL)
            start = low + ((-c-shift) * inv - low) % p
            if start < steps:
                flags[start::p] = bytes((steps - 1 - start) // p + 1)
    return flags


def construct(steps):
    primes = primes_upto(isqrt(WHEEL * steps + 8) + 1)
    table = {}
    for c in RESIDUES:
        flags = prime_pair_progression(c, steps, primes)
        found, valid = {}, set()
        missing = set(GAPS)
        q = c
        for j, prime_pair in enumerate(flags):
            if not prime_pair:
                continue
            q = c + WHEEL * j
            if omega(q + 2, primes) > 2 or omega(q + 8, primes) > 2:
                continue
            new = [d for d in missing if j - d in valid]
            for d in new:
                found[str(d)] = q - WHEEL * d
            missing.difference_update(new)
            valid.add(j)
            if not missing:
                break
        print(c, 'coverage', len(found), '/', len(GAPS), 'last right', q, flush=True)
        if missing:
            raise ValueError(f'missing gaps in {c}: {sorted(missing)}')
        table[str(c)] = found
    return table


def verify(table):
    from check_38_shifts import factors

    assert set(table) == {str(c) for c in RESIDUES}
    largest = max(q + WHEEL * int(d) + 8 for row in table.values() for d, q in row.items())
    primes = primes_upto(isqrt(largest) + 1)
    checked = set()
    for c in RESIDUES:
        row = table[str(c)]
        assert set(row) == {str(d) for d in GAPS}
        for d in GAPS:
            q = row[str(d)]
            assert q > 7 and q % WHEEL == c
            checked.update((q, q + WHEEL*d))
    for q in checked:
        assert factors(q) == [q] and factors(q+6) == [q+6]
        assert len(factors(q+2)) <= 2 and len(factors(q+8)) <= 2
    for p in primes:
        if p > 76:
            break
        if p > 7:
            assert all((1+WHEEL*i) % p and (3+WHEEL*i) % p for i in OFFSETS)
    for b in range(4, 1050, 6):
        bases = FORCED_FIVE if b % 5 == 1 else BASES
        assert any(gcd(b - c, 210) == 1 and (b-c+2) % 7 for c in bases)
    print('verified cells', len(GAPS)*len(RESIDUES), 'distinct rights', len(checked),
          'largest right', largest-8)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('table', type=Path)
    parser.add_argument('--build', type=int, metavar='STEPS')
    args = parser.parse_args()
    if args.build:
        result = construct(args.build)
        verify(result)
        args.table.write_text(json.dumps(result, sort_keys=True, separators=(',', ':')) + '\n')
    else:
        verify(json.loads(args.table.read_text()))

