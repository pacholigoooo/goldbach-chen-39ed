"""Construct two physical points indistinguishable to all small Hecke moduli."""

import json
from itertools import count, islice
from math import gcd, lcm
from pathlib import Path

from sympy import isprime, primerange
from sympy.ntheory.modular import crt

from FindQuadraticGrid import add_lucas


def first_pattern(forms, first_index=0):
    roots = []
    for ell in primerange(2, 600):
        residues = set()
        for base, step in forms:
            if step % ell:
                residues.add(-base * pow(step, -1, ell) % ell)
            elif not base % ell:
                raise ValueError(('fixed zero residue', ell, base, step))
        roots.extend((ell, residue) for residue in residues)
    block = 65536
    for start in count(first_index, block):
        mask = bytearray([1]) * block
        for ell, residue in roots:
            offset = (residue - start) % ell
            length = (block - 1 - offset) // ell + 1
            mask[offset::ell] = bytes(length)
        offset = mask.find(1)
        while offset >= 0:
            k = start + offset
            if all(isprime(base + k * step) for base, step in forms):
                return k
            offset = mask.find(1, offset + 1)


def build():
    bound = 31
    modulus = lcm(*range(1, bound + 1))
    split = (k * modulus + 1 for k in count(1))
    a, b = islice((candidate for candidate in split if isprime(candidate)), 2)
    start, step = map(int, crt([4200, a, b], [3797, 0, -6]))
    forms = ((start // a, step // a), ((start + 6) // b, step // b),
             (start + 2, step), ((start + 8) // 5, step // 5))
    k = first_pattern(forms)
    false_q = start + k * step
    common_step = lcm(4200, 5 * modulus)
    genuine_forms = ((false_q, common_step), (false_q + 6, common_step),
                     (false_q + 2, common_step), ((false_q + 8) // 5, common_step // 5))
    j = first_pattern(genuine_forms, 1)
    true_q = false_q + j * common_step
    x = 7 * false_q // 6
    n0 = 2 * true_q + (16 - 2 * true_q) % 1050
    p, other = n0 - false_q, n0 - true_q
    n = n0 + 1050 * first_pattern(((p, 1050), (p + 2, 1050),
                                   (other, 1050), (other + 2, 1050)))
    assert x + x // 2 < n <= 2 * x and 5 * x < 6 * false_q and 8 * (true_q + 6) <= 7 * x
    primes = {a, b, false_q // a, (false_q + 6) // b, true_q, true_q + 6, 5}
    for q in (false_q, true_q):
        primes.update((q + 2, (q + 8) // 5, n - q, n - q + 2))
    records = {2: [1, []]}
    print(f'Candidates found. Checking Lucas certificates for {len(primes)} input primes.', flush=True)
    for prime in sorted(primes):
        add_lucas(prime, records)
    result = {'bound': bound, 'modulus': modulus, 'X': x, 'n': n, 'false_q': false_q,
              'true_q': true_q, 'a': a, 'b': b,
              'primes': [[p, *records[p]] for p in sorted(records)]}
    path = Path(__file__).with_name('HeckeSameColor.json')
    path.write_text(json.dumps(result, separators=(',', ':')), encoding='ascii')
    print('Saved', len(records), 'recursive Lucas entries.', flush=True)


if __name__ == '__main__':
    build()
