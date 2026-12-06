"""Find one witness for each quadratic representation pair at one hard target."""

import argparse
import json
from math import gcd, prod
from pathlib import Path
from itertools import islice

from sympy import factorint, isprime, primerange
from sympy.ntheory.modular import crt


SCALE = 8 * 10**18
SPLIT_0 = (13, 17, 29)
SPLIT_6 = (11, 19, 41)
INERT_0 = 23
INERT_6 = 31
GRADES = (0, 1, 2, 4, 8)
BLOCK = 65_536


def target():
    mark_primes = prod((*SPLIT_0, *SPLIT_6, INERT_0, INERT_6))
    base, step = map(int, crt([1050, mark_primes, 37 * 43], [16, 1, -2]))
    return base + ((7 * SCALE // 4 - base) // step) * step


def divisor(grade, split, inert):
    return inert if grade == 0 else prod(split[: grade.bit_length() - 1])


def witnesses(n, grade_0, grade_6):
    d0 = divisor(grade_0, SPLIT_0, INERT_0)
    d6 = divisor(grade_6, SPLIT_6, INERT_6)
    q0, step = map(int, crt([4200, d0, d6], [3797, 0, -6]))
    first = (5 * SCALE // 6 - q0) // step + 1
    last = (7 * SCALE // 8 - 6 - q0) // step
    coeffs = ((q0 // d0, step // d0), ((q0 + 6) // d6, step // d6),
              ((q0 + 8) // 5, step // 5), (q0 + 2, step),
              (n - q0, -step), (n - q0 + 2, -step))
    filters = []
    for ell in primerange(11, 1000):
        roots = set()
        for base, slope in coeffs:
            if slope % ell:
                roots.add(-base * pow(slope, -1, ell) % ell)
            elif not base % ell:
                raise ValueError((grade_0, grade_6, ell, base, slope))
        filters.extend((ell, root) for root in roots)
    for start in range(first, last + 1, BLOCK):
        length = min(BLOCK, last + 1 - start)
        mask = bytearray(b'\x01') * length
        for ell, root in filters:
            offset = (root - start) % ell
            count = (length - 1 - offset) // ell + 1
            mask[offset::ell] = b'\x00' * count
        offset = mask.find(1)
        while offset != -1:
            k = start + offset
            if all(isprime(base + slope * k) for base, slope in coeffs):
                yield q0 + step * k
            offset = mask.find(1, offset + 1)


def add_lucas(p, records):
    if p in records:
        return
    powers = [(int(r), int(e)) for r, e in sorted(factorint(p - 1).items())]
    for r, _ in powers:
        add_lucas(r, records)
    for base in range(2, p):
        if pow(base, p - 1, p) == 1 and all(
            gcd(pow(base, (p - 1) // r, p) - 1, p) == 1 for r, _ in powers
        ):
            records[p] = [base, powers]
            return
    raise ArithmeticError(p)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--certificate', type=Path)
    parser.add_argument('--unweighted-certificate', type=Path)
    args = parser.parse_args()
    n = target()
    print(f'X={SCALE}, n={n}', flush=True)
    assert 3 * SCALE // 2 < n <= 2 * SCALE and n % 1050 == 16
    grid = []
    stencil = (21, -64, 56, -14, 1)
    packed = []
    for i, left in enumerate(GRADES):
        row, packed_row = [], []
        for j, right in enumerate(GRADES):
            need = abs(stencil[i] * stencil[j]) if args.unweighted_certificate else 1
            points = list(islice(witnesses(n, left, right), need))
            if len(points) != need:
                raise ValueError(f'Found {len(points)} of {need} points for {left}, {right}')
            row.append(points[0])
            if args.unweighted_certificate:
                packed_row.append([points[0], *((b - a) // 4200
                                                for a, b in zip(points, points[1:]))])
                print(f'Grade {left},{right}: {need} points', flush=True)
        print(left, row, flush=True)
        grid.append(row)
        packed.append(packed_row)
    if args.unweighted_certificate:
        data = {'X': SCALE, 'n': n, 'wheel': 4200, 'q': packed}
        args.unweighted_certificate.write_text(json.dumps(data, separators=(',', ':')),
                                               encoding='utf-8')
    if args.certificate:
        records = {2: [1, []]}
        for p in (*SPLIT_0, *SPLIT_6, INERT_0, INERT_6, 5):
            add_lucas(p, records)
        for i, left in enumerate(GRADES):
            for j, right in enumerate(GRADES):
                q = grid[i][j]
                d0 = divisor(left, SPLIT_0, INERT_0)
                d6 = divisor(right, SPLIT_6, INERT_6)
                for p in (q // d0, (q + 6) // d6, (q + 8) // 5, q + 2,
                          n - q, n - q + 2):
                    add_lucas(p, records)
        certificate = {'X': SCALE, 'n': n, 'q': grid,
                       'primes': [[p, *records[p]] for p in sorted(records)]}
        args.certificate.write_text(json.dumps(certificate, separators=(',', ':')),
                                    encoding='utf-8')
