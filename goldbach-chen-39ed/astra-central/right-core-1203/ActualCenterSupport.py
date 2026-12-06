"""Find and certify finite, same-target examples on the original two arms."""

import argparse
import json
import sys
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / 'tools'))
from CheckChen39LeastComposite import certified_arithmetic


_, integer = certified_arithmetic()


@cache
def prime(number):
    assert number > 1 and integer(number).is_prime() == 1, number
    return number


def small_primes(bound):
    flags = bytearray(b'\x01') * (bound + 1)
    flags[:2] = b'\x00\x00'
    for p in range(2, isqrt(bound) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((bound - p*p) // p + 1)
    return [p for p in range(2, bound + 1) if flags[p]]


def lift(residue, modulus, new_residue, new_modulus):
    assert gcd(modulus, new_modulus) == 1
    multiple = (new_residue - residue) * pow(modulus, -1, new_modulus) % new_modulus
    return residue + modulus * multiple, modulus * new_modulus


def at_least(residue, modulus, lower):
    return lower + (residue - lower) % modulus


def wheel(target_class, mod7):
    if target_class in (4, 16, 28):
        return 647 if mod7 in (2, 4) else 347
    assert target_class in (10, 22)
    return 653 if mod7 in (1, 3) else 353


def search_forms(forms, last, block=2_000_000):
    """The presieve locates candidates. Every emitted prime is proved separately."""
    roots = []
    for ell in small_primes(12000):
        forbidden = set()
        for value, step in forms:
            if step % ell:
                forbidden.add(-value * pow(step, -1, ell) % ell)
            else:
                assert value % ell, (ell, value, step)
        assert len(forbidden) < ell, ell
        roots.extend((ell, residue) for residue in forbidden)
    for start in range(0, last + 1, block):
        length = min(block, last + 1 - start)
        flags = bytearray(b'\x01') * length
        for ell, residue in roots:
            first = (residue - start) % ell
            if first < length:
                flags[first::ell] = bytes((length - 1 - first) // ell + 1)
        i = flags.find(1)
        while i >= 0:
            k = start + i
            if all(integer(value + step*k).is_probable_prime() for value, step in forms):
                if all(integer(value + step*k).is_prime() == 1 for value, step in forms):
                    return k
            i = flags.find(1, i + 1)
    raise ArithmeticError('No certified tuple in the specified search window')


def tag_lists(orders):
    # Two short tags in order ten, one in order nine. Seven further factors
    # on each side lie strictly between X^.0245 and X^.0815 at X=10^170.
    moderate = [p for p in small_primes(1_001_000) if p > 1_000_000]
    out = []
    for side, order in enumerate(orders):
        if order == 1:
            out.append([])
            continue
        assert order in (9, 10, 11)
        low = ((103, 521, 997), (109, 547, 1009))[side][:order-8]
        out.append([*low, *moderate[7*side:7*(side+1)]])
    return out


def find_right(scale, qclass, orders):
    a_arm = qclass in (347, 647)
    u_offset, main_offset = (8, 2) if a_arm else (2, 8)
    tags = tag_lists(orders)
    residue, modulus = qclass, 1050
    for offset, factors in zip((0, 6), tags):
        for ell in factors:
            residue, modulus = lift(residue, modulus, -offset, prime(ell))
    start = at_least(residue, modulus, 85 * scale // 100)
    stop = (7 * scale // 8 - 8 - start) // modulus
    forms = [((start + offset) // prod(factors), modulus // prod(factors))
             for offset, factors in zip((0, 6), tags)]
    forms.extend([((start + u_offset) // 5, modulus // 5), (start + main_offset, modulus)])
    index = search_forms(forms, stop)
    q = start + index * modulus
    factors = [prefix + [(q + offset) // prod(prefix)] for offset, prefix in zip((0, 6), tags)]
    return {'q': q, 'factor_q': factors[0], 'factor_q6': factors[1]}


def find_target(scale, target_class, mod7, rights):
    residue, modulus = lift(target_class, 30, mod7, 7)
    start = at_least(residue, modulus, 177 * scale // 100)
    forms = [(start - right['q'] + offset, modulus) for right in rights for offset in (0, 2)]
    index = search_forms(forms, (2 * scale - start) // modulus)
    return start + modulus * index


def check(data):
    scale = data['X']
    assert scale == 10**170
    rows = set()
    for item in data['targets']:
        n, records = item['n'], item['rights']
        row = n % 30
        assert scale + scale // 2 < n <= 2*scale and row in (4, 10, 16, 22, 28)
        assert n not in rows
        rows.add(n)
        qclass = wheel(row, n % 7)
        profiles = []
        for right in records:
            q = right['q']
            assert q % 1050 == qclass
            u = (q + (8 if qclass in (347,647) else 2)) // 5
            v = q + (2 if qclass in (347,647) else 8)
            assert 5*scale//6 < 5*u-8 and 5*u-2 <= 7*scale//8
            assert 5*scale//6 < q < q+6 <= 7*scale//8
            assert u % 210 == (131 if qclass >= 600 else 71)
            p = n - q
            factors = [[prime(p)], [prime(p+2)], right['factor_q'], right['factor_q6'],
                       [prime(v)], [5,prime(u)]]
            for value, found in zip([p, p+2, q, q+6, v, 5*u], factors):
                assert sorted(set(found)) == found and prod(prime(t) for t in found) == value
            all_factors = [t for found in factors for t in found]
            assert len(all_factors) == len(set(all_factors))
            for found in factors[2:4]:
                assert found[0]**2000 > scale**13  # simultaneous c=.0065
                if len(found) in (9, 10, 11):
                    assert found[0]**125 <= scale**2 and found[0]**2000 > scale**13
                    if len(found) >= 10:
                        assert found[1]**2000 <= scale**49
                    count = sum(t**2000 <= scale**49 for t in found)
                    assert count == len(found)-8
            profiles.append(tuple(map(len, factors[2:4])))
        assert len(records) == len({rec['q'] for rec in records})
        assert (1,1) in profiles and any(min(pair) >= 9 for pair in profiles)
        print('n mod 30 =', row, 'n mod 7 =', n%7, 'q mod 1050 =', qclass,
              'physical center orders', profiles, flush=True)
    print('certified primes', prime.cache_info().currsize, 'distinct targets', len(rows))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path)
    parser.add_argument('--find', nargs=4, type=int, metavar=('N_MOD30','N_MOD7','ORD_Q','ORD_Q6'))
    args = parser.parse_args()
    data = json.loads(args.certificate.read_text(encoding='utf-8')) if args.certificate.exists() else {'X': 10**170, 'targets': []}
    if args.find:
        row, mod7, r, s = args.find
        qclass = wheel(row, mod7)
        stored = {tuple(map(len, (v['factor_q'], v['factor_q6']))):v
                  for item in data['targets'] for v in item['rights'] if v['q'] % 1050 == qclass}
        rights = []
        for orders in ((r,s), (1,1)):
            if orders not in stored:
                stored[orders] = find_right(data['X'], qclass, orders)
            rights.append(stored[orders])
            print('right ready', qclass, orders, flush=True)
        n = find_target(data['X'], row, mod7, rights)
        data['targets'].append({'n': n, 'rights': rights})
        check(data)
        args.certificate.write_text(json.dumps(data, indent=2)+'\n', encoding='utf-8')
    else:
        if not data['targets']:
            parser.error('The finite certificate must contain at least one target')
        check(data)
