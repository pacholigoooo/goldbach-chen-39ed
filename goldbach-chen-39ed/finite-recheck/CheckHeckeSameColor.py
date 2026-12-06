"""Verify the common target and all small Hecke signatures using integer arithmetic."""

import json
from math import gcd, lcm, prod
from pathlib import Path


def check_lucas(records):
    proven = set()
    for prime, base, factors in records:
        assert prime not in proven
        if prime == 2:
            assert base == 1 and not factors
        else:
            assert 1 < base < prime and all(factor in proven and e > 0 for factor, e in factors)
            assert len({p for p, _ in factors}) == len(factors)
            assert prod(p**e for p, e in factors) == prime - 1
            assert pow(base, prime - 1, prime) == 1
            for p, _ in factors:
                assert gcd(pow(base, (prime - 1) // p, prime) - 1, prime) == 1
        proven.add(prime)
    return proven


def check():
    data = json.loads(Path(__file__).with_name('HeckeSameColor.json').read_text())
    proven = check_lucas(data['primes'])
    n, x = data['n'], data['X']
    q0, q1 = data['false_q'], data['true_q']
    a, b = data['a'], data['b']
    bound, modulus = data['bound'], data['modulus']
    assert bound == 31 and modulus == lcm(*range(1, bound + 1))
    assert q0 < q1 and n % 1050 == 16 and x + x // 2 < n <= 2 * x
    assert q0 % 4200 == q1 % 4200 == 3797 and (q1 - q0) % (5 * modulus) == 0
    assert a != b and a % modulus == b % modulus == 1
    assert q0 % a == (q0 + 6) % b == 0
    r, s = q0 // a, (q0 + 6) // b
    assert a % 6 == b % 6 == 1 and r % 6 == s % 6 == 5
    assert len({a, b, r, s}) == 4
    assert {a, b, r, s, q1, q1 + 6, 5} <= proven
    assert all(p**8 > x**3 for p in (a, b, r, s))
    signatures = []
    for q, first, second in ((q0, a * (r + 2), b * (s + 2)), (q1, q1 + 2, q1 + 8)):
        p = n - q
        assert 5 * x < 6 * q and 8 * (q + 6) <= 7 * x
        assert (q + 8) % 5 == 0 and {q + 2, (q + 8) // 5, p, p + 2} <= proven
        assert (first - q - 2) % (2 * modulus) == 0
        assert (second - q - 8) % (2 * modulus) == 0
        signatures.append((n, q, p, p + 2, q + 2, q + 8, (q + 8) // 5,
                           first, second, (first - q) // 2, (second - q - 6) // 2))
        if q == q0:
            assert first % (q + 2) != 0 and second % (q + 8) != 0
        else:
            assert first % (q + 2) == 0 and second % (q + 8) == 0
    assert all((left - right) % modulus == 0 for left, right in zip(*signatures))
    assert all(tuple(v % d for v in signatures[0]) == tuple(v % d for v in signatures[1])
               for d in range(1, bound + 1))
    print(f'{len(proven)} recursive Lucas prime certificates. Both points share all '
          f'{len(signatures[0])} residue coordinates modulo {modulus}, covering every d <= {bound}.')
    print('The first has two distinct-semiprime centers, each factor > X^(3/8); '
          'the second has two prime centers. All original companions and both left endpoints pass.')


if __name__ == '__main__':
    check()
