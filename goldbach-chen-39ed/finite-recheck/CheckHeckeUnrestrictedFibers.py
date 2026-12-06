"""Check the individual branches in the fixed Hurwitz defect and prime modulus bounds."""

from collections import Counter
from functools import cache
from fractions import Fraction
from math import gcd, prod

from CheckHeckeSquareGate import conductor_coefficient as coefficient, factor


@cache
def check_pure(b):
    factors = factor(b)
    assert b % 6 == 5 and all(r % 6 == 5 for r, _ in factors)
    k = (coefficient(b) - b) // 2
    assert k > 0 and coefficient(b) == b + 2 * k
    if len(factors) == 1 and factors[0][1] == 1:
        assert k == 1
        return 'regular'
    blocks = sorted(((r**e, r, e) for r, e in factors), reverse=True)
    divisors = [1]
    for power, _, _ in blocks:
        divisors += [d * power for d in divisors]
    for d in divisors:
        if b**2 <= d**5 <= b**3:
            z = b // d
            g = gcd(d, coefficient(d))
            modulus = coefficient(d) // g
            assert gcd(d, z) == 1 and (2 * k) % g == 0
            assert gcd(d // g, modulus) == 1
            assert (d * z + 2 * k) % coefficient(d) == 0
            assert ((d // g) * z + (2 * k) // g) % modulus == 0
            return 'balanced noncoprime' if g > 1 else 'balanced coprime'
    if blocks[0][0]**5 > b**3:
        power, r, e = blocks[0]
        v = b // power
        assert v**5 < b**2
        assert (coefficient(v) - v) * r**e + 2 * coefficient(v) * sum(
            r**j for j in range(e)) == 2 * k
        assert e >= 2 or coefficient(v) != v
        return 'large power' if e >= 2 else 'large prime'
    d1, r, e1 = blocks[0]
    d2, s, e2 = blocks[1]
    v = b // (d1 * d2)
    assert d1**5 < b**2 and (d1 * d2)**5 > b**3 and v**5 < b**2
    if max(e1, e2) > 1:
        if e1 == 1:
            d1, r, e1, d2, s, e2 = d2, s, e2, d1, r, e1
        assert r**5 < b
        w = v * d1
        assert (coefficient(w) - w) * s**e2 + 2 * coefficient(w) * sum(
            s**j for j in range(e2)) == 2 * k
        assert e2 >= 2 or coefficient(w) != w
        return 'two largest with repeated power'
    c = coefficient(v) - v
    assert c > 0 and v > 1
    assert (c * r + 2 * coefficient(v)) * (c * s + 2 * coefficient(v)) == (
        2 * k * c + 4 * v * coefficient(v))
    return 'bilinear determinant'


def check_modulus(m, ell, counts):
    passed = (coefficient(m) - m - 2) % ell == 0
    composite = factor(m) != ((m, 1),)
    if not composite:
        assert passed
        return
    for prime, exponent in factor(m):
        if exponent != 1:
            continue
        v = m // prime
        assert v > 1 and gcd(prime, v) == 1
        offset = 0 if prime % 3 == 1 else 2
        slope = (coefficient(v) - v) % ell
        constant = (2 - offset * coefficient(v)) % ell
        assert passed == ((slope * prime - constant) % ell == 0)
        if not passed:
            continue
        if slope:
            assert prime % ell == constant * pow(slope, -1, ell) % ell
            counts['single residue'] += 1
        else:
            assert offset == 2 and v % ell == coefficient(v) % ell == 1
            counts['degenerate unit residue'] += 1


def check_composite_modulus(m, modulus):
    passed = (coefficient(m) - m - 2) % modulus == 0
    for r, exponent in factor(m):
        if exponent != 1:
            continue
        v = m // r
        c = 0 if r % 3 == 1 else 2
        slope = coefficient(v) - v
        intercept = 2 - c * coefficient(v)
        assert passed == ((slope * r - intercept) % modulus == 0)
        if not passed:
            continue
        g = gcd(slope, modulus)
        assert intercept % g == 0
        if c == 0:
            assert 2 % g == 0
        else:
            assert (v - 1) % (g // gcd(g, 2)) == 0
        reduced = modulus // g
        if reduced != 1:
            assert gcd(slope // g, reduced) == 1
            assert r % reduced == (intercept // g) * pow(slope // g, -1, reduced) % reduced


def check_small_packet():
    first_false = {}
    for s in (5, 7, 11, 13, 17, 19, 23, 29, 31):
        for q in range(5, 5000, 6):
            centers = q, q + 6
            if any(sum(e for _, e in factor(m + 2)) > 2 for m in centers):
                continue
            truth = all(factor(m) == ((m, 1),) for m in centers)
            defects = tuple(coefficient(m) - m - 2 for m in centers)
            passes = all(x % s == 0 for x in defects)
            u = next(j for j in range(2, s) if pow(j, (s - 1) // 2, s) == s - 1)
            assert passes == ((defects[0]**2 - u * defects[1]**2) % s == 0)
            if passes and not truth:
                first_false[s] = q
                break
    assert first_false == {5: 125, 7: 719, 11: 659, 13: 389, 17: 269,
                           19: 1145, 23: 419, 29: 569, 31: 1865}
    assert all(factor(q) == ((q, 1),) for q in (5, 11, 17, 23, 29))
    margin = Fraction(1, 247) - Fraction(1, 744) - Fraction(1, 762)
    assert margin > 0
    print('First dual false on actual companions for each small prime:', first_false)
    print('Fixed-modulus positive margin on the short-window witness targets:', margin)


def main():
    families = Counter()
    moduli = Counter()
    first = {}
    unrestricted_false = []
    for m in range(5, 200_001, 6):
        a = prod(r**e for r, e in factor(m) if r % 3 == 1)
        b = m // a
        k = (coefficient(m) - m) // 2
        assert coefficient(m) == m + 2 * k and k == a * ((coefficient(b) - b) // 2)
        square_correction = prod((-r)**(e // 2) for r, e in factor(m) if r % 3 == 2)
        assert (k - a * square_correction) % 36 == 0
        family = check_pure(b)
        if family == 'regular':
            assert k == a and factor(b) == ((b, 1),)
        families[family] += 1
        first.setdefault(family, m)
        if coefficient(m) % (m + 2) == 0 and factor(m) != ((m, 1),):
            unrestricted_false.append(m)
        for ell in (5, 11, 31, 101):
            check_modulus(m, ell, moduli)
        if m <= 20_000:
            for modulus in (8, 9, 12, 25, 45, 72, 125):
                check_composite_modulus(m, modulus)
    assert check_pure((5**3) * 113 * 107) == 'two largest with repeated power'
    expected = {'regular', 'balanced coprime', 'balanced noncoprime', 'large prime',
                'large power', 'two largest with repeated power', 'bilinear determinant'}
    assert set(first) == expected and all(moduli.values()) and len(moduli) == 2
    print('All 33,333 eligible integers m <= 200,000.')
    for family in sorted(first):
        print(f'{family}: {families[family]} in interval; first checked m={first[family]}')
    print('modular prime-factor identities on falsely accepted composite inputs:', dict(moduli))
    print('unrestricted whole-divisibility false inputs in interval:', unrestricted_false)
    check_small_packet()


if __name__ == '__main__':
    main()
