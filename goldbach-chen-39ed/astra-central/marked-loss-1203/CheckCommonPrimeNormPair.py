"""Check the rational exponents and both norm counts on the original five wheels."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt, prod

from CheckPhysicalJointLambda2 import factors, primes_up_to
from CheckSplitHaarDifference import physical_fibre


def exponents():
    c, theta, sigma = F(9, 2000), F(1, 250), F(99, 100000)
    slope, intercept = 2*sigma/theta, 2*sigma
    ends = (2*c, F(2), F(4))
    upper = tuple(max(f(a) for a in ends) for f in (
        lambda a: 2-a+slope*a+intercept,
        lambda a: 1+min(F(0), 2-a)+slope*a+intercept,
        lambda a: slope*a+intercept,
    ))
    assert upper == (F('1.997435'), F('1.99198'), F('1.98198'))
    assert max(upper) < 2-sigma and c > sigma and 2*sigma < theta < c
    assert 3*sigma/8 == F('0.00037125')
    assert sigma/16 == F('0.000061875')
    print('variance exponents', *(str(v) for v in upper), 'additional exception power', 3*sigma/8)


def wheel_for(n):
    if n % 30 in (4, 16, 28):
        return (647 if n % 7 in (2, 4) else 347), 'A'
    assert n % 30 in (10, 22)
    return (653 if n % 7 in (1, 3) else 353), 'B'


def lift(wheel):
    return next(q for q in range(wheel, 4200, 1050) if q % 8 == 5)


def symbol(a, p):
    value = pow(a % p, (p-1)//2, p)
    return -1 if value == p-1 else value


def odd_positive(m, coefficient):
    result = []
    for y in range(1, isqrt((m-1)//coefficient)+1, 2):
        square = m-coefficient*y*y
        x = isqrt(square)
        if x % 2 and x*x == square:
            result.append((x, y))
    return result


def directed(a, b):
    return F(a*b*(4-a-b-(a-b)**2), 2)


def mixed_kernel(qf, tf, h):
    plain = prod(1+symbol(p, h) for p in qf+tf)
    corrected = (prod(1+symbol(-4, p)*symbol(p, h) for p in qf)
                 * prod(1+symbol(-8, p)*symbol(p, h) for p in tf))
    return plain, corrected


def check_second_moment(fibres, probes):
    coefficients = Counter()
    used = {p for qf, tf in fibres for p in qf+tf}
    for qf, tf in fibres:
        expansion = {1: 1}
        for ps, disc in ((qf, -4), (tf, -8)):
            for p in ps:
                expansion.update({d*p: coeff*symbol(disc, p) for d, coeff in expansion.items()})
        del expansion[1]
        coefficients.update(expansion)
    squares = Counter()
    for d, first in coefficients.items():
        for e, second in coefficients.items():
            g = gcd(d, e)
            squares[(d//g)*(e//g)] += first*second
    for h in probes:
        if h in used:
            continue
        value = sum(mixed_kernel(qf, tf, h)[1] for qf, tf in fibres) - len(fibres)
        assert value*value == sum(coeff*symbol(m, h) for m, coeff in squares.items())


def check_rows():
    x = 10**7
    small = primes_up_to(isqrt(2*x+8))
    probes = [p for p in small if p % 8 == 1 and 200 <= p <= 2000]
    assert tuple(map(lift, (347, 647, 353, 653))) == (1397, 3797, 2453, 653)
    for a, b in product((0, *(1 << j for j in range(12))), repeat=2):
        assert directed(a, b) <= int(a == b == 1)
    for n in (15000016, 16500766, 16500760):
        assert x+x//2 < n <= 2*x and n % 6 == 4
        wheel, arm = wheel_for(n)
        rows = []
        fibres = []
        for q, qf, tf in physical_fibre(x, n, wheel, arm, small):
            if q % 4200 != lift(wheel):
                continue
            # On these finite rows the empty prefixes already meet the old rank limits.
            assert max(len(qf), len(tf)) <= 5
            a = len(odd_positive(q, 4))
            b = len(odd_positive(q+6, 2))
            assert 2*a == prod(1+symbol(-4, p) for p in qf)
            assert 2*b == prod(1+symbol(-8, p) for p in tf)
            twin = (len(qf), len(tf)) == (1, 1)
            assert (a*b) % 2 == twin and directed(a, b) <= twin
            for h in probes:
                if h in qf or h in tf:
                    continue
                plain, corrected = mixed_kernel(qf, tf, h)
                assert plain*corrected == (1 << (len(qf)+len(tf)))*int(a*b > 0)*plain
                reversed_pair = mixed_kernel(tf, qf, h)[1]
                assert corrected*reversed_pair == 0
            rows.append((q, a, b, twin, directed(a, b)))
            fibres.append((qf, tf))
        check_second_moment(fibres, probes)
        totals = (len(rows), sum(a*b > 0 for _, a, b, _, _ in rows),
                  sum(a*b for _, a, b, _, _ in rows), sum(row[4] for row in rows),
                  sum(row[3] for row in rows))
        expected = {15000016: (3, 3, 5, 1, 1), 16500766: (3, 1, 4, 0, 0),
                    16500760: (2, 0, 0, 0, 0)}
        assert totals == expected[n]
        print('n, wheel, points, AB>0, sum AB, directed, twin', n, lift(wheel), *totals)
        print('represented', [(q, a, b) for q, a, b, _, _ in rows if a*b])
        if n == 16500766:
            assert (8580197, 2, 2, False, F(0)) in rows
        if n == 15000016:
            assert (8346797, 1, 1, True, F(1)) in rows
    # Audit the complete multiplicative masks of the selected physical examples.
    for n, q in ((15000016, 8346797), (16500766, 8580197)):
        group = [factors(m, small) for m in (n-q, n-q+2, q, q+2, q+6, q+8)]
        flat = [p for fs in group for p in fs]
        assert len(flat) == len(set(flat))
        print('six factorizations', n, q, group)


if __name__ == '__main__':
    exponents()
    check_rows()
