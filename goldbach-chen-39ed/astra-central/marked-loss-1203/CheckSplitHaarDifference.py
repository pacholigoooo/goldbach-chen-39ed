"""Certify the two signed Haar comparisons on the original finite hard rows."""

from fractions import Fraction as F
from functools import reduce
from itertools import combinations, product
from math import isqrt, prod
from operator import xor
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from CheckChen39CharacterSquareCorrection import (
    double_semiprime_mean, ideal_form, inverse_form, multiply_forms, powers,
)
from CheckFixedSplitCenters import sign, vector_rank
from CheckPhysicalJointLambda2 import factors, primes_up_to


def physical_fibre(x, n, wheel, arm, small):
    lo, hi = 5*x//6, 7*x//8
    for q in range(lo+1+(wheel-lo-1) % 1050, hi-5, 1050):
        t, p = q+6, n-q
        u, v = ((q+8)//5, q+2) if arm == 'A' else ((q+2)//5, q+8)
        if not (lo < 5*u-8 and 5*u-2 <= hi):
            continue
        groups = [factors(a, small) for a in (p, p+2, q, q+2, t, q+8)]
        vf = factors(v, small)
        if len(groups[0]) != 1 or len(groups[1]) > 2 or len(factors(u, small)) != 1:
            continue
        if len(vf) > 2 or (len(vf) == 2 and not (vf[0]**250 > x**23 and vf[0]**50000 < x**24999)):
            continue
        raw = [r for group in groups for r in group]
        if len(set(raw)) != len(raw):
            continue
        assert 5 not in groups[2] + groups[4] and factors(5*u, small) == [5, u]
        assert all(r**2000 > x**9 for r in groups[2]+groups[4])
        yield q, groups[2], groups[4]


def residual_pairs(q, primes, offset):
    one = ideal_form(q, 1, 0)
    products = [one]
    # A subset and its complement form one conjugate pair. Omit the last prime.
    orientation = one
    for index, r in enumerate(primes):
        prime_ideal = ideal_form(q, r, offset)
        orientation = multiply_forms(q, orientation, prime_ideal)
        if index+1 != len(primes):
            square = multiply_forms(q, prime_ideal, prime_ideal)
            products += [multiply_forms(q, v, square) for v in products]
    assert orientation == one and one not in products[1:]
    return products[1:]


def permutations(q, generators):
    one = ideal_form(q, 1, 0)
    elements, known = [one], {one}
    for g in generators:
        if g in known:
            continue
        previous = elements.copy()
        current = g
        while current not in known:
            elements.extend(multiply_forms(q, current, old) for old in previous)
            current = multiply_forms(q, current, g)
        known = set(elements)
        assert len(elements) == len(known)
    positions = {v: i for i, v in enumerate(elements)}
    moves = []
    for g in generators:
        forward = [positions[multiply_forms(q, v, g)] for v in elements]
        backward = [0]*len(elements)
        for i, j in enumerate(forward):
            backward[j] = i
        assert len(set(forward)) == len(elements)
        moves.append((forward, backward))
    return len(elements), moves


def haar_interval(t, length, moves, cutoff):
    value = [1] + [0]*(length-1)
    for forward, backward in moves:
        up, down = value, value
        for _ in range(cutoff):
            up = [up[i] for i in forward]
            down = [down[i] for i in backward]
            value = [t*v + a+b for v, a, b in zip(value, up, down)]
    pairs = len(moves)
    lower = F(value[0], (t**cutoff*(t*t-1))**pairs)
    total = F(1, (t-1)**(2*pairs))
    kept = 1 - F(2, (t+1)*t**cutoff)
    return lower, lower + total*(1-kept**pairs)


def outward(bounds, places=6):
    factor = 10**places
    a, b = bounds
    return (a.numerator*factor//a.denominator, -((-b.numerator*factor)//b.denominator))


def conditioned_weight(excess, j=1):
    x = F(1, 2**excess)
    return x**j*(1-2*x)*(1-4*x)/3


def check_field_table(qf, tf, signatures):
    bits = 12
    rows = [v % (1 << bits) for v in signatures]
    aggregate = [reduce(xor, rows[:len(qf)]), reduce(xor, rows[len(qf):])]
    base = [int(r % 4 == 3) for r in qf+tf]
    relative_all = relative_allowed = imaginary_all = 0
    for s in range(1 << bits):
        values = [(row & s).bit_count() % 2 for row in rows]
        relative_all += int(not any(values))
        relative_allowed += int(all((s & v).bit_count() % 2 == 0 for v in aggregate))
        imaginary_all += int(values == base)
    rho, sigma = vector_rank(rows), vector_rank(aggregate)
    assert F(relative_all, relative_allowed) == F(1, 2**(rho-sigma))
    if rho == len(rows):
        assert 4*imaginary_all == (1 << bits)*F(1, 2**(len(rows)-2))


def third_order_examples():
    small = primes_up_to(2300)
    examples = [(1375000, 2063056, 1177697, 647, 'A', 367, 1, 12463, 3),
                (298000, 447070, 254753, 653, 'B', 373, 149, 67199, 161)]
    for x, n, q, wheel, arm, r, f, trace, y in examples:
        assert any(row[0] == q for row in physical_fibre(x, n, wheel, arm, small))
        assert r**8 > x**3 and trace*trace+(4*q-1)*y*y == 4*r**3*f
        g = ideal_form(q, r, 2)
        g2 = multiply_forms(q, g, g)
        g3 = multiply_forms(q, g, g2)
        one = ideal_form(q, 1, 0)
        assert g2 != one and multiply_forms(q, g3, g3) == one
        assert (g3 == one) == (f == 1)
        df = factors(4*q-1, small)
        assert len(set(df)) == len(df)
        divisors = [prod(a) for k in range(len(df)+1) for a in combinations(df, k)]
        representatives = [z for z in divisors if ideal_form(q, z, (z-1)//2) == g3]
        assert min(representatives) == f
        if f > 1:
            assert f**6 > x
        print('third-order residual: X, n, q, origin order, least ramified norm', x, n, q, 3 if f == 1 else 6, f)


def bohr_bound():
    pi_upper, log_two_lower = F(22, 7), F(56, 81)
    costs = []
    for k in range(12):
        bits = (k+1)//2+4
        var = F(2**k*k*(k+1), 2)*(2*pi_upper/F(2**bits))**2
        costs.append(k*bits + var/log_two_lower)
    worst, pair = max((costs[k]+costs[l], (k, l)) for k, l in product(range(12), repeat=2) if k+l <= 19)
    assert worst < 190 and pair == (11, 8)
    print('Bohr exponent upper; maximizing omitted-prime dimensions', worst, pair)


def main():
    bohr_bound()
    third_order_examples()
    nested_coefficients = [F(2, 3)*(4*(i >= 1)-96*(i >= 2)+512*(i == 3))-1 for i in range(4)]
    assert nested_coefficients == [-1, F(5, 3), F(-187, 3), 279]
    assert (F(1, 15)-F(1, 30))/(279-F(1, 30)) == F(1, 8369)
    for j in (1, 2):
        assert conditioned_weight(0, j) == 1
        assert conditioned_weight(1, j) == conditioned_weight(2, j) == 0
        assert max(conditioned_weight(e, j) for e in range(3, 22)) == F(1, 8**(j+1))
    x = 10**7
    small = primes_up_to(isqrt(2*x+8))
    probes = [l for l in primes_up_to(1_100_000) if l > 10**6 and l % 4 == 1][:1024]
    assert len(probes) == 1024 and (probes[0], probes[-1]) == (1000033, 1027241)
    for n, wheel, arm in ((16500766, 647, 'A'), (16500760, 653, 'B')):
        totals = {k: [F(0), F(0)] for k in ('D4', 'D5', 'split', 'S2', 'S4')}
        shapes = {}
        for q, qf, tf in physical_fibre(x, n, wheel, arm, small):
            vectors = [sum((int(sign(r, l) == -1) << i) for i, l in enumerate(probes)) for r in qf+tf]
            assert all(r not in probes for r in qf+tf)
            assert vector_rank(vectors) == len(vectors)
            check_field_table(qf, tf, vectors)
            generators = residual_pairs(q, qf, 0) + residual_pairs(q, tf, 2)
            length, moves = permutations(q, generators)
            a, b = haar_interval(2, length, moves, 28)
            c, d = haar_interval(4, length, moves, 28)
            if q in (8338697, 8402753):
                first, second = (powers(q, g) for g in generators)
                lookup = {inverse_form(v): j for j, v in enumerate(second)}
                relations = [(i, lookup[v]) for i, v in enumerate(first) if v in lookup]
                sizes = len(first), len(second)
                assert a <= double_semiprime_mean(2, sizes, relations) <= b
                assert c <= double_semiprime_mean(4, sizes, relations) <= d
            d4 = (F(4*c-b, 3), F(4*d-a, 3))
            d5 = (F(5*c-b, 4), F(5*d-a, 4))
            if len(moves) == 1:
                z = F(1, 2**length)
                assert d5[0] <= -z/(6*(1-z*z)) <= d5[1]
            multiplier = conditioned_weight(len(vectors)-2)
            data = {'D4': d4, 'D5': d5, 'split': (multiplier*d4[0], multiplier*d4[1]), 'S2': (a,b), 'S4': (c,d)}
            for k, (lower, upper) in data.items():
                totals[k][0] += lower
                totals[k][1] += upper
            shape = tuple(sorted((len(qf), len(tf))))
            shapes[shape] = shapes.get(shape, 0)+1
        true = shapes.get((1,1), 0)
        masked = sum(shapes.values())
        assert (masked, true) == ((13, 0) if arm == 'A' else (12, 2))
        a, b = totals['D4']
        c, d = totals['split']
        assert d <= true and b < c and 64*(true-c) <= true-b
        assert (b < 0 if arm == 'A' else a > 0)
        print('n, wheel, populations', n, wheel, shapes)
        for k, value in totals.items():
            print(k, 'outward units of 10^-6', *outward(value))


if __name__ == '__main__':
    main()
