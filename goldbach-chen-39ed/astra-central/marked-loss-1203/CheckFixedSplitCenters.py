"""Exact constants and finite original-window checks for fixed quadratic fields."""

from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import product
from math import factorial, isqrt, prod

from CheckPhysicalJointLambda2 import factors, primes_up_to


K = 1024
C = F(9, 2000)
ETA = F(1, 10**24)
XI = ETA / 100
BASE = F(".000237669962034680")
DEBIT = F(247, 10**23)


def decimal_string(value):
    with localcontext() as context:
        context.prec = 24
        return str(Decimal(value.numerator) / Decimal(value.denominator))


def price_check():
    simplex = sum(
        F(2**j-2, 20 * factorial(j) * factorial(j-2)) / C**j
        for j in range(2, 13)
    )
    assert simplex < 23 * 10**14
    assert sum(F(6**j, factorial(j)) for j in range(11)) > 1/C
    assert 1 / (1-F(6*K, 10**6)) < F(101, 100)
    # Splitting at the subset sum replaces the standalone simplex bound.
    central = ETA / (20*C*C)
    interior = 256 / (C*C * 2**K * XI**6)
    assert interior < F(704, 10**148)
    assert central + interior < DEBIT
    assert BASE / 2**42 - DEBIT > F(54, 10**18)
    diagonal = F(3, 4) * (BASE-DEBIT) / 2**21
    assert diagonal > F(84997, 10**15)
    bad_field = 2**65 * interior / (BASE-DEBIT)
    old_bad_field = 2**65 * interior / (BASE/2**42-DEBIT)
    assert bad_field < F(11, 10**123) and old_bad_field < F(481, 10**112)
    prime_field_cap = F(2**74) / (C*C*XI**6*(BASE-DEBIT))
    old_prime_field_cap = F(2**74) / (C*C*XI**6*(BASE/2**42-DEBIT))
    assert prime_field_cap < 4*10**186 and old_prime_field_cap < 2*10**199
    cross_error = 2**21 * DEBIT
    signed_error = (2**19+2**12+1) * DEBIT
    signed_lower = F(3, 4)*BASE - signed_error
    assert cross_error < F(519, 10**17) and signed_error < F(131, 10**17)
    assert signed_lower > F(".000178252471524")
    print('elementary coefficient, then convolution coefficient per eta',
          decimal_string(simplex), decimal_string(central/ETA))
    print('interior upper, then joint upper', decimal_string(interior), decimal_string(DEBIT))
    print('original coarse lower', decimal_string(BASE-DEBIT))
    print('old opposite-label coarse lower', decimal_string(BASE/2**42-DEBIT))
    print('positive signed diagonal lower', decimal_string(diagonal))
    print('bad fixed-field fractions per prescription',
          decimal_string(bad_field), decimal_string(old_bad_field))
    print('absolute bad-field caps for both prescriptions',
          decimal_string(prime_field_cap), decimal_string(old_prime_field_cap))
    print('two-center error, signed error, signed lower', decimal_string(cross_error),
          decimal_string(signed_error), decimal_string(signed_lower))


def sign(a, p):
    residue = pow(a % p, (p-1)//2, p)
    return -1 if residue == p-1 else residue


def check_local_sums():
    for p in primes_up_to(100):
        if p <= 7:
            continue
        for a, b in ((1, 0), (0, 1), (1, 1)):
            values = [sign((n**a)*((n+6)**b), p) for n in range(p)]
            assert sum(values) == (-1 if a and b else 0)
            assert max(values.count(-1), values.count(1)) <= (p-1)//2
    for a, b, c in product(range(4), repeat=3):
        if (a*c-b*b) % 4 != 1:
            continue
        odd_classes = {(a*x*x+2*b*x*y+c*y*y) % 4 for x, y in product(range(4), repeat=2)}
        assert len(odd_classes & {1, 3}) == 1


def vector_rank(columns):
    pivots = {}
    for value in columns:
        while value:
            index = value.bit_length()-1
            if index not in pivots:
                pivots[index] = value
                break
            value ^= pivots[index]
    return len(pivots)


def extremal(group):
    return ([1] if len(group) == 1 else [-1]+[1]*(len(group)-2)+[-1])


def divisor_coefficient(signs):
    return prod(1+v for v in signs)


def finite_moment(qf, tf):
    target = tuple(extremal(qf)+extremal(tf))
    count = 2**len(target)
    gate_total = 0
    form_total = 0
    gated_total = 0
    for signs in product((-1, 1), repeat=len(target)):
        u = divisor_coefficient(signs[:len(qf)])
        v = divisor_coefficient(signs[len(qf):])
        four_form = 2*u+2*v-u*v
        gate = (signs == target)
        form_total += four_form
        gate_total += gate
        gated_total += gate*four_form
    assert gate_total == 1 and form_total == 3*count
    assert gated_total == 4*int(min(len(qf), len(tf)) == 1)


def physical_examples(probes):
    x = 10**7
    n = 16500760
    lo, hi = 5*x//6, 7*x//8
    small = primes_up_to(isqrt(2*x+8))
    assert x+x//2 < n <= 2*x and n%30 == 10 and n%7 in (1, 3)
    by_q = {}
    for q in (8402753, 8443703, 8590703):
        p, t, u, v = n-q, q+6, (q+2)//5, q+8
        assert q%1050 == 653 and lo < 5*u-8 and 5*u-2 <= hi and lo < q < t <= hi
        groups = [factors(m, small) for m in (p, p+2, q, q+2, t, v)]
        assert len(groups[0]) == 1 and len(groups[1]) <= 2 and groups[3] == [5, u]
        assert len(groups[5]) <= 2
        assert len(groups[5]) == 1 or (groups[5][0]**250 > x**23 and
                                        groups[5][0]**50000 < x**24999)
        flat = [p0 for group in groups for p0 in group]
        assert len(flat) == len(set(flat))
        qf, tf = groups[2], groups[4]
        by_q[q] = (qf, tf)
        all_factors = qf+tf
        assert all(p0**2000 > x**9 for p0 in all_factors)
        assert max(len(qf), len(tf)) <= 5  # Empty short prefixes suffice.
        columns = [sum(int(sign(h, p0) < 0) << i for i, p0 in enumerate(all_factors))
                   for h in probes]
        assert vector_rank(columns) == len(all_factors)
        all_split = next(h for h in probes if all(sign(-h, p0) == 1 for p0 in all_factors))
        signal = extremal(qf)+extremal(tf)
        extremes = next(h for h in probes if [sign(-h, p0) for p0 in all_factors] == signal)
        finite_moment(qf, tf)
        print('original n, q, factor lists, split base, extremes base', n, q,
              qf, tf, all_split, extremes)
        if q == 8402753:
            assert all(p0%4 == 1 for p0 in qf) and min(len(qf), len(tf)) == 2
            pair = next((a, isqrt(q-a*a)) for a in range(1, isqrt(q)+1)
                        if isqrt(q-a*a)**2 == q-a*a)
            print('Gaussian double-composite, all six factorizations and two squares', groups, pair)
    for base, wanted in ((1010717, 'split'), (1000393, 'extremes')):
        assert base in probes
        for q in (8402753, 8443703):
            qf, tf = by_q[q]
            expected = [1]*len(qf+tf) if wanted == 'split' else extremal(qf)+extremal(tf)
            assert [sign(-base, prime) for prime in qf+tf] == expected
        print('same target, same field, true and false centers', base, wanted)


def finite_signed_fibers(probes):
    x = 10**7
    lo, hi = 5*x//6, 7*x//8
    small = primes_up_to(isqrt(2*x+8))
    for n, wheel, arm, expected in ((16500766, 647, 'A', 13), (16500760, 653, 'B', 12)):
        raw, opposed = [], []
        for q in range(lo+1+(wheel-lo-1)%1050, hi-5, 1050):
            u, v = ((q+8)//5, q+2) if arm == 'A' else ((q+2)//5, q+8)
            if not (lo < 5*u-8 and 5*u-2 <= hi):
                continue
            p, t = n-q, q+6
            groups = [factors(m, small) for m in (p, p+2, q, q+2, t, q+8)]
            vf = factors(v, small)
            if len(groups[0]) != 1 or len(groups[1]) > 2 or len(factors(u, small)) != 1:
                continue
            if len(vf) > 2 or (len(vf) == 2 and vf[0]**250 <= x**23):
                continue
            flat = [prime for group in groups for prime in group]
            if len(set(flat)) != len(flat):
                continue
            assert len(vf) == 1 or vf[0]**50000 < x**24999
            qf, tf = groups[2], groups[4]
            primes = qf+tf
            assert max(len(qf), len(tf)) <= 5 and all(prime**2000 > x**9 for prime in primes)
            # For this nonsquare q, every d <= sqrt(q) has log(q/d²) >= 1/q.
            assert 2*q*17*ETA < 1  # log(q)<17.
            assert all(prime not in probes for prime in primes)
            columns = [sum(int(sign(h, prime) < 0) << i for i, prime in enumerate(primes))
                       for h in probes]
            assert vector_rank(columns) == len(primes)
            row = (q, F(1, 2**len(primes)), min(len(qf), len(tf)) == 1)
            raw.append(row)
            if all([sign(h, prime) for prime in group] ==
                   [-1 if prime == group[index] else 1 for prime in group]
                   for group in (qf, tf) for h, index in ((577, -1), (673, 0))):
                opposed.append(row)
        assert len(raw) == expected
        for name, rows in (('full', raw), ('opposed', opposed)):
            total = sum(row[1] for row in rows)
            genuine = sum(row[1] for row in rows if row[2])
            centered = genuine - F(3, 4)*total
            print('finite whole fiber, T, Gamma, Gamma/T', n, name, len(rows),
                  total, centered, centered/total)
            if name == 'opposed':
                expected_rows = [8625347] if arm == 'A' else [8443703, 8590703]
                expected_ratio = -F(3, 4) if arm == 'A' else F(1, 20)
                assert [row[0] for row in rows] == expected_rows and centered/total == expected_ratio


def main():
    probes = [p for p in primes_up_to(1_100_000) if p > 10**6 and p%4 == 1][:K]
    assert len(probes) == K and probes[-1] < 1_100_000
    print('fixed probes, count and endpoints', K, probes[0], probes[-1])
    price_check()
    check_local_sums()
    physical_examples(probes)
    finite_signed_fibers(probes)


if __name__ == '__main__':
    main()
