"""Outward rational certificate for the genuine r*s boxes and their common sieve."""

from fractions import Fraction as Q
from math import comb, gcd, lcm

import CheckFees
from CheckFees import log_bounds
from CheckLeftChenSwitch import decreasing_integral, triple_kernel, triple_mass
from CheckRoughPrimeMobius import outward_decimal


R0, R1 = Q('.08'), Q('.10')
A, B, U, LEVEL = Q('.0968'), Q('.3296'), Q('.106'), Q('.499')
ALPHA = 4*U*(1-U)


def constants():
    original = CheckFees.A, CheckFees.D, CheckFees.THIRD
    try:
        CheckFees.A, CheckFees.D, CheckFees.THIRD = A, LEVEL, B
        f_lo, _ = CheckFees.forward_balance(8192)
    finally:
        CheckFees.A, CheckFees.D, CheckFees.THIRD = original
    forward = 2*f_lo/A
    _, all_high = triple_mass(B, 8192)
    _, one_low = decreasing_integral(lambda x: triple_kernel(x, B), A, B, 8192)
    reverse = all_high+one_low/2
    angle = ALPHA*log_bounds(U*(1-A)/(A*(1-U)))[1]/2-2*(U-A)
    debit = 2*(ALPHA*reverse+angle)
    assert ALPHA*forward/(1-R1)**2 < debit/(LEVEL-R0)**2
    lower = ALPHA*forward/(1-R1)-debit/(LEVEL-R1)
    total = (ALPHA*forward*log_bounds(R1*(1-R0)/(R0*(1-R1)))[0]
             -debit/LEVEL*log_bounds(R1*(LEVEL-R0)/(R0*(LEVEL-R1)))[1])
    # The Rosser level for the quotient is held fixed in each macro interval.
    macro_width = Q(1, 100000)
    freeze_loss = debit*macro_width/(LEVEL-R1)**2
    fixed_min = lower-freeze_loss
    fixed_total = total-freeze_loss*log_bounds(R1/R0)[1]
    assert fixed_min > Q('.08755') and fixed_total > Q('.02090')
    assert fixed_min/(2+ALPHA) > Q('.03680') and fixed_total/(2+ALPHA) > Q('.00878')
    assert (fixed_total-Q('.0200'))/(1+ALPHA) > Q('.00065')
    assert (fixed_min-Q('.0800'))/(1+ALPHA) > Q('.00547')
    assert Q('.08755')-Q('.04')-Q('1.01')*Q('.020') > 0
    assert Q('.020')/(2+ALPHA) > Q('.0084')
    small = 4*log_bounds(Q(23, 18))[1]/LEVEL
    assert small < Q('1.965')
    for label, n, hi in (
            ('forward F lower', forward, False), ('reverse J upper', reverse, True),
            ('angle E upper', angle, True), ('limiting per-box lower', lower, False),
            ('limiting whole-band lower', total, False), ('macro freeze loss upper', freeze_loss, True),
            ('certified per-box lower', fixed_min, False), ('certified whole-band lower', fixed_total, False),
            ('box dichotomy lower', fixed_min/(2+ALPHA), False),
            ('whole-band dichotomy lower', fixed_total/(2+ALPHA), False),
            ('subpower small-factor price upper', small, True)):
        print(label, outward_decimal(n, hi, 13))


def phi(n):
    return sum(gcd(i, n) == 1 for i in range(n))


def unit_mass(q, d):
    # Mass in each physical i mod q with d|5w-2 for a prime-product mother w.
    period = lcm(q, d)
    counts = [0]*q
    for i in range(period):
        w = 11+30*i
        if (5*w-2) % d == 0 and gcd(w, 30*period) == 1:
            counts[i % q] += 1
    scale = phi(30)*phi(period)
    return [Q(c, scale) for c in counts]


def pointwise_checks():
    for i in range(1, 501):
        y = Q(i, 1000)
        if y < A:
            continue
        g = 2*y*(1-y)
        chen = Q(1, 2) if y < B else 1
        debit = max(Q(0), ALPHA/2-g) if y <= U else 0
        assert g >= ALPHA*chen-debit
    for n1 in range(9):
        for n2 in range(9):
            lower1, upper1 = [sum((-1)**j*comb(n1,j) for j in range(min(n1,k)+1)) for k in (3,4)]
            lower2, upper2 = [sum((-1)**j*comb(n2,j) for j in range(min(n2,k)+1)) for k in (3,4)]
            exact = int(n1 == n2 == 0)
            assert lower1*upper2+upper1*lower2-upper1*upper2 <= exact <= upper1*upper2
    total = 0
    for q in (1, 7, 11, 13):
        for d in (1, 7, 11, 13):
            base = unit_mass(q, d)
            for r in (37, 41, 43):
                assert unit_mass(q, d*r) == [m/(r-1) for m in base]
                total += q
    print('two-block indicators, pointwise angles and', total, 'exact residue masses verified')
    # The index of the product of two congruence kernels is the number of characters
    # that factor through both moduli. This includes imprimitive principal extensions.
    for n in range(1,31):
        for m in range(1,31):
            modulus = lcm(n,m)
            units = [i for i in range(modulus) if gcd(i,modulus) == 1]
            first = [i for i in units if (i-1) % n == 0]
            second = [i for i in units if (i-1) % m == 0]
            kernel = {a*b % modulus for a in first for b in second}
            assert len(units) == phi(gcd(n,m))*len(kernel)
    print('900 conductor multiplicities verified by direct enumeration of the finite groups')


if __name__ == '__main__':
    constants()
    pointwise_checks()
