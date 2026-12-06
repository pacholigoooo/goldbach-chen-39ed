"""Outward rational sieve coefficients at the single physical cutoff D_s=X^.20."""

from fractions import Fraction as Q
from itertools import combinations

from CheckFees import SCALE, ceil_scaled, floor_scaled, log_bounds
from CheckRoughPrimeMobius import outward_decimal


LEVEL = Q('.499')
ROUGH = Q('.10')
SMALL = Q('.00001')


def lower_rho_integral(first, last, cells=128):
    # The integrand decreases separately with the r and a angles.
    dx, dy = Q('.02')/cells, (last-first)/cells
    total = 0
    for i in range(1, cells+1):
        x = Q('.08')+i*dx
        for j in range(1, cells+1):
            y = first+j*dy
            d = LEVEL-x-y
            assert 2 < d/ROUGH < 4
            logarithm = log_bounds(d/ROUGH-1)[0]
            total += floor_scaled(2*logarithm/(d*x*(1-x)))
    return Q(total, SCALE)*dx*dy


def upper_rho_integral(last, cells=128):
    # For 3<s<4 the extra integral in sF(s)/(2 exp(gamma)) is <=(s-3)^2/4.
    dx, dy = Q('.02')/cells, (last-ROUGH)/cells
    total = 0
    for i in range(cells):
        x = Q('.08')+i*dx
        for j in range(cells):
            y = ROUGH+j*dy
            dmax = LEVEL-x-y
            dmin = dmax-dx-dy
            assert 1 < dmin/ROUGH <= dmax/ROUGH < 4
            extra = max(Q(0), dmax/ROUGH-3)**2/4
            total += ceil_scaled(2*(1+extra)/(dmin*x*(1-x)))
    return Q(total, SCALE)*dx*dy


def angular_factor(first, last):
    lo, hi = log_bounds((1-first)/(1-last))
    return last-first+lo, last-first+hi


def verify_support_and_signs():
    # Residual lower Rosser untested first prime; .001 of depth remains.
    assert Q('.10')+Q('.198')+2*ROUGH < LEVEL
    assert Q('.10')+Q('.20') < Q(1, 3)-Q('.001')
    assert 2*LEVEL+2*Q('.0002') < 1
    assert Q('.12')+1-Q('.08')-Q('.20') < 1
    # Exact complementary prime additions with a small squarefree cofactor.
    steps = [Q(1, 100), Q(1, 75), Q(1, 60), Q(1, 50), Q(1, 45)]
    for size in range(len(steps)+1):
        selected = steps[:size]
        constant = 1-sum(selected)
        value = sum((-1)**i*(constant+sum(t))**2
                    for i in range(size+1) for t in combinations(selected, i))
        if size == 0:
            assert value == 1
        elif size == 1:
            assert value == -(2*selected[0]-selected[0]**2)
        elif size == 2:
            assert value == 2*selected[0]*selected[1]
        else:
            assert value == 0
    # Full short-e complement, also on s with three or more distinct factors.
    for weights in [(11, 17), (11, 12, 69), (11, 14, 17, 50), (13, 14, 15, 16, 34)]:
        assert len(weights) >= 2 and min(weights)*2 > 20
        long_e = sum((-1)**k*sum(t) for k in range(len(weights)+1)
                     for t in combinations(weights, k) if sum(t) > 20)
        assert long_e == sum(a for a in weights if a <= 20)


def main():
    verify_support_and_signs()
    requested = lower_rho_integral(Q('.11'), Q('.16'))
    positive = lower_rho_integral(ROUGH, Q('.198'))
    upper = upper_rho_integral(Q('.20'))
    k_lo, k_hi = angular_factor(Q('.001'), Q('.12'))
    k_full = angular_factor(SMALL, Q('.12'))[1]
    tiny = 2*SMALL*(2/Q('.24'))*(2/Q('.60'))
    assert Q('.24')+Q('.60')+SMALL < Q('.85')
    assert requested > Q('.0488') and positive > Q('.0807')
    assert upper < Q('.1921')
    assert positive*k_lo > Q('.01984')
    assert positive-k_hi*upper > Q('.03348')
    assert positive-k_full*upper-tiny > Q('.0325')
    for label, value, upwards in (
        ('requested [0.11,0.16] lower', requested, False),
        ('prime-w full row lower', positive, False),
        ('all a through 0.20 upper', upper, True),
        ('single small cofactor angular upper from 0.001', k_hi, True),
        ('negative semiprime-w magnitude lower', positive*k_lo, False),
        ('negative semiprime-w magnitude upper', upper*k_hi, True),
        ('mixed lower with cofactor prime from 0.001', positive-k_hi*upper, False),
        ('remaining tiny cofactor cap', tiny, True),
        ('full large-prime-factor family signed lower', positive-k_full*upper-tiny, False),
    ):
        print(f'{label} = {outward_decimal(value, upwards)}')


if __name__ == '__main__':
    main()
