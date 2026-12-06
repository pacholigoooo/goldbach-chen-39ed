"""Rational bounds for the physical B-row left Chen switching calculation."""

from fractions import Fraction as Q
from functools import lru_cache
from math import gcd, isqrt, log, prod

import CheckFees
from CheckCentralInterior import factors, prime_table
from CheckFees import SCALE, ceil_scaled, floor_scaled, log_bounds, show


LEVEL = Q(".499")
THIRD = Q(1, 3)


def decreasing_integral(fun, left, right, cells):
    if left >= right:
        return Q(0), Q(0)
    step = (right-left)/cells
    lower = upper = 0
    for j in range(cells+1):
        lo, hi = fun(left+j*step)
        if j:
            lower += floor_scaled(lo)
        if j < cells:
            upper += ceil_scaled(hi)
    return step*lower/SCALE, step*upper/SCALE


def triple_kernel(x, second=None):
    y = x if second is None else second
    lo, hi = log_bounds((1-x-y)/y)
    return lo/(x*(1-x)), hi/(x*(1-x))


@lru_cache(maxsize=24)
def triple_mass(a, cells):
    return decreasing_integral(triple_kernel, a, THIRD, cells)


def four_mass(a, outer=256, inner=256):
    def kernel(x):
        lo, hi = triple_mass(x/(1-x), inner)
        return lo/(x*(1-x)), hi/(x*(1-x))
    return decreasing_integral(kernel, a, Q(1, 4), outer)


def forward(a, b):
    s = LEVEL/a
    if s <= 4:
        assert 2 < s <= 4
        lo, hi = log_bounds((LEVEL-a)/a)
        debit_lo, debit_hi = log_bounds(b*(LEVEL-a)/(a*(LEVEL-b)))
        return (2*lo-debit_hi)/LEVEL, (2*hi-debit_lo)/LEVEL
    assert 4 < s <= 6 and b > LEVEL-3*a
    # The older checker exposes the three parameters as module constants.
    previous = CheckFees.A, CheckFees.D, CheckFees.THIRD
    try:
        CheckFees.A, CheckFees.D, CheckFees.THIRD = a, LEVEL, b
        lo, hi = CheckFees.forward_balance(2048)
    finally:
        CheckFees.A, CheckFees.D, CheckFees.THIRD = previous
    return 2*lo/a, 2*hi/a


def chen_row(a, b, certified):
    assert 0 < a < b < THIRD and a+3*b > 1
    f_lo, f_hi = forward(a, b)
    j0_lo, j0_hi = triple_mass(b, 2000)
    j1_lo, j1_hi = decreasing_integral(lambda x: triple_kernel(x, b),
                                       a, min(b, 1-2*b), 2000)
    c_lo = f_lo-(2*j0_hi+j1_hi)/LEVEL
    c_hi = f_hi-(2*j0_lo+j1_lo)/LEVEL
    show(f"P2 coefficient with a={a}, b={b}", c_lo, c_hi)
    assert certified < c_lo < c_hi
    return c_lo, c_hi


def fifth_power_row():
    a, residual = Q(1, 5), Q(".203")
    k4_lo, k4_hi = four_mass(a)
    k3_lo, k3_hi = triple_mass(a, 20000)
    r3_lo, r3_hi = triple_mass(residual, 20000)
    rough_lo, rough_hi = (2*t/LEVEL for t in log_bounds((LEVEL-a)/a))
    show("four-prime fee", 2*k4_lo/LEVEL, 2*k4_hi/LEVEL)
    log4_lo, log4_hi = log_bounds(Q(4))
    even_lo, even_hi = 2*(log4_lo+k4_lo), 2*(log4_hi+k4_hi)
    show("prime-free model mass at fifth-root roughness", even_lo, even_hi)
    assert rough_hi < even_lo < even_hi < 2/LEVEL
    show("P3 coefficient at the fifth root",
         rough_lo-2*k4_hi/LEVEL, rough_hi-2*k4_lo/LEVEL)
    reduced = rough_lo-2*(k4_hi+r3_hi)/LEVEL, rough_hi-2*(k4_lo+r3_lo)/LEVEL
    show("P2 or residual triple with least exponent < .203", *reduced)
    show("fraction of triple angular mass paid", r3_lo/k3_hi, r3_hi/k3_lo)
    assert 2*k4_hi/LEVEL < Q(".061")
    assert rough_lo-2*k4_hi/LEVEL > Q("1.55")
    assert reduced[0] > Q(".004")
    assert r3_lo/k3_hi > Q(".95")
    necessary = (rough_lo-2*k4_hi/LEVEL, rough_hi-2*k4_lo/LEVEL)
    show("sufficient full triple upper, in multiples of its angular mass",
         necessary[0]/k3_hi, necessary[1]/k3_lo)


def prime_shares(a, b, upper_min):
    # Natural common reference for semi-prime weight after removing r>=X^upper_min.
    small_jump = log_bounds(b*(1-a)/(a*(1-b)))
    balance = log_bounds(upper_min*(1-b)/(b*(1-upper_min)))
    m_lo, m_hi = small_jump[0]/2+balance[0], small_jump[1]/2+balance[1]
    f_lo, f_hi = 1/(1+m_hi), 1/(1+m_lo)
    show("prime share in the retained local reference", f_lo, f_hi)
    show("retained mass in the prime-free parity model", 2*m_lo, 2*m_hi)
    # W+ >= 11 W-/10 implies (W+ - W-)/(W+ + W-) >= 1/21.
    net_lo, net_hi = f_lo/21-Q(3, 200), f_hi/21-Q(3, 200)
    show("signed true-left sufficient coefficient per total retained mass", net_lo, net_hi)
    assert net_lo > Q(".00441986")


def finite_rows():
    x = 10**7
    d = isqrt(x)
    # The finite rough and central cutoffs test the exact inequalities and both signs.
    z, high, balanced, y_right = 13, 120, 900, 7
    assert z*high**3 > x
    table = prime_table(2*x+12)
    primes = [p for p in range(2, isqrt(2*x+12)+2) if table[p]]
    class_counts = [0, 0]
    squarefree_rows = prime_rows = switched = 0
    for n in (17500006, 17500036):
        assert n%30 == 16 and x+x//2 < n <= 2*x
        for v in range(5*x//6+1, 7*x//8+1):
            if (v+2)%5 or not table[(v+2)//5] or not table[v+6]:
                continue
            u = (v+2)//5
            w = (n-v+2)//5
            if n-v != 5*w-2 or min(w, u) <= 0 or not table[n-v]:
                continue
            assert x//2 < n-v <= x
            if gcd(u*w*(5*w-2)*v*(v+6)*(v+8), 210) != 1:
                continue
            vs = factors(v, primes)
            comp = factors(v+8, primes)
            if len(comp) > 2:
                continue
            plus = len(vs) == 3 and len(set(vs)) == 3 and y_right < vs[0] and vs[-1] <= d
            minus = (len(vs) == 2 and y_right < vs[0] <= d//y_right and vs[1] > d)
            if not (plus or minus):
                continue
            ws = factors(w, primes)
            if len(set(ws)) != len(ws) or ws[0] < z:
                continue
            j = sum(p < high for p in ws)
            score_twice = 2-j
            fee_twice = (2-j) if len(ws) == 3 and j < 2 else 0
            two_weight_twice = score_twice if len(ws) <= 2 else 0
            refund_twice = max(0, j-2) if len(ws) >= 3 else 0
            assert score_twice-fee_twice+refund_twice == two_weight_twice
            if len(ws) == 2:
                assert two_weight_twice in (1, 2)
            else:
                assert two_weight_twice == 2*int(len(ws) == 1)
            assert 2*int(len(ws) == 1) == two_weight_twice-(
                two_weight_twice if len(ws) == 2 else 0)
            retained_twice = 0 if len(ws) == 2 and ws[0] >= balanced else two_weight_twice
            liouville = -1 if len(ws) % 2 else 1
            assert retained_twice*(1-liouville) == 4*int(len(ws) == 1)
            signed_actual_weight = log(u)*(log(v) if plus else -log(vs[0]))
            assert signed_actual_weight != 0 and prod(vs) == v and prod(comp) == v+8
            class_counts[0 if plus else 1] += 1
            squarefree_rows += 1
            prime_rows += len(ws) == 1
            switched += fee_twice > 0
    assert min(class_counts) > 0 and prime_rows > 0
    print(f"physical finite rows: plus={class_counts[0]}, minus={class_counts[1]}, "
          f"squarefree and rough={squarefree_rows}, true left pairs={prime_rows}, "
          f"positive reverse charges={switched}")


if __name__ == "__main__":
    a, b, c = Q(".096"), Q(".302"), Q(".478")
    best = chen_row(a, b, Q(".36800"))
    chen_row(Q(".125"), Q(".292"), Q(".19841"))
    chen_row(Q(".150"), Q(".2835"), Q(".008"))
    balanced_lo, balanced_hi = (2*t/LEVEL for t in log_bounds((1-c)/c))
    show("whole balanced semiprime band fee", balanced_lo, balanced_hi)
    show("P2 coefficient after the whole balanced band", best[0]-balanced_hi, best[1]-balanced_lo)
    assert best[0]-balanced_hi > Q(".01507")
    prime_shares(a, b, c)
    fifth_power_row()
    finite_rows()
