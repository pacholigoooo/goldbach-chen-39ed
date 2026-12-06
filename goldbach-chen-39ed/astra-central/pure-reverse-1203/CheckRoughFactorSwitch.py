"""Rational sieve fees and three exact enumerations of the fixed-shift determinant."""

from fractions import Fraction as Q
from math import gcd, isqrt

from CheckFees import SCALE, ceil_scaled, floor_scaled, log_bounds, show, triple_integral
from CheckCentralInterior import (
    A, B, CHI, H0, H1, K0, K1, OLD_HIGH, S0, S1, THIRD, factors, prime_table,
)


HALF = Q(1, 2)
D = Q(".499499")


def angular_mass(left, right):
    return log_bounds(right*(1-left)/(left*(1-right)))


def marked_integral(left, right):
    """Integral dx/[x(1/2-x)^3]."""
    v, u = HALF-right, HALF-left
    delta = (1/HALF**2)*(1/v-1/u)+(1/(2*HALF))*(1/v**2-1/u**2)
    return tuple(z/HALF**3+delta for z in log_bounds(right*u/(left*v)))


def weighted_balance(b, k1=None):
    lo, hi = log_bounds((D-A)*(D-b)/(A*b))
    if k1 is not None:
        ml, mh = log_bounds(k1*(D-K0)/(K0*(D-k1)))
        lo, hi = lo-mh, hi-ml
    return A*lo/(2*D), A*hi/(2*D)


def decreasing_integral(left, right, function, steps=1024):
    step = (right-left)/steps
    total_low = total_high = 0
    for j in range(steps+1):
        lo, hi = function(left+j*step)
        if j:
            total_low += floor_scaled(lo)
        if j < steps:
            total_high += ceil_scaled(hi)
    return Q(total_low, SCALE)*step, Q(total_high, SCALE)*step


def high_tail(b):
    def density(h):
        return tuple(z/(h*(1-h)) for z in log_bounds((1-h-b)/b))
    return decreasing_integral(OLD_HIGH, 1-2*b, density, 8192)


def rectangle_upper(steps=16):
    dh, dk = (H1-H0)/steps, (S1-S0)/steps
    return sum(dh*dk/(h*k*(1-h-k-dh-dk))
               for h in (H0+i*dh for i in range(steps))
               for k in (S0+j*dk for j in range(steps)))


def check_costs():
    # The third root of the mixed upper sieve stops at X^.15, the radius tends to X^.25.
    x = 4*A
    correction = -3*(1-x)+Q(3, 2)*(1-x*x)-(1-x**3)/3
    qlo, qhi = log_bounds(1/x)
    c_lo, c_hi = 384/(1-qlo-correction), 384/(1-qhi-correction)
    assert Q("387.6799") < c_lo <= c_hi < Q("387.6800")
    show("mixed three-root coefficient", c_lo, c_hi)

    def old_slice(h):
        v = 1-h
        arg = (v-B)*K0*(v-K1)/(B*K1*(v-K0))
        return tuple(z/(h*v) for z in log_bounds(arg))

    hl, hr, jl, jr = map(Q, (".18", ".20", ".415", ".425"))
    jh = decreasing_integral(hl, hr, old_slice)
    kj = angular_mass(jl, jr)
    ih = marked_integral(hl, hr)
    switched = 48*kj[0]*ih[0], 48*kj[1]*ih[1]
    assert switched[1] < Q("6.972") and 384*jh[0] > Q("16.538")
    assert c_lo*kj[0] > Q("15.915")
    show("interior block, switched upper coefficient", *switched)
    show("same h interval, old triple-mother coefficient", 384*jh[0], 384*jh[1])
    show("same eta interval, semiprime-mother coefficient", c_lo*kj[0], c_hi*kj[1])

    tight = weighted_balance(B, K1)
    core = triple_integral(A, OLD_HIGH)
    total_model_upper = core[1]*(1-Q(".10419427"))*log_bounds(Q(3, 2))[1]
    broad_share = jh[0]*kj[0]/total_model_upper
    assert broad_share > Q(".01835")
    show("broad block product-angular share, lower bound", broad_share, broad_share)
    rect = rectangle_upper()
    full_fee = CHI*core[1]+384*rect
    needed = A*full_fee/(4*tight[0])
    assert needed < Q(".96576")
    show("unchanged tight-region density threshold upper bound", needed, needed)
    lo98 = tight[0]-A*full_fee/(4*Q(".98"))
    narrow = 48*angular_mass(Q(".427"), Q(".4273"))[1]*marked_integral(Q(".17"), Q(".1705"))[1]
    small_jh = decreasing_integral(Q(".17"), Q(".1705"), old_slice, 128)
    small_share = small_jh[0]*angular_mass(Q(".427"), Q(".4273"))[0]/total_model_upper
    assert small_share > Q(".0000166")
    show("small block product-angular share, lower bound", small_share, small_share)
    debit_narrow = A*narrow/(4*Q(".98"))
    assert narrow < Q(".004821") and lo98-debit_narrow > Q(".000036")
    show("small complete switched semiprime block, upper bound", narrow, narrow)
    show("margin after charging this block at density .98", lo98-debit_narrow, lo98-debit_narrow)

    alt_b, alt_k = Q(".33443"), Q(".34755")
    alt = weighted_balance(alt_b, alt_k)
    alt_fee = CHI*core[1]+384*(rect+high_tail(alt_b)[1])
    assert A*alt_fee/(4*alt[0]) < Q(".8982")
    alt_margin = alt[0]-A*alt_fee/(4*Q(".90"))
    assert alt_margin > Q(".000035")
    def jmin(k):
        h = min(OLD_HIGH, 1-2*k)
        return log_bounds(h*(1-k-A)/(A*(1-k-h)))[0]/(k*(1-k))
    removed = ((alt_b-THIRD)*jmin(alt_b)+(alt_k-K0)*jmin(alt_k)
               +(K0-alt_b)*(alt_k-K0)/((1-alt_b-K0)*K0*alt_k)
               +(H1-H0)*(S1-S0)/(H1*S1*(1-H0-S0)))
    assert removed/core[1] > Q(".07088")
    show("intermediate-region margin at density .90", alt_margin, alt_margin)
    show("intermediate-region angular fraction removed, lower bound", removed/core[1], removed/core[1])

    wide_b = Q(".33474")
    wide = weighted_balance(wide_b)
    wide_fee = CHI*core[1]+384*high_tail(wide_b)[1]
    wide_lambda = A*wide_fee/(4*wide[0])
    assert wide_lambda < Q(".7213")
    show("original complete-region density threshold upper bound", wide_lambda, wide_lambda)

    def inner(h):
        v, gap, k = 1-h, Q(".01"), Q(".35")
        arg = (v-gap)*(v-k)/((v+gap)*k)
        return tuple(z/(h*v) for z in log_bounds(arg))
    inner_mass = decreasing_integral(Q(".16"), Q(".26"), inner, 8192)
    eta = angular_mass(Q(".41"), Q(".47"))
    physical_benchmark = (inner_mass[0]-rect)*eta[0]
    assert physical_benchmark > Q(".03106")
    # Width .004 in eta for each (h,k), inside eta>=.41 and eta<=.47.
    model_far = physical_benchmark-inner_mass[1]*Q(".004")/(Q(".41")*Q(".59"))
    assert model_far > Q(".02895")
    lower_required = full_fee-4*Q(".90")*tight[0]/A
    signed_margin = tight[0]-A*(full_fee-Q(".027"))/(4*Q(".90"))
    assert lower_required < Q(".0267") and signed_margin > Q(".000015")
    show("local benchmark on specified interior, lower bound", physical_benchmark, physical_benchmark)
    show("local benchmark outside fixed .002 gap, lower bound", model_far, model_far)
    show("actual debit reduction required at density .90, upper bound", lower_required, lower_required)
    show("margin if true interior mass >= .027", signed_margin, signed_margin)


def check_exchange():
    x = 4734685
    lo, hi = 5*x//6, 7*x//8
    table = prime_table(hi+16)
    small = [p for p in range(2, isqrt(hi+16)+1) if table[p]]
    cutoff = 2
    while cutoff**5 <= x*x:
        cutoff += 1
    large = [p for p in range(cutoff, (hi+8)//cutoff+1) if table[p]]

    def above(p, e):
        return p**e.denominator >= x**e.numerator

    def in_range(p, left, right):
        return above(p, left) and not above(p, right)

    for shift, wheel, sign, n in ((2, 19, 1, 7102048), (8, 1, -1, 7102030)):
        def record(m, rho, sigma):
            if m % 30 != wheel:
                return None
            u = (m+6*sign)//5
            if not table[u] or not table[5*u-2]:
                return None
            q = m-shift
            assert lo < q <= hi and q+6 == (5*u-2 if sign==1 else m-2)
            if gcd((n-q)*(n-q+2), 7*11*13*17*19) != 1:
                return None
            f = factors(m, small)
            if len(f) != 3:
                return None
            r, s, t = f
            if not (above(r, A) and not above(r, OLD_HIGH) and above(s, B)):
                return None
            if in_range(s, K0, K1) or in_range(t, K0, K1):
                return None
            if in_range(r, H0, H1) and in_range(s, S0, S1):
                return None
            assert r*s*t-rho*sigma == 2 and rho <= sigma and rho**5 > x*x
            return (m, r, s, t, rho, sigma, 1 if s==t else 2)

        direct = set()
        left, right = lo+shift-2, hi+shift-2
        start = lo+shift+1
        for m in range(start+(wheel-start)%30, hi+shift+1, 30):
            f = factors(m-2, small)
            if len(f)==2 and f[0]>=cutoff:
                item = record(m, *f)
                if item is not None:
                    direct.add(item)

        for hold_small in (True, False):
            rebuilt = set()
            for p in large:
                begin, end = max(cutoff, left//p+1), right//p
                if hold_small:
                    begin = max(begin, p)
                else:
                    end = min(end, p)
                for other in range(begin, end+1):
                    if table[other]:
                        pair = (p, other) if hold_small else (other, p)
                        item = record(p*other+2, *pair)
                        if item is not None:
                            rebuilt.add(item)
            assert rebuilt == direct
        if sign > 0:
            assert any(m-shift == 3986027 for m, *_ in direct)
        else:
            assert (4041811, 31, 241, 541, 647, 6247, 2) in direct
            r, s, t, rho = 31, 241, 541, 647
            assert in_range(r, Q(".16"), Q(".26")) and above(s, Q(".35"))
            assert (r*s*s)**100 < x**99 and in_range(rho, Q(".41"), Q(".47"))
            assert rho**500 > x*t**500
        print(f"X={x} shift={shift} n={n} left_cut=19 determinant_records={sorted(direct)}")


if __name__ == "__main__":
    check_costs()
    check_exchange()
