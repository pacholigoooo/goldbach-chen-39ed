"""Outward rational bounds for the three-prime inverse sieve on the two 39ed rows."""

from fractions import Fraction as Q
from functools import lru_cache
from math import gcd, isqrt


SCALE = 10**16
A, D, THIRD = Q(1, 10), Q(499, 1000), Q(1, 3)
LOW, HIGH = Q(3, 20), Q(41, 125)


def ceildiv(n, d):
    return -(-n // d)


def floor_scaled(x):
    return x.numerator * SCALE // x.denominator


def ceil_scaled(x):
    return ceildiv(x.numerator * SCALE, x.denominator)


def twice_atanh(n, d):
    """Enclose 2 atanh(n/d) in units of 1/SCALE for 0 <= n/d <= 1/3."""
    assert 0 <= 3*n <= d
    if n == 0:
        return 0, 0
    lo, hi = n*SCALE//d, ceildiv(n*SCALE, d)
    square_lo, square_hi = lo*lo//SCALE, ceildiv(hi*hi, SCALE)
    power_lo, power_hi = lo, hi
    total_lo, total_hi = 0, 0
    for j in range(22):
        total_lo += 2*power_lo//(2*j+1)
        total_hi += ceildiv(2*power_hi, 2*j+1)
        power_lo = power_lo*square_lo//SCALE
        power_hi = ceildiv(power_hi*square_hi, SCALE)
    assert 18*SCALE < 8*45*3**45
    return total_lo, total_hi+1


LOG2_LO, LOG2_HI = twice_atanh(1, 3)


@lru_cache(maxsize=256)
def log_bounds(x):
    assert x > 0
    if x < 1:
        lo, hi = log_bounds(1/x)
        return -hi, -lo
    n, d = x.numerator, x.denominator
    k = 0
    while n >= 2*d:
        d *= 2
        k += 1
    lo, hi = twice_atanh(n-d, n+d)
    return Q(lo+k*LOG2_LO, SCALE), Q(hi+k*LOG2_HI, SCALE)


def triple_integral(start, stop, cells=2048):
    """Composite trapezoids with |(log(2-3h)/(h(1-h)))''| < 2800."""
    step = (stop-start)/cells
    total_lo, total_hi = 0, 0
    for j in range(cells+1):
        x = start+j*step
        lo, hi = log_bounds(2-3*x)
        factor = 1 if j in (0, cells) else 2
        total_lo += factor*floor_scaled(lo/(x*(1-x)))
        total_hi += factor*ceil_scaled(hi/(x*(1-x)))
    err = 2800*(stop-start)*step**2/12
    return Q(total_lo, 2*SCALE)*step-err, Q(total_hi, 2*SCALE)*step+err


def forward_balance(cells=4096):
    s, u = D/A, D/A-1
    step = (u-3)/cells
    sum_fl = sum_fu = sum_gl = sum_gu = 0
    for j in range(cells):
        l, r = 3+j*step, 3+(j+1)*step
        gl = log_bounds(l-2)[0]/(r-1)
        gu = log_bounds(r-2)[1]/(l-1)
        sum_fl += floor_scaled(gl*log_bounds(u/r)[0])
        sum_fu += ceil_scaled(gu*log_bounds(u/l)[1])
        sum_gl += floor_scaled(gl*log_bounds((D-A*r)*(D-A)/(A*A*r))[0])
        sum_gu += ceil_scaled(gu*log_bounds((D-A*l)*(D-A)/(A*A*l))[1])
    lf, uf = log_bounds(u)
    ld, ud = log_bounds(THIRD*(D-A)/(A*(D-THIRD)))
    fl = (lf + step*sum_fl/SCALE)/s
    fu = (uf + step*sum_fu/SCALE)/s
    gl = A/D*(ld + step*sum_gl/SCALE)
    gu = A/D*(ud + step*sum_gu/SCALE)
    return fl-gu/2, fu-gl/2


def show(name, lo, hi):
    """Print enclosing decimal endpoints with nine fractional digits."""
    precision = 10**9
    lower = lo.numerator*precision//lo.denominator
    upper = ceildiv(hi.numerator*precision, hi.denominator)
    def decimal(i):
        sign = '-' if i < 0 else ''
        whole, frac = divmod(abs(i), precision)
        return f'{sign}{whole}.{frac:09}'
    print(f'{name}: [{decimal(lower)}, {decimal(upper)}]')


def check_physical_rows():
    x = 10**6
    lo, hi = 5*x//6, 7*x//8
    primes = bytearray(b'\1')*(hi+11)
    primes[0:2] = b'\0\0'
    for p in range(2, isqrt(len(primes)-1)+1):
        if primes[p]:
            primes[p*p::p] = bytes(len(primes[p*p::p]))
    factors = [p for p in range(2, isqrt(hi+8)+1) if primes[p]]

    def factor(m):
        out = []
        for p in factors:
            if p*p > m:
                break
            while m % p == 0:
                out.append(p)
                m //= p
        if m > 1:
            out.append(m)
        return out

    for branch, shift, wheel, n in [('A',2,19,1500034), ('B',8,1,1500010)]:
        assert x+x//2 < n <= 2*x and n%6 == 4
        arg = 6 if branch == 'A' else -6
        assert sum(((wheel+30*j+arg)//5)%5 != 0 for j in range(5)) == 4
        direct, labelled = {}, {}
        for m in range(lo+shift+1, hi+shift+1):
            if m%30 != wheel:
                continue
            v = factor(m)
            if len(v)==3 and v[0]**10 >= x and v[0]**3 < x <= v[1]**3:
                direct[m] = 1 if v[1] == v[2] else 2
        for r in factors:
            if r**10 < x or r**3 >= x:
                continue
            for s in factors:
                if s**3 < x or r*s*s > hi+shift:
                    continue
                for t in range(max(s,(lo+shift)//(r*s)+1), (hi+shift)//(r*s)+1):
                    m = r*s*t
                    if m%30 == wheel and primes[t]:
                        labelled[m] = 1 if s==t else 2
        assert direct == labelled
        debit = [0,0,0]
        rough_central = 0
        for m, weight in direct.items():
            p2 = m+4 if branch=='A' else m-8
            p3 = (m+arg)//5
            p = n+shift-m
            if not (primes[p2] and primes[p3] and gcd(p*(p+2),7*11*13)==1):
                continue
            r = factor(m)[0]
            loc = 0 if r**20 < x**3 else 2 if r**125 >= x**41 else 1
            if primes[m-2]:
                debit[loc] += weight
            if loc==1 and factor(m-2)[0]**5 > x**2:
                rough_central += weight
        assert debit[1] <= rough_central
        print(f'{branch} X={x} n={n} w=13 twice_debit={debit} '
              f'twice_rough_central={rough_central}')


def main():
    budget = forward_balance()
    full, first, core, last = [
        triple_integral(lo, hi) for lo, hi in
        ((A, THIRD), (A, LOW), (LOW, HIGH), (HIGH, THIRD))
    ]
    small_log = log_bounds(LOW*(D-A)/(A*(D-LOW)))
    small_charge = tuple(A*x/(2*D) for x in small_log)
    threshold = (96*A*full[0]/budget[1], 96*A*full[1]/budget[0])
    two_mask_threshold = (16*A*full[0]/(Q(449,1000)*budget[1]),
                          16*A*full[1]/(Q(449,1000)*budget[0]))
    total_density, core_multiplier = Q(98,100), Q(143,100)
    margin = (budget[0]-small_charge[1]-A*(384*last[1]+core_multiplier*core[1])/(4*total_density),
              budget[1]-small_charge[0]-A*(384*last[0]+core_multiplier*core[0])/(4*total_density))
    width = Q(15, 10000)
    top = D-width-THIRD
    dual_log = log_bounds(top*(D-A)/(A*(D-top)))
    dual = tuple(A*x/(2*D*(1+width/A)) for x in dual_log)
    # The cylindrical density is dominated by the two one-label marginals
    # and by both available pointwise cover costs in this strip.
    assert A*(1+width/THIRD)*(1-D+width)/(4*width*(1+width/A)) < 96*A
    assert (1+width/THIRD) < 2*(1+width/A)
    assert 1-D-width > D
    assert log_bounds(Q(3,2))[1]+1 < core_multiplier
    for name, bound in (('B0', budget), ('J_full', full), ('J_low', first),
                        ('J_core', core), ('J_high', last), ('low_forward_half', small_charge),
                        ('full_density_threshold', threshold),
                        ('two_mask_density_threshold', two_mask_threshold),
                        ('margin_at_0.98_and_1.43', margin), ('strip_dual', dual)):
        show(name, *bound)
    assert Q('71.7') < threshold[0] <= threshold[1] < Q('71.8')
    assert Q('26.6') < two_mask_threshold[0] <= two_mask_threshold[1] < Q('26.7')
    assert (first[0]+last[0])/full[1] > Q(45,100)
    assert margin[0] > Q(7,100000)
    assert dual[0] > Q('0.06624') > Q('0.06572') > budget[1]
    # For u>=2 the Buchstab function is at most .58. On [2,3] use
    # log(x) <= .58*x-.42; its gap is smallest at x=50/29.
    assert log_bounds(Q(50,29))[1] < Q('0.58')
    remaining_rows = (
        (Q('.13'), HIGH, 5, Q(3), Q('.90'), Q('.00107')),
        (Q('.12'), HIGH, 6, Q('3.5'), Q('.90'), Q('.00271')),
        (Q('.11'), Q('.331'), 8, Q('4.65'), Q('.98'), Q('.00157')),
        (A, THIRD, 9, Q('5.25'), Q('.99'), Q('.00058')),
    )
    for left, right, depth, multiplier, density, certified_margin in remaining_rows:
        middle = triple_integral(left, right)
        tail = triple_integral(right, THIRD)
        log_fee = log_bounds(left*(D-A)/(A*(D-left)))
        fix = tuple(A*v/(2*D) for v in log_fee)
        low_margin = budget[0]-fix[1]-A*(384*tail[1]+multiplier*middle[1])/(4*density)
        high_margin = budget[1]-fix[0]-A*(384*tail[0]+multiplier*middle[0])/(4*density)
        assert Q('.58')*depth < multiplier and low_margin > certified_margin
        show(f'rough_X_to_1_over_{depth}_margin', low_margin, high_margin)
    check_physical_rows()


if __name__ == '__main__':
    main()
