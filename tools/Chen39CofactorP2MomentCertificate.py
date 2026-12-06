"""Outward rational sieve certificates for P2(t) with bounded Omega(v)."""
from fractions import Fraction as Q
from math import comb, factorial

from Chen39DHRLayeredCertificate import RHO_MESH, OUTPUT_SCALE, dickman_lower
from Chen39DHRSevenCertificate import ceil_div


LEVEL = Q(499, 1000)
TOP_T = Q(93, 1000)
TOP_V = Q(7, 2000)
MARK_V = Q(61, 500)
V_DEPTH = Q(63, 10)
CAP_V = 16
ORDER = 4
MESH = 4000
EULER_LO, EULER_HI = Q(17810, 10000), Q(17812, 10000)


def log_interval(x, terms=18):
    assert 1 <= x
    t = (x - 1) / (x + 1)
    lower = 2 * sum(t**(2*j+1) / (2*j+1) for j in range(terms))
    tail = 2 * t**(2*terms+1) / ((2*terms+1) * (1-t**2))
    return lower, lower + tail


def check_euler():
    """Verify the bracket on exp(gamma) from trimmed harmonic sums."""
    s = OUTPUT_SCALE
    n = 2**14
    log_lo, log_hi = log_interval(Q(2))
    glo = Q(sum(s // j for j in range(1, n+1)), s) - 14*log_hi - Q(1, n)
    ghi = Q(sum(ceil_div(s, j) for j in range(1, n+1)), s) - 14*log_lo

    def exp_interval(x):
        total = term = Q(1)
        for j in range(1, 19):
            term *= x / j
            total += term
        return total, total + term*x/19/(1-x/20)

    assert exp_interval(glo)[0] > EULER_LO
    assert exp_interval(ghi)[1] < EULER_HI


def linear_functions():
    """Grid enclosures for f_1 and F_1, initially divided by 2*exp(gamma)."""
    m, s = MESH, OUTPUT_SCALE
    top = 9 * m
    flo, fhi, Flo, Fhi = [[0] * (top+1) for _ in range(4)]
    alo = ahi = s
    blo = bhi = 0
    for i in range(1, top+1):
        if i > 3*m:
            # (x F(x))' = f(x-1).
            alo += flo[i-m-1] // m
            ahi += ceil_div(fhi[i-m], m)
        if i > 2*m:
            # (x f(x))' = F(x-1).
            blo += Flo[i-m] // m
            bhi += ceil_div(Fhi[i-m-1], m)
        Flo[i] = alo * m // i
        Fhi[i] = ceil_div(ahi * m, i)
        flo[i] = blo * m // i
        fhi[i] = ceil_div(bhi * m, i)
        assert Flo[i] <= Fhi[i] and flo[i] <= fhi[i]

    def lower_f(x):
        i = (x*m).__floor__()
        assert 1 <= i <= top
        return 2 * EULER_LO * Q(flo[i], s)

    def upper_F(x):
        # On the interval below 2, apply a depth-2 sieve at a reduced cutoff.
        if x <= 3:
            return 2 * EULER_HI / x
        i = (x*m).__floor__()
        assert 1 <= i <= top
        return 2 * EULER_HI * Q(Fhi[i], s)

    return lower_f, upper_F


def mixed_bounds(a, c):
    """Upper bounds from the distribution of a*Dickman+c*Dickman."""
    rho, prefix = dickman_lower()
    mesh, scale = RHO_MESH, OUTPUT_SCALE
    moments = [0] * len(rho)
    for i in range(1, len(rho)):
        moments[i] = moments[i-1] + (2*i-1)*rho[i]

    def bound(level):
        u = level / (2*a)
        if u <= 1:
            integrated = u
        else:
            i = (u*mesh).__floor__()
            assert i < len(rho)-1
            integrated = Q(prefix[i], mesh*scale) + (u-Q(i, mesh))*Q(rho[i+1], scale)
        candidates = []
        if integrated > c/a:
            candidates.append(EULER_HI / (integrated - c/a))
        if u <= 1:
            v = level / (2*c)
            if v <= 1:
                triangle = u*v/2
            else:
                i = min((v*mesh).__floor__(), len(rho)-1)
                # With the first Dickman coordinate <= 1 its density is constant.
                # Integrate rho_lower(x) * (u - (c/a)*x) on the second coordinate.
                triangle = u*Q(prefix[i], mesh*scale) - (c/a)*Q(moments[i], 2*mesh**2*scale)
                if i+1 < len(rho):
                    left, right = Q(i, mesh), min(v, Q(i+1, mesh))
                    triangle += Q(rho[i+1], scale) * (right-left) * (u-(c/a)*(left+right)/2)
            assert triangle > 0
            candidates.append(EULER_HI**2 / triangle)
        assert candidates
        return min(candidates)

    return bound


def ceiling_scaled(q, units=OUTPUT_SCALE):
    return ceil_div(q.numerator * units, q.denominator)


def marked_integral(bound, a, b, order, bins, cutoff=None):
    """An ordered box estimate divided by order!, with an optional product cap."""
    step = (b-a) / bins
    mass_scale = 10**9
    coeffs = [ceiling_scaled(step*(1-(a+i*step)/b)/(a+i*step), mass_scale)
              for i in range(bins)]
    # Exact convolution of the bin masses. Each coefficient is smaller than
    # the given power of their sum, hence no carries between bit blocks.
    bits = (sum(coeffs)**order).bit_length() + 1
    packed = sum(c << (bits*i) for i, c in enumerate(coeffs)) ** order
    mask = (1 << bits) - 1
    debit = 0
    for i in range(order*(bins-1)+1):
        weight = packed & mask
        packed >>= bits
        left = order*a + i*step
        if cutoff is not None and cutoff < left:
            continue
        corner = left + order*step
        if cutoff is not None:
            corner = min(corner, cutoff)
        debit += weight * ceiling_scaled(bound(LEVEL-corner))
    assert packed == 0
    return Q(debit, OUTPUT_SCALE * mass_scale**order * factorial(order))


def basic_budgets(a, c, v_depth):
    assert 0 < c < a < Q(1, 3) < LEVEL
    f, F = linear_functions()
    mixed = mixed_bounds(a, c)
    s_t = (LEVEL - v_depth*c) / a
    f_t, f_v = f(s_t), f(v_depth)
    F_t, F_v = F(s_t), F(v_depth)
    baseline = f_t*F_v + F_t*f_v - F_t*F_v

    choices_v = [Q(i, 4) for i in range(8, 37)]

    def upper(residual):
        vector = (F((residual-c*choice)/a)*F(choice)
                  for choice in choices_v if c*choice < residual)
        return min([mixed(residual), *vector])

    step = (Q(1, 3)-a) / 2048
    t_mark = switch_integral = 0
    for i in range(2048):
        lo = a + step*i
        hi = lo + step
        residual = LEVEL-hi
        t_mark += ceiling_scaled(step/lo*upper(residual)/2)
        _, log_upper = log_interval(2-3*lo)
        switch_integral += ceiling_scaled(step*log_upper/(lo*(1-lo)))
    t_debit = Q(t_mark, OUTPUT_SCALE)
    switch_debit = EULER_HI * a / (LEVEL-2*c) * Q(switch_integral, OUTPUT_SCALE)
    return baseline, t_debit, switch_debit, upper, mixed


def packed_threshold(reject, order, a, b):
    v_threshold = reject-1/b
    cap = 1-a/b
    full = v_threshold // cap
    rest = v_threshold-full*cap
    assert full >= order
    return comb(full, order)*cap**order + comb(full, order-1)*cap**(order-1)*rest


def check_sixteen():
    assert ORDER * MARK_V < LEVEL - 2*TOP_V
    baseline, t_debit, switch_debit, _, mixed = basic_budgets(TOP_T, TOP_V, V_DEPTH)
    threshold = packed_threshold(CAP_V+1, ORDER, TOP_V, MARK_V)
    v_debit = marked_integral(mixed, TOP_V, MARK_V, ORDER, bins=1185) / threshold

    margin = baseline - t_debit - switch_debit - v_debit
    assert baseline > Q(998, 1000)
    assert t_debit < Q(793, 1000)
    assert switch_debit < Q(181, 1000)
    assert v_debit < Q(18, 1000)
    assert margin > Q(7, 1000)

    print("baseline lower, t-mark, switched triple and v-moment upper:",
          *(float(x) for x in (baseline, t_debit, switch_debit, v_debit)))
    print("normalized P2, P16 margin >", float(margin))


def check_thirteen():
    a, c, b, cutoff = Q(91, 1000), Q(7, 2000), Q(28, 125), Q(493, 1000)
    order, reject = 5, 14
    assert 2*order <= reject and cutoff < LEVEL
    assert 2*cutoff + (reject-2*order)*c == 1
    baseline, t_debit, switch_debit, upper, _ = basic_budgets(a, c, Q(32, 5))
    total = packed_threshold(reject, order, c, b)
    # The discarded supports form an intersecting family on 14 labels.
    discarded = comb(reject-1, order-1) * (1-cutoff/(order*b))**order
    threshold = total - discarded
    assert threshold > 157
    v_debit = marked_integral(upper, c, b, order, bins=4410, cutoff=cutoff) / threshold
    margin = baseline - t_debit - switch_debit - v_debit
    assert baseline > Q(99882, 100000)
    assert t_debit < Q(79145, 100000)
    assert switch_debit < Q(18039, 100000)
    assert v_debit < Q(22532, 1000000)
    assert margin > Q(445, 100000)
    sum_lower, max_weight = Q(reject) - 1/b, 1-c/b
    factorial_lower = Q(1, factorial(order))
    for i in range(order):
        factorial_lower *= sum_lower - i*max_weight
    assert factorial_lower - discarded > 150
    checked_margin = baseline - t_debit - switch_debit - v_debit * threshold / 150
    assert checked_margin > Q(338, 100000)
    print("baseline lower, t-mark, switched triple and truncated v-moment upper:",
          *(float(x) for x in (baseline, t_debit, switch_debit, v_debit)))
    print("normalized P2, P13 margin >", float(margin))
    print("normalized margin with discrete denominator 150 >", float(checked_margin))


if __name__ == "__main__":
    check_euler()
    check_sixteen()
    check_thirteen()
