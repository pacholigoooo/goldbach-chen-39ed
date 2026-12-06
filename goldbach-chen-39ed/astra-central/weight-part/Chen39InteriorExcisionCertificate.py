"""Rational certificate for a lower cube-root mark cutoff and an interior excision."""

from fractions import Fraction as Q
from functools import cache
from math import comb, factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "tools"))
from Chen39CofactorP2MomentCertificate import (
    EULER_HI, EULER_LO, LEVEL as OLD_LEVEL, ceiling_scaled, check_euler,
    linear_functions, log_interval, marked_integral, packed_threshold,
)
from Chen39DHRLayeredCertificate import OUTPUT_SCALE
from Chen39TightDHR import dhr_envelopes
from Chen39PrimeQTwoCompanionsCertificate import LEVEL, main_budgets, mixed_upper


TIGHT_EULER_LO = Q(17810724175, 10**10)
TIGHT_EULER_HI = Q(17810724185, 10**10)


def integral_rectangles(function, begin, end, bins):
    step = (end-begin)/bins
    debit = 0
    for i in range(bins):
        lo = begin+i*step
        debit += ceiling_scaled(step*function(lo, lo+step))
    return Q(debit, OUTPUT_SCALE)


def concave_weighted_integral(numerator, derivative, begin, end, bins):
    """Integrate left tangents against dx/[x(1-x)] with outward logs."""
    def rectangle(lo, hi):
        h = log_interval(hi/lo, terms=4)
        k = log_interval((1-lo)/(1-hi), terms=4)
        first = h[1]+k[1]
        second = max(Q(0), (1-lo)*k[0]-lo*h[1])
        return (numerator(lo)*first+derivative(lo)*second)/(hi-lo)

    return integral_rectangles(rectangle, begin, end, bins)


def exp_series(x):
    assert 0 <= x < 12
    term = series = Q(1)
    for j in range(1, 33):
        term *= x/j
        series += term
    return series, series+term*(x/33)/(1-x/34)


@cache
def exp_upper(x):
    """An outward rational upper bound on exp(x)."""
    series, upper = exp_series(abs(x))
    return 1/series if x < 0 else upper


def check_tight_euler():
    n = 2**16
    units = 10**20
    harmonic_lo = Q(sum(units//j for j in range(1, n+1)), units)
    harmonic_hi = Q(sum((units+j-1)//j for j in range(1, n+1)), units)
    log_two_lo, log_two_hi = log_interval(Q(2), terms=24)
    gamma_lo = harmonic_lo-16*log_two_hi-Q(1, 2*n)
    gamma_hi = harmonic_hi-16*log_two_lo-Q(1, 2*(n+1))
    assert exp_series(gamma_lo)[0] > TIGHT_EULER_LO
    assert exp_series(gamma_hi)[1] < TIGHT_EULER_HI


def tight_models(a, c, depth, level, dhr_depth=None):
    """The same vector model with tighter Euler arithmetic and a second moment option."""
    f_old, F_old = linear_functions()
    selberg = mixed_upper(a, c)

    def lower_f(s):
        return f_old(s)*TIGHT_EULER_LO/EULER_LO

    def upper_F(s):
        return F_old(s)*TIGHT_EULER_HI/EULER_HI

    top_depth = (level-2*depth*c)/a
    lo_top, lo_small = lower_f(top_depth), lower_f(depth)
    hi_top, hi_small = upper_F(top_depth), upper_F(depth)
    baseline = lo_top*hi_small**2 + 2*hi_top*lo_small*hi_small - 2*hi_top*hi_small**2
    small_products = {}
    for i in range(16, 73):
        for j in range(16, i+1):
            total_depth = Q(i+j, 8)
            prod = upper_F(Q(i, 8))*upper_F(Q(j, 8))
            small_products[total_depth] = min(small_products.get(total_depth, prod), prod)

    dhr_upper = {}
    if dhr_depth is not None:
        mesh, units = 32000, 10**14
        _, F_hi, f_lo, _ = dhr_envelopes(mesh=mesh, scale=units, end=14)

        def lower_f2(s):
            return 8*TIGHT_EULER_LO**2*Q(f_lo[(s*mesh).__floor__()], units)

        def upper_F2(s):
            return 8*TIGHT_EULER_HI**2*Q(F_hi[(s*mesh).__floor__()], units)

        for small_depth in sorted({dhr_depth, *(Q(i, 8) for i in range(64, 97))}):
            dhr_top = (level-c*small_depth)/a
            if dhr_top > 2:
                paired = (lower_f(dhr_top)*upper_F2(small_depth)
                          + upper_F(dhr_top)*(lower_f2(small_depth)-upper_F2(small_depth)))
                baseline = max(baseline, paired)
        dhr_upper = {Q(i, 8): upper_F2(Q(i, 8)) for i in range(32, 113)}

    def upper(d):
        vector = (upper_F((d-c*s)/a)*prod for s, prod in small_products.items() if c*s < d)
        paired = (upper_F((d-c*s)/a)*prod for s, prod in dhr_upper.items() if c*s < d)
        bound = min([selberg(d)*TIGHT_EULER_HI/EULER_HI, *vector, *paired])
        u = d/(2*a)
        if 1 <= u <= 2:
            lo, hi = log_interval(u, terms=15)
            z = c/a
            integral = 2*u-u*hi-1
            denom = integral-2*z*(1-lo)-Q(5, 2)*z*z
            if denom > 0:
                bound = min(bound, TIGHT_EULER_HI/denom)
        return bound

    return baseline, upper


def choose_or_zero(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def packed_e(weight_sum, m, order):
    full = (weight_sum/m).__floor__()
    rest = weight_sum-full*m
    return (choose_or_zero(full, order)*m**order
            + choose_or_zero(full, order-1)*m**(order-1)*rest)


def retained_threshold(reject, order, c, b, cap, markov=False):
    """Weighted loss bound for capped groups using pair compression and EKR."""
    assert 3 <= order and 2*order <= reject
    m = 1-c/b
    mu = 1-cap/(order*b)
    assert 0 < mu < m
    precision = 10000 if markov else 100
    v0 = m*m/4
    total = packed_threshold(reject, order, c, b)
    # The remaining labels have the same maximum weight and sum at least S0−2M.
    weight_sum = reject-1/b
    remaining = packed_e(weight_sum-2*m, m, order-2)

    family_size = comb(reject-1, order-1)
    unit = mu**order
    simple_loss = family_size*unit

    def log_majorant(center):
        hessian = ((m-center)/center-log_interval(m/center)[1])/(m-center)**2
        strength = Q((precision*hessian).__floor__(), precision)
        assert strength > 0 and 1/center-strength*(m-2*center) > 0
        intercept = order*((mu-center)/center-strength*(m*mu-2*center*mu+center**2))
        return center**order, strength, intercept

    centers = [mu]
    if markov:
        centers.extend(x for x in (Q(1, 4), Q(7, 20), Q(9, 20), Q(11, 20)) if x < mu)
    majorants = [log_majorant(center) for center in centers]

    def incidence(v, majorant):
        multiplier, strength, intercept = majorant
        occupied = min(reject-1, (v/v0).__floor__())
        residue = v-occupied*v0
        loss = Q(0)
        slots = family_size
        for meet in range(min(occupied, order), -1, -1):
            for partial in (1, 0):
                n_sets = min(slots, comb(occupied, meet)
                             *choose_or_zero(reject-occupied-1, order-meet-partial))
                exponent = intercept+strength*(meet*v0+partial*residue)
                loss += n_sets*multiplier*exp_upper(exponent)
                slots -= n_sets
        assert slots == 0
        return loss

    def compensation(v):
        return remaining*max(0, v-v0)/2

    if markov:
        maximum_variance = m*weight_sum-weight_sum**2/reject
        overcap_sum = (cap-order*c)/b
        factors = []
        for j in range(1, min(order, (overcap_sum/m).__ceil__())+1):
            low = packed_e(overcap_sum, m, j)
            if low > 0:
                upper_rest = comb(reject-j, order-j)*min(m, weight_sum/(reject-j))**(order-j)
                factors.append((j, comb(reject, j)*upper_rest/(reject**j*low)))

        def losses(v):
            return (simple_loss-compensation(v),
                    *(incidence(v, model)-compensation(v) for model in majorants),
                    *(factor*v**j-compensation(v) for j, factor in factors))

        step = v0/16
        left = losses(Q(0))
        discarded = Q(0)
        for j in range(1, (maximum_variance/step).__ceil__()+1):
            right = losses(min(j*step, maximum_variance))
            discarded = max(discarded, min(max(l, r) for l, r in zip(left, right)))
            left = right
    else:
        endpoint_losses = [incidence(i*v0, majorants[0])-compensation(i*v0)
                           for i in range(reject+1)]
        discarded = min(max(max(endpoint_losses[:stop+1]),
                            simple_loss-compensation(stop*v0))
                        for stop in range(1, reject+1))
    return total-discarded


def central_budgets(a, c, depth, alpha, beta, gap_lower, gap_upper, tight, level,
                    other_gaps=(), dhr_depth=None, mark_candidate=None, force_mark_candidate=False,
                    mark_cut=None):
    mark_cut = (1-a)/3 if mark_cut is None else mark_cut
    assert Q(1, 4) < mark_cut and a+4*mark_cut >= 1
    assert (gap_lower is None) == (gap_upper is None)
    gaps = other_gaps if gap_lower is None else ((gap_lower, gap_upper), *other_gaps)
    assert a <= alpha and mark_cut < Q(1, 3) < beta <= Q(1, 2)
    assert all(alpha < lo < hi < beta for lo, hi in gaps)
    assert all(prev[1] < nxt[0] for prev, nxt in zip(gaps, gaps[1:]))

    euler_upper = EULER_HI
    if tight:
        euler_upper = TIGHT_EULER_HI
        check_tight_euler()
        baseline, upper = tight_models(a, c, depth, level, dhr_depth)
        mark_bins = 8192

        def mark_upper(d):
            if force_mark_candidate:
                assert mark_candidate is not None
                return mark_candidate(d)
            conventional = upper(d)
            return conventional if mark_candidate is None else min(conventional, mark_candidate(d))

        t_mark = integral_rectangles(
            lambda lo, hi: mark_upper(level-hi)*log_interval(hi/lo, terms=3)[1]/(2*(hi-lo)),
            a, mark_cut, mark_bins,
        )
    else:
        assert level == LEVEL and dhr_depth is None
        baseline, _, _, upper = main_budgets(a, c, depth)
        t_mark = integral_rectangles(
            lambda lo, hi: upper(level-hi)/(2*lo), a, mark_cut, 4096,
        )
    def one_numerator(x):
        return log_interval((1-x-mark_cut)/mark_cut)[1]

    def none_numerator(x):
        return log_interval((1-2*x)/x)[1]

    if tight:
        assert mark_cut > Q(1, 4)
        one_mark = concave_weighted_integral(
            one_numerator, lambda x: -1/(1-x-mark_cut), a, mark_cut, 2048,
        )
        no_mark = concave_weighted_integral(
            none_numerator, lambda x: -2/(1-2*x)-1/x, mark_cut, Q(1, 3), 512,
        )
    else:
        one_mark = integral_rectangles(
            lambda lo, hi: one_numerator(lo)/(lo*(1-lo)), a, mark_cut, 4096,
        )
        no_mark = integral_rectangles(
            lambda lo, hi: none_numerator(lo)/(lo*(1-lo)), mark_cut, Q(1, 3), 1024,
        )
    switch_coefficient = euler_upper*a/(level-4*c)
    switch = switch_coefficient*(one_mark+2*no_mark)
    four_space = max(Q(0), 1-a-3*mark_cut)
    if four_space > 0:
        switch += switch_coefficient*four_space**3/(36*a*mark_cut**3)

    def pair_debit(lo, hi, multiplier):
        return multiplier*switch_coefficient*log_interval(hi*(1-lo)/(lo*(1-hi)))[1]

    small_factor = pair_debit(a, alpha, 1)
    near_square = pair_debit(beta, Q(1, 2), 2)
    interior = Q(0)
    for lo, hi in gaps:
        if lo < mark_cut:
            interior += pair_debit(lo, min(hi, mark_cut), 1)
        if mark_cut < hi:
            interior += pair_debit(max(lo, mark_cut), hi, 2)
    return (baseline, t_mark, switch, small_factor, near_square, interior), upper


def certify(a, c, depth, b, order, reject, divisor, bins,
            alpha=Q(21, 200), beta=Q(491, 1000), gap_upper=Q(37, 125), sharp=False,
            markov=False, tight=False, level=LEVEL):
    cap = (1-(reject-2*order)*c)/2
    assert 2*cap+(reject-2*order)*c == 1 and cap < level < Q(1, 2) and cap < OLD_LEVEL
    rows, upper = central_budgets(a, c, depth, alpha, beta, Q(29, 100), gap_upper,
                                  tight, level)
    baseline, t_mark, switch, small_factor, near_square, interior = rows
    lower = Q(1, factorial(order))
    for i in range(order):
        lower *= reject-1/b-i*(1-c/b)
    removed = comb(reject-1, order-1)*(1-cap/(order*b))**order
    threshold = lower-removed
    if sharp:
        threshold = retained_threshold(reject, order, c, b, cap, markov=markov)
    assert threshold > divisor
    numerator = marked_integral(lambda d: upper(d+level-OLD_LEVEL), c, b,
                                order, bins=bins, cutoff=cap)
    both = 2*numerator/divisor

    margin = baseline-t_mark-switch-both-small_factor-near_square-interior
    print(f"P{reject-1} baseline, mark, switch, both moments, small, near-square, interior:",
          *(float(x) for x in (baseline, t_mark, switch, both, small_factor, near_square, interior)))
    print("remaining normalized lower bound:", float(margin))
    return interior, margin


def check():
    check_euler()
    interior, margin = certify(Q(13, 125), Q(1, 1000), Q(32, 5), Q(49, 250),
                               order=8, reject=20, divisor=3690, bins=7800)
    assert interior < Q(109, 10000)
    assert margin > Q(7, 10000)
    interior, margin = certify(Q(21, 200), Q(3, 5000), Q(131, 20), Q(111, 500),
                               order=7, reject=19, divisor=4500, bins=8800,
                               gap_upper=Q(149, 500), sharp=True)
    assert interior < Q(146, 10000)
    assert margin > Q(1, 1000)
    interior, margin = certify(Q(21, 200), Q(7, 10000), Q(13, 2), Q(219, 1000),
                               order=7, reject=18, divisor=2468, bins=13500,
                               sharp=True, markov=True, tight=True, level=Q(24999, 50000))
    assert interior < Q(109, 10000)
    assert margin > Q(7, 100000)
    interior, margin = certify(Q(97, 1000), Q(19, 10000), Q(127, 20), Q(27, 125),
                               order=6, reject=16, divisor=587, bins=8564,
                               alpha=Q(97, 1000), beta=Q(1, 2), sharp=True)
    assert interior < Q(103, 10000)
    assert margin > Q(3, 10000)


if __name__ == "__main__":
    check()
