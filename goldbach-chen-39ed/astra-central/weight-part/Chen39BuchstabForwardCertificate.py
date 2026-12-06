"""Outward rational two-level Buchstab estimate for the t-marker row."""

from fractions import Fraction as Q
import argparse
from bisect import bisect_left
from itertools import combinations_with_replacement

from Chen39InteriorExcisionCertificate import (
    EULER_LO, EULER_HI, TIGHT_EULER_LO, TIGHT_EULER_HI,
    ceiling_scaled, dhr_envelopes, linear_functions, log_interval,
)
from Chen39DHRLayeredCertificate import OUTPUT_SCALE, RHO_MESH, dickman_lower


GRID = 1000
UNITS = 10**10
LOG_UNITS = 10**12
FIRST_CUT, LAST_CUT = 35, 130
MIN_BUDGET = Q(1, 10)


def select_fine_mesh():
    global GRID, FIRST_CUT, LAST_CUT, MIN_BUDGET
    GRID = 2000
    FIRST_CUT, LAST_CUT = 50, 278
    MIN_BUDGET = Q(13, 200)


def upper_divide(number, divisor):
    return -(-number//divisor)


def check_buchstab_cap():
    """Certify omega(u) <= .562 for u >= 3.25."""
    assert log_interval(Q(125,71),terms=12)[1] < Q(568,1000)
    mesh, scale = 16000, 10**12
    high = [scale]*(5*mesh+1)
    for i in range(2*mesh+1,len(high)):
        high[i] = high[i-1]+upper_divide(high[i-mesh],i-mesh-1)
        if i-1 >= 13*mesh//4:
            assert 1000*mesh*high[i] <= 562*scale*(i-1)


def companion_models(c1, c2, f_old, F_old):
    if c1 == c2:
        mesh, units = 32000, 10**14
        _, F_hi, f_lo, _ = dhr_envelopes(mesh=mesh, scale=units, end=14)
        depths = [Q(i, 4) for i in range(16, 57)]
        return [
            (c1*s, 8*TIGHT_EULER_HI**2*Q(F_hi[int(s*mesh)], units),
             8*TIGHT_EULER_LO**2*Q(f_lo[int(s*mesh)], units))
            for s in depths
        ]
    models = []
    c1, c2 = sorted((c1, c2), reverse=True)
    for s1 in (Q(i, 2) for i in range(8, 17)):
        F1 = F_old(s1)*TIGHT_EULER_HI/EULER_HI
        f1 = f_old(s1)*TIGHT_EULER_LO/EULER_LO
        for s2 in (Q(i) for i in range(5, 10)):
            F2 = F_old(s2)*TIGHT_EULER_HI/EULER_HI
            f2 = f_old(s2)*TIGHT_EULER_LO/EULER_LO
            models.append((c1*s1+c2*s2, F1*F2, max(Q(0), f1*F2+F1*(f2-F2))))
    return models


def initial_bounds(c1, c2, level, last_outer):
    f_old, F_old = linear_functions()
    small = companion_models(c1, c2, f_old, F_old)
    mu = c1+c2
    variance = (c1*c1+c2*c2)/2
    moment2 = mu*mu+variance
    moment3 = mu**3+3*mu*variance+(c1**3+c2**3)/3
    rho, prefix = dickman_lower()
    rho_upper = [OUTPUT_SCALE]*(1+6*RHO_MESH)
    for i in range(RHO_MESH+1, len(rho_upper)):
        rho_upper[i] = rho_upper[i-1]-rho[i-RHO_MESH]//i
    count = LAST_CUT-FIRST_CUT+1
    upper, lower = [[0]*count for _ in range(last_outer+1)], [[0]*count for _ in range(last_outer+1)]
    budgets = [level-Q(k, GRID) for k in range(last_outer+1)]
    for j in range(FIRST_CUT, LAST_CUT+1):
        cut = Q(j, GRID)
        models = {}
        mean = mu/cut
        second_moment = moment2/(2*cut**2)+moment3/(6*cut**3)
        for k, budget in enumerate(budgets):
            hi, lo = None, Q(0)
            for cost, F2, f2 in small:
                when = (budget-cost)/cut
                if when <= 0:
                    continue
                when = min(Q(9), when)
                if when not in models:
                    F1 = F_old(when)*TIGHT_EULER_HI/EULER_HI
                    f1 = f_old(when)*TIGHT_EULER_LO/EULER_LO if when > 2 else Q(0)
                    models[when] = F1, f1
                else:
                    F1, f1 = models[when]
                top = F1*F2
                hi = top if hi is None else min(hi, top)
                if f2 > 0 and when > 2:
                    lo = max(lo, f1*F2+F1*(f2-F2))
            assert hi is not None
            r = min(budget/(2*cut), Q(6))
            i = (r*RHO_MESH).__floor__()
            integrated = (Q(prefix[i], RHO_MESH*OUTPUT_SCALE)
                          + (r-Q(i, RHO_MESH))*Q(rho[i+1], OUTPUT_SCALE))
            first_moment = integrated-mean
            if r > 1:
                density_upper = Q(rho_upper[i], OUTPUT_SCALE)
                first_moment = max(first_moment, integrated-mean*density_upper-second_moment/r)
            if first_moment > 0:
                hi = min(hi, TIGHT_EULER_HI/first_moment)
            upper[k][j-FIRST_CUT] = ceiling_scaled(hi/cut, UNITS)
            lower[k][j-FIRST_CUT] = (lo/cut*UNITS).__floor__()
    return upper, lower


def make_table(c, level, improve_a=None, variable=False, companion_pair=None):
    last_outer = ((level-MIN_BUDGET)*GRID).__floor__()
    c1, c2 = companion_pair or (c,c)
    assert c1+c2 == 2*c
    upper, lower = initial_bounds(c1, c2, level, last_outer)
    count = LAST_CUT-FIRST_CUT+1
    logs = [
        ((LOG_UNITS*lo).__floor__(), (LOG_UNITS*hi).__ceil__())
        for i in range(FIRST_CUT, LAST_CUT)
        for lo, hi in [log_interval(Q(i+1, i), terms=6)]
    ]
    switched = TIGHT_EULER_HI/(level-4*c)
    check_buchstab_cap()
    reverse = [
        [
            ceiling_scaled(switched*Q(568, 1000)*GRID/(FIRST_CUT+j)*
                           ((1+b/a)*log_interval(a/b, terms=12)[1]-2+2*b/a), UNITS)
            for j in range(i)
            for a, b in [(Q(FIRST_CUT+i), Q(FIRST_CUT+j))]
        ]
        for i in range(count)
    ]
    reverse_tight = [[upper_divide(t*562,568) for t in row] for row in reverse]
    for k in range(last_outer, -1, -1):
        prefix_l, prefix_u, missing = [0]*count, [0]*count, [0]*count
        prefix_constant = [[0]*count for _ in range(count)]
        for j, (log_lo, log_hi) in enumerate(logs):
            child = k+FIRST_CUT+j+1
            known = child <= last_outer
            prefix_l[j+1] = prefix_l[j]
            prefix_u[j+1] = prefix_u[j]
            missing[j+1] = missing[j]+int(not known)
            if known:
                prefix_l[j+1] += lower[child][j+1]*log_lo//LOG_UNITS
                prefix_u[j+1] += upper_divide(upper[child][j]*log_hi, LOG_UNITS)
            for i in range(count):
                prefix_constant[i][j+1] = prefix_constant[i][j]
                if known:
                    prefix_constant[i][j+1] += lower[child][i]*log_lo//LOG_UNITS

        for _ in range(3):
            for i in range(count):
                u, l = upper[k][i], lower[k][i]
                for j in range(i):
                    u = min(u, upper[k][j]-(prefix_l[i]-prefix_l[j]))
                    if missing[i] == missing[j]:
                        l = max(l, lower[k][j]-(prefix_u[i]-prefix_u[j]))
                    if GRID-k > 5*(FIRST_CUT+i):
                        negative = (prefix_constant[j][i]-prefix_constant[j][j]
                                    + prefix_constant[i][i]-prefix_constant[i][j])
                        inverse = reverse_tight[i][j] if 4*(GRID-k) >= 25*(FIRST_CUT+i) else reverse[i][j]
                        u = min(u, upper[k][j]+inverse-negative//2)
                for j in range(i+1, count):
                    if missing[i] == missing[j]:
                        u = min(u, upper[k][j]+prefix_u[j]-prefix_u[i])
                    l = max(l, lower[k][j]+prefix_l[j]-prefix_l[i])
                upper[k][i], lower[k][i] = max(0, u), l
    if improve_a is not None:
        hybrid_mark(upper,lower,logs,reverse,reverse_tight,c,level,improve_a,variable)
    return upper, lower


def hybrid_mark(upper, lower, logs, reverse, reverse_tight, c, level, a, variable):
    """Bound subboxes of the positive triple mark both forwards and backwards."""
    last_outer = len(upper)-1
    cut = int(a*GRID)
    bins = list(range(FIRST_CUT, cut, max(1, GRID//250)))+[cut]
    coarse_logs = [
        (LOG_UNITS*log_interval(Q(hi, lo), terms=8)[0]).__floor__()
        for lo, hi in zip(bins, bins[1:])
    ]
    triples = []
    for i, j, k in combinations_with_replacement(range(len(coarse_logs)), 3):
        factor = 6 if i == k else 2 if i == j or j == k else 1
        less = bins[j]-FIRST_CUT
        total = bins[i+1]+bins[j+1]+bins[k+1]
        mass = coarse_logs[i]*coarse_logs[j]*coarse_logs[k]
        inverse = 2*TIGHT_EULER_LO*Q(568, 1000)*GRID/((level-4*c)*bins[j+1])
        triples.append((i, less, total, mass, factor, (inverse*UNITS).__floor__()))
    idx = cut-FIRST_CUT
    third = []
    if variable:
        coefficient = 2*TIGHT_EULER_HI*Q(568, 1000)/(level-4*c)
        for j in range(idx):
            low = FIRST_CUT+j
            label_bounds = []
            for ell in range(j, idx):
                ratio = Q(FIRST_CUT+ell+1, low)
                shape = 1-(1+log_interval(ratio, terms=10)[0])/ratio
                label_bounds.append(ceiling_scaled(coefficient*GRID*shape/low, UNITS))
            third.append(label_bounds)
    for k in range(min(last_outer, GRID-5*cut-1), cut-1, -1):
        tight = 4*(GRID-k) >= 25*cut
        gain = [0]*len(bins)
        for i, less, total, mass, factor, inverse in triples:
            if k+total <= last_outer:
                if tight:
                    inverse = inverse*562//568
                gain[i] += max(0, inverse-upper[k+total][less])*mass//(factor*LOG_UNITS**3)
        for i in range(len(gain)-2, -1, -1):
            gain[i] += gain[i+1]
        negative_a = [0]*(idx+1)
        for j in range(idx-1, -1, -1):
            child = k+FIRST_CUT+j+1
            negative_a[j] = negative_a[j+1]
            if child <= last_outer:
                negative_a[j] += lower[child][idx]*logs[j][0]//LOG_UNITS
        for j in range(idx):
            negative_b = weighted = 0
            for ell in range(j, idx):
                child = k+FIRST_CUT+ell+1
                if child <= last_outer:
                    label = lower[child][j]
                    negative_b += label*logs[ell][0]//LOG_UNITS
                    if variable:
                        one = lower[child][idx]
                        charge = third[j][ell-j]
                        if tight:
                            charge = upper_divide(charge*562,568)
                        extra = max(0, label-one-charge)
                        weighted += (2*one+extra)*logs[ell][0]//(2*LOG_UNITS)
            gained = gain[bisect_left(bins, FIRST_CUT+j)]
            inverse = reverse_tight[idx][j] if tight else reverse[idx][j]
            candidate = upper[k][j]+inverse-(negative_a[j]+negative_b+gained)//2
            if variable:
                candidate = min(candidate, upper[k][j]-weighted)
            upper[k][idx] = min(upper[k][idx], max(0, candidate))


def marking_candidate(c, level, a, hybrid=False, variable=False, companion_pair=None):
    assert (a*GRID).denominator == 1 and FIRST_CUT <= a*GRID <= LAST_CUT
    i = int(a*GRID)-FIRST_CUT
    table, lower = make_table(c, level, a if hybrid or variable else None, variable, companion_pair)

    def bound(residual):
        k = ((level-residual)*GRID).__ceil__()
        assert 0 <= k < len(table)
        return a*Q(table[k][i], UNITS)

    return bound, a*Q(lower[0][i], UNITS)


if __name__ == "__main__":
    from Chen39CompanionInverseCertificate import certify_row

    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--fine", action="store_true", help="use the finer exponent mesh")
    cli.add_argument("--hybrid", action="store_true", help="bound positive triple boxes in both directions")
    cli.add_argument("--variable", action="store_true", help="vary the inner half mark by label box")
    cli.add_argument("--joint", action="store_true", help="include layered terminal and trilinear savings")
    cli.add_argument("--require-positive", action="store_true", help="assert a positive joint budget")
    cli.add_argument("--companion-cap", type=int, choices=(13, 14), default=14)
    cli.add_argument("--other-cap", type=int, help="override the cap of the second companion")
    cli.add_argument("--composite-tags", action="store_true", help="use composite Type II tag divisors")
    cli.add_argument("--continuous-tags", action="store_true", help="use continuous composite layers")
    cli.add_argument("--retuned-layers", action="store_true", help="retune the ordinary BV radius")
    cli.add_argument("--companion-exponent", type=int, default=15, help="cutoff in units of .0001")
    cli.add_argument("--tail-mesh", type=int, help="denominator of the companion-tail exponent mesh")
    cli.add_argument("--mark-cut", type=Q, help="custom upper t marker cutoff")
    options = cli.parse_args()
    if options.fine:
        select_fine_mesh()
    a, c, level = Q(21, 200), Q(options.companion_exponent, 10000), Q(24999, 50000)
    gap = (Q(29, 100), Q(296, 1000)) if options.companion_cap == 14 else (None, None)
    caps = options.companion_cap
    if options.other_cap is not None:
        caps = (caps, options.other_cap)
    args = (caps, c, Q(31, 5), Q(491, 1000), *gap)
    default_mesh = 10000 if options.joint else 2000
    tail_step = Q(1, options.tail_mesh or default_mesh)
    _, before = certify_row(*args, step=tail_step, dhr_depth=Q(19, 2), mark_cut=options.mark_cut)
    faster, base = marking_candidate(c, level, a, hybrid=options.hybrid, variable=options.variable)
    _, after = certify_row(*args, step=tail_step, dhr_depth=Q(19, 2),
                           mark_candidate=faster, base_candidate=base, mark_cut=options.mark_cut)
    print("certified improvement of the forward budget:", float(after-before))
    assert after-before > Q(24, 10000)
    if options.joint:
        from Chen39TripleSwitchLayers import savings
        terminal, triple = savings(a, c, level, Q(491, 1000), composite=options.composite_tags,
                                   mark_cut=options.mark_cut, continuous=options.continuous_tags,
                                   retuned=options.retuned_layers)
        print("terminal and triple savings:", float(terminal), float(triple))
        print("joint normalized lower bound:", float(after+terminal+triple))
        if options.require_positive:
            assert after+terminal+triple > 0
