"""Rational constants for the fixed-marker caps and true false-zero supply."""

import argparse
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import sys


EULER_HI = Q('1.7810724185')
HALF_LEVEL = Q('.24999')
PRIMARY = Q('.092')
BASE = Q('.026604523563')
STRONG_BASE = Q('.028348602963')
LOW_CUTOFF_BASE = Q('.047712953515')


def exp_lower(x, terms=34):
    return sum((x**k/factorial(k) for k in range(terms)), Q(0))


def exp_upper(x, terms=34):
    assert x < terms+1
    return exp_lower(x, terms) + x**terms/factorial(terms)/(1-x/(terms+1))


def poisson_suspect_upper(mean, root_count):
    limit = 36
    top = sum((mean**k/factorial(k) for k in range(root_count+1, limit)), Q(1))
    top += mean**limit/factorial(limit)/(1-mean/(limit+1))
    return top/exp_lower(mean, limit)


def falling(k, d):
    assert k >= d >= 0
    return factorial(k)//factorial(k-d)


def profile_remainder(mean, cap, degree=10):
    return Q(8, 5) * mean**degree/falling(cap+1, degree)


def direct_axis_bounds():
    assert exp_lower(Q(8), 20) > 2980
    phi = Q(1, 2980) * (1+Q(8**19, factorial(19))/(1-Q(8, 20)))
    assert EULER_HI/(HALF_LEVEL-PRIMARY-Q('.0033')) < 12
    fee_19 = 24*phi
    assert fee_19 < Q('.023956')

    mu, tau_hi = Q(34, 5), Q('.001')
    assert exp_lower(mu, 24) > 897
    omega_hi = Q('.568')
    assert omega_hi * exp_lower(omega_hi, 5) > 1
    assert exp_lower(Q('.694'), 15) > 2
    wedge = EULER_HI*(omega_hi+Q('.558')*tau_hi)/(HALF_LEVEL-PRIMARY-tau_hi/897)
    high_tail = (mu**17/factorial(17))/(1-mu/18)
    fee_16 = 2*wedge/897*(1+high_tail/(1-17*tau_hi))
    assert fee_16 < Q('.023627')
    print('Direct low-count caps, per-axis degree 19 and 16, both fees:',
          float(fee_19), float(fee_16))


def suspect_bounds():
    tau_grid_allowance, kappa_allowance = Q('.00005'), Q('.00005')
    markov_numerator = PRIMARY+2*tau_grid_allowance+5*kappa_allowance
    assert markov_numerator/(HALF_LEVEL-tau_grid_allowance/2) < Q(3, 8)
    assert exp_lower(Q('.693148')) > 2
    simple_cdf = (3-2*Q('.693148'))/EULER_HI
    assert 1/simple_cdf < Q('1.12')

    z, log_bound = Q('2.7'), Q('.993252')
    assert exp_lower(log_bound, 20) > z
    w = z-2
    extra = w**3/(6*z)-w**4/(24*z)
    cdf = (2*z-z*log_bound-1+extra)/EULER_HI
    weighted_upper_limit = (1/cdf+EULER_HI*PRIMARY/HALF_LEVEL)/2
    assert weighted_upper_limit < Q('.843')

    profiles = [(Q(13,5),5,Q(13,5),5,Q(8,5),BASE),
                (Q('2.213'),4,Q('2.605'),5,Q('1.12'),BASE),
                (Q('2.213'),4,Q('2.213'),4,Q('.843'),STRONG_BASE),
                (Q('1.817'),3,Q('2.213'),4,Q('.843'),LOW_CUTOFF_BASE)]
    for u,j,v,k,upper,base in profiles:
        fee = (upper*poisson_suspect_upper(u,j)*poisson_suspect_upper(v,k)
               + profile_remainder(u+v,40))
        assert fee < base
        print(f'Degree {j+k}: fee < {float(fee):.12f}, remaining > {float(base-fee):.12f}')


def marked_baseline():
    sources = Path(__file__).resolve().parents[1] / 'astra-central' / 'odd-supply-1203'
    sys.path.insert(0,str(sources))
    from CheckColoredBuchstab import certify, UNIT, log_interval, switch_integrals

    grid, level, mark = 20000, Q('.4998'), Q('.300')
    inert, split = Q('.00005'), Q('.0001')
    upper, lower = certify(split,grid,level,PRIMARY,other_c=inert)
    idx = (grid*level).__floor__()
    logs = [log_interval(Q(r+1,r),terms=4)[1]
            for r in range(int(PRIMARY*grid),int(mark*grid))]
    front = Q(int(lower[idx]),UNIT)
    marked = sum(Q(int(upper[idx-r-1]),2*UNIT)*value
                 for r,value in enumerate(logs,start=int(PRIMARY*grid)))
    reverse = EULER_HI*PRIMARY*switch_integrals(PRIMARY,mark)/(level-2*(split+inert))
    scale = 10**12
    row = ((front*scale).__floor__(),(marked*scale).__ceil__(),(reverse*scale).__ceil__())
    assert row[0]-row[1]-row[2] > 58_000_000_000
    print('D=.4998 reference bounds:',row,'net:',row[0]-row[1]-row[2])
    assert 20*Q('.0000045') < Q('.49998')-level
    six = Q(6)
    mass = sum((six**i/factorial(i) for i in range(1,21)),Q(0))/exp_upper(six)
    both = sum((Q(6**i-2*3**i,factorial(i)) for i in range(2,21)),Q(0))/exp_upper(six)
    assert Q('.058')*mass > Q('.057856')
    assert Q('.058')*both > Q('.05236')
    print('False-zero supply coefficient >',float(Q('.058')*mass))
    print('False-zero supply with both centers composite >',float(Q('.058')*both))


def segmented_six():
    fast = Path(__file__).resolve().parents[1] / 'fast-sol'
    sys.path.insert(0, str(fast))
    from CheckChen39SegmentedSecondPrime import (
        ROUNDOFF, forward_lower, log_bounds, mark_upper, reverse_upper,
    )

    eta, edge, level = Q('.098'), Q('.312'), Q('.49998')
    half = Q(1, 2)
    assert eta + 3 * edge > 1 and edge < half
    bands = [(eta, edge, half), (edge, Q(1), Q(0))]
    front = forward_lower(eta, level)
    marked = half * mark_upper(eta, level, eta, edge)
    reversed_triples = reverse_upper(eta, bands, 3)
    net = (1 - ROUNDOFF) * front - (1 + ROUNDOFF) * (marked + reversed_triples)
    assert net > Q('.09489')

    # Euler--Maclaurin bounds gamma by H_m - log(m) - 1/(2m)
    # and the same expression plus 1/(12m^2).
    m = 256
    harmonic = sum((Q(1, j) for j in range(1, m + 1)), Q(0))
    log_two_lo, log_two_hi = log_bounds(Q(2))
    gamma_lo = harmonic - 8 * log_two_hi - Q(1, 2 * m)
    gamma_hi = harmonic - 8 * log_two_lo - Q(1, 2 * m) + Q(1, 12 * m * m)
    euler_lo, euler_hi = Q('1.78107'), Q('1.78108')
    assert exp_lower(gamma_lo) > euler_lo and exp_upper(gamma_hi) < euler_hi
    base = 2 * euler_lo * eta * net / level
    assert base > Q('.06625')

    # Use the same absolute cutoff eta*z for the weak and strong CDFs.
    z, radius = Q('2.55'), Q('.24995')
    tau_max, low_support = Q('.000000001'), Q('.000005')
    assert eta * z == Q('.2499') < radius < edge
    assert 2 * radius + 40 * tau_max < level
    assert level + low_support + 2 * tau_max < half
    offset = z - 2
    integral_lower = (offset**3 / 6 - offset**4 / 24) / z
    weak_cdf = (2 * z - z * log_bounds(z)[1] - 1 + integral_lower) / euler_hi
    occupancy_loss = 2 * tau_max / (radius - eta * z)
    strong_cdf = (eta * z) / (edge * euler_hi)
    upper_limit = half * (
        1 / (weak_cdf - occupancy_loss) + (eta / edge) / (strong_cdf - occupancy_loss)
    )
    upper = Q('.867')
    assert upper_limit < upper

    mu_u, mu_w = Q('1.414'), Q('2.213')
    tail = 2 * (mu_u + mu_w)**10 / falling(41, 10)
    fee = upper * poisson_suspect_upper(mu_u, 2) * poisson_suspect_upper(mu_w, 4) + tail
    assert fee < Q('.065639')
    assert Q('.06625') - fee > Q('.00061')
    print('Segmented v: linear net >', float(net), 'in the weak Euler unit >', float(base))
    print('Selberg envelope <', float(upper_limit), 'suspect fee <', float(fee),
          'and remaining >', float(Q('.06625') - fee))
    cells = [(0, 1, '.00389925'), (1, 0, '.00249143'), (1, 1, '.00551354')]
    for i, j, bound in cells:
        cell = Q('.06625') * mu_u**i * mu_w**j / exp_upper(mu_u + mu_w)
        assert cell > Q(bound)
        print(f'Positive exact marked cell ({i},{j}) > {float(cell):.12f}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--marked-baseline',action='store_true',help='replay the outward sieve row')
    parser.add_argument('--segmented-six', action='store_true', help='replay the six-degree pruning')
    args = parser.parse_args()
    direct_axis_bounds()
    suspect_bounds()
    if args.marked_baseline:
        marked_baseline()
    if args.segmented_six:
        segmented_six()
