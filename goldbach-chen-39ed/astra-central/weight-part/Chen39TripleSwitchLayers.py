"""Rational savings for the triple switch via the existing Type II layers."""

from fractions import Fraction as Q
from functools import cache
from math import factorial
import sys
from pathlib import Path

from Chen39InteriorExcisionCertificate import (
    TIGHT_EULER_HI, TIGHT_EULER_LO, check_tight_euler, exp_upper, log_interval,
)


TAG_GRID = 500
PAIR_GRID = 1000
TAG_UNITS = 10**10
MAX_INCLUSION_EXCLUSION = 8


@cache
def companion_remainder_prob(c, remainder):
    if remainder <= 0:
        return 0
    loss = min(1, 5*c*c/remainder**2, 16*exp_upper(-min(Q(11), remainder/c)))
    return (TAG_UNITS*(1-loss)).__floor__()


@cache
def extra_shell(c, lower, upper, lo, hi):
    """Bonferroni and quadratic lower bounds for the marked shell."""
    log_lo, log_hi = log_interval(hi/lo, terms=14)
    first = Q(companion_remainder_prob(c, lower-hi), TAG_UNITS)
    best = max(
        Q(0),
        *(2*first*log_lo/(j+1)-log_hi**2/(j*(j+1)) for j in range(1, 7)),
    )
    left = int(lo*TAG_GRID)
    right = (hi*TAG_GRID).__ceil__()
    pairs = [
        ((jlo*TAG_UNITS).__floor__(), (jhi*TAG_UNITS).__ceil__())
        for j in range(left, right)
        for jlo, jhi in [log_interval(min(hi, Q(j+1, TAG_GRID))/Q(j, TAG_GRID), terms=8)]
    ]
    order = MAX_INCLUSION_EXCLUSION
    bits = (sum(high for _, high in pairs)**order).bit_length()+1
    digit = (1 << bits)-1
    packed_lo = sum(low << (i*bits) for i, (low, _) in enumerate(pairs))
    packed_hi = sum(high << (i*bits) for i, (_, high) in enumerate(pairs))
    high_endpoint = (upper*TAG_GRID).__floor__()
    cap = (1 << ((high_endpoint+1)*bits))-1
    power_lo = power_hi = 1
    partial = Q(0)
    for k in range(1, order+1):
        power_lo = (power_lo*packed_lo)&cap
        power_hi = (power_hi*packed_hi)&cap
        if k*left > high_endpoint:
            break
        cut = high_endpoint-k*left
        if k % 2:
            packed = power_lo
            value = 0
            for i in range(cut+1):
                remainder = lower-Q(k*left+i+k, TAG_GRID)
                if remainder <= 0:
                    break
                value += (packed&digit)*companion_remainder_prob(c, remainder)
                packed >>= bits
            partial += Q(value, factorial(k)*TAG_UNITS**(k+1))
        else:
            packed = power_hi
            value = 0
            for _ in range(cut+1):
                value += packed&digit
                packed >>= bits
            partial -= Q(value, factorial(k)*TAG_UNITS**k)
            best = max(best, partial)
    return best


@cache
def pair_log(i, width=1):
    return (TAG_UNITS*log_interval(Q(i+width, i), terms=8)[0]).__floor__()


@cache
def empty_band_profile(c, lower, upper, first, hi, used_width=2):
    """Lower density, in units exp(-gamma)/A, for an empty jump band."""
    box_count = (hi*PAIR_GRID).__ceil__()-first
    bins = [
        ((jlo*TAG_UNITS).__floor__(), (jhi*TAG_UNITS).__ceil__())
        for j in range(first, first+box_count)
        for jlo, jhi in [log_interval(min(hi,Q(j+1,PAIR_GRID))/Q(j,PAIR_GRID), terms=8)]
    ]
    assert bins
    order = 9
    last = (upper*PAIR_GRID).__floor__()
    bits = (1+sum(u for _, u in bins)**order).bit_length()+1
    max_degree = (1 << ((last+1)*bits))-1
    mask = (1 << bits)-1
    packed_lo = sum(l << (i*bits) for i, (l,_) in enumerate(bins))
    packed_hi = sum(u << (i*bits) for i, (_,u) in enumerate(bins))
    probs = [companion_remainder_prob(c, lower-Q(i+used_width,PAIR_GRID)) for i in range(last+2)]
    value = [Q(p,TAG_UNITS) for p in probs[:last+1]]
    best = [Q(0)]*(last+1)
    low = high = 1
    for k in range(1, order+1):
        low, high = (low*packed_lo)&max_degree, (high*packed_hi)&max_degree
        shift = k*first
        if shift > last:
            if k%2:
                best = [max(t,b) for t,b in zip(value,best)]
            break
        if k%2:
            rest, prefix = high, [0]
            for i in range(last-shift+1):
                prefix.append(prefix[-1]+(rest&mask))
                rest >>= bits
            denom = factorial(k)*TAG_UNITS**k
            for j in range(last-shift+1):
                value[j] -= Q(prefix[last-shift-j+1],denom)
            best = [max(t,b) for t,b in zip(value,best)]
        else:
            rest, terms = low, []
            for i in range(last-shift+1):
                w = rest&mask
                if w:
                    terms.append((shift+i+k,w))
                rest >>= bits
            denom = factorial(k)*TAG_UNITS**(k+1)
            for j in range(last-shift+1):
                positive = sum(w*probs[j+i] for i,w in terms if j+i < len(probs))
                value[j] += Q(positive,denom)
    return tuple((b*TAG_UNITS).__floor__() for b in best)


@cache
def pair_shell(c, radius, lower, upper, l, h, continuous=False):
    """Disjoint non-singleton contribution from the top two small jumps."""
    start_cut = c if continuous else max(c,upper-radius)
    start = (start_cut*PAIR_GRID).__floor__()+1
    threshold = int(l*PAIR_GRID)
    assert l*PAIR_GRID == threshold
    endpoint = (h*PAIR_GRID).__floor__()-2
    amount = 0
    for y in range(start, threshold):
        first_z, last_z = max(y,threshold-y), min(threshold-1,endpoint-y)
        if first_z > last_z:
            continue
        profile = empty_band_profile(c,lower,upper,y,h)
        for z in range(first_z, last_z+1):
            value = pair_log(y)*pair_log(z)*profile[y+z]
            amount += value//(2 if y == z else 1)
    return Q(amount,TAG_UNITS**3)


@cache
def three_tag_shell(c, lower, upper, l, h):
    """Disjoint contribution when the two largest small tags do not qualify."""
    width = 2
    start = width*((c*PAIR_GRID/width).__floor__()+1)
    threshold = int(l*PAIR_GRID)
    end = (h*PAIR_GRID).__floor__()
    shell_end = (upper*PAIR_GRID).__floor__()
    amount = 0
    for y in range(start, threshold-width+1, width):
        profile = None
        for z in range(y, threshold-width+1, width):
            for w in range(z, threshold-width+1, width):
                small_top = z+w+2*width <= threshold
                big_top = z+w > end
                all_inside = small_top and threshold <= y+z+w <= end-3*width
                other_pair = big_top and (
                    threshold <= y+z <= end-2*width or threshold <= y+w <= end-2*width
                )
                if y+z+w > shell_end or not (all_inside or other_pair):
                    continue
                if profile is None:
                    profile = empty_band_profile(c,lower,upper,y,h,3*width)
                sym = 6 if y == w else 2 if y == z or z == w else 1
                value = pair_log(y,width)*pair_log(z,width)*pair_log(w,width)*profile[y+z+w]
                amount += value//sym
    return Q(amount,TAG_UNITS**4)


def parent_parameters(retuned=False):
    if retuned:
        # The true lower sieve fits in X^.000005 and the four fixed wheel
        # classes have W <= X^.000004, both on the current right rows.
        return TIGHT_EULER_HI, Q(9, 1000000), Q(24999, 100000)
    parent = Path(__file__).resolve().parents[1]
    sys.path.insert(0, str(parent))
    from Chen39CentralTypeIICertificate import EULER_HI, LOW_LEVEL, RADIUS
    return EULER_HI, LOW_LEVEL, RADIUS


def layered_rate(n_lo, n_hi, a, c, parameters, extended=True, composite=False, event_c=None,
                 continuous=False, retuned=False):
    """Use the larger prime or prime-product variable as the SW variable."""
    event_c = c if event_c is None else event_c
    assert c <= event_c
    euler, low_level, radius = parameters
    increment = Q(0)
    for shell in range(1, 100):
        shell_exponent = Q(shell, 2000)
        delta = shell_exponent-Q(1,100000) if retuned else shell_exponent
        top = radius+shell_exponent/2
        previous = top-Q(1, 4000)
        epsilon = Q(1, 40000) if retuned else Q(1, 10000)
        extra = Q(3, 50000) if retuned else Q(3, 10000)
        hi = Q(1, 10)-Q(7, 5)*delta-(Q(7,100000) if retuned else Q(3,10000))
        raw_lo = max(
            Q(1, 2)+3*delta-n_lo+extra,
            n_hi-Q(1, 2)+delta+extra,
            event_c+Q(1, 10000),
        )
        if raw_lo >= hi:
            break
        assert event_c < raw_lo < hi < radius
        assert top-radius < raw_lo
        theta = Q(1, 2)+delta
        assert 2*top+low_level < theta
        assert 7*theta+5*hi < 4-10*epsilon
        assert theta+2*delta-raw_lo+epsilon < n_lo
        assert n_hi < 1-theta+raw_lo-epsilon
        lo = max(raw_lo, Q(37, 100)*hi)
        log_lo, log_hi = log_interval(hi/lo, terms=9)
        bonus = (1-2*c/(previous-hi))*log_lo-log_hi**2/2
        rounded = Q((raw_lo*TAG_GRID).__ceil__(), TAG_GRID)
        if extended and rounded < hi:
            enlarged = extra_shell(event_c, previous, top, rounded, hi)
            if composite:
                enlarged += pair_shell(event_c,radius,previous,top,rounded,hi,continuous)
                if continuous:
                    enlarged += three_tag_shell(event_c,previous,top,rounded,hi)
            bonus = max(bonus, enlarged)
        increment += (top-previous)*max(Q(0), bonus)
    return euler*a/(radius-2*c+increment)


def savings(a, c, level, beta, composite=False, event_c=None, mark_cut=None, continuous=False,
            retuned=False):
    parameters = parent_parameters(retuned=retuned)
    old_pair = 2*TIGHT_EULER_LO*a/(level-4*c)
    terminal_amount = Q(0)
    beta_step = (Q(1, 2)-beta)/32
    for i in range(32):
        lo, hi = beta+i*beta_step, beta+(i+1)*beta_step
        rate = layered_rate(1-hi,1-lo,a,c,parameters,composite=composite,event_c=event_c,
                            continuous=continuous,retuned=retuned)
        terminal_amount += max(Q(0), old_pair-rate)*log_interval(hi*(1-lo)/(lo*(1-hi)))[0]

    cut = (1-a)/3 if mark_cut is None else mark_cut
    triple = Q(0)
    start, stop = Q(40334, 100000), 1-a-cut
    half_old = old_pair/2
    bins = 512
    width = (stop-start)/bins
    for i in range(bins):
        lo, hi = start+i*width, start+(i+1)*width
        large_lo = max(lo, 1-hi, Q(1, 2))
        large_hi = max(hi, 1-lo)
        half_new = layered_rate(large_lo, large_hi, a, c, parameters,
                                composite=composite,event_c=event_c,continuous=continuous,
                                retuned=retuned)/2
        gain = max(Q(0), half_old-half_new)
        # In J1 (one t mark), x is the least exponent and z the largest.
        # For a fixed z the interval for x is [max(a,1-2z), 1-z-cut].
        # Use a contained interval common to all z in this box.
        x_lo = max(a, 1-2*lo)
        x_hi = min(cut,1-hi-cut)
        if x_lo < x_hi and gain > 0:
            numerator = x_hi*(1-lo-x_lo)
            denominator = x_lo*(1-lo-x_hi)
            mass = width*log_interval(numerator/denominator)[0]/(hi*(1-lo))
            triple += gain*mass
    return terminal_amount, triple


if __name__ == "__main__":
    import argparse
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--composite", action="store_true")
    cli.add_argument("--continuous", action="store_true")
    cli.add_argument("--retuned", action="store_true")
    cli.add_argument("--mark-cut", type=Q)
    cli.add_argument("--companion-exponent", type=int, default=15)
    args = cli.parse_args()
    check_tight_euler()
    terminal, triple = savings(Q(21, 200), Q(args.companion_exponent, 10000),
                               Q(24999, 50000), Q(491, 1000), composite=args.composite,
                               continuous=args.continuous,mark_cut=args.mark_cut,retuned=args.retuned)
    print("strict rational saving in the near-square and triple switches:",
          float(terminal), float(triple))
    assert terminal > Q(65, 100000)
    assert triple > Q(32, 10000)
