"""Exact rational budgets replacing companion moments by a whole-companion switch."""

from fractions import Fraction as Q
from functools import cache
from math import factorial

from Chen39InteriorExcisionCertificate import (
    TIGHT_EULER_HI, central_budgets, ceiling_scaled, log_interval,
)
from Chen39DHRLayeredCertificate import OUTPUT_SCALE, RHO_MESH, dickman_lower


def ratio_log_upper(ratio):
    assert ratio >= 1
    shifts = 0
    while ratio >= 2:
        ratio /= 2
        shifts += 1
    return shifts*log_interval(Q(2), terms=12)[1] + log_interval(ratio, terms=12)[1]


@cache
def companion_tails(c, step, last):
    """Bound every J_m(c) and its tail with a shared logarithmic box grid."""
    units = 10**12
    grid = []
    lo = c
    while lo < 1:
        hi = min(lo+step, 1)
        grid.append(ceiling_scaled(ratio_log_upper(hi/lo), units))
        lo = hi

    # Packed integer coefficients give an exact nonnegative convolution.
    bits = (sum(grid)**last).bit_length()+1
    width = (bits+7)//8
    packed = int.from_bytes(b"".join(c.to_bytes(width, "little") for c in grid), "little")
    power = 1
    layers = [Q(0)]*(last+2)
    for n in range(1, last+1):
        last_index = ((1-(n+1)*c)/step).__floor__()
        if last_index < 0:
            break
        size = width*(last_index+1)
        power = (power*packed) & ((1 << (8*size))-1)
        blocks = power.to_bytes(size, "little")
        volume = sum(int.from_bytes(blocks[j:j+width], "little") for j in range(0, size, width))
        layers[n+1] = Q(volume, units**n * factorial(n))

    # Extend the finite admissible factor counts to an upper geometric tail.
    log_mass = ratio_log_upper(1/c)
    assert log_mass < last+2
    answer = log_mass**(last+1)/(factorial(last+1)*(1-log_mass/(last+2)))
    for m in range(last+1, 1, -1):
        answer += layers[m]
        layers[m] = answer
    return tuple(layers)


def companion_tail(c, first, step=Q(1, 2000), last=35):
    assert 2 <= first <= last+1
    return companion_tails(c, step, last)[first]


def tail_multiplier(a, marked, other, level):
    """Combined weak and strong t coefficients for one companion switch."""
    # The switched companion removes its own cutoff, leaving the other.
    assert level > 2*(a+other)
    simple = 2*TIGHT_EULER_HI*marked/(level-2*(a+other))
    dickman, _ = dickman_lower()
    d = (level/2-other)/a
    integral = Q(0)
    for i in range((d*RHO_MESH).__ceil__()):
        lo, hi = Q(i, RHO_MESH), min(d, Q(i+1, RHO_MESH))
        integral += Q(dickman[i+1], OUTPUT_SCALE)*(hi-lo)*(d-(lo+hi)/2)
    # Jensen absorbs the unswitched companion of cutoff c at its mean.
    sharper = TIGHT_EULER_HI**2*marked/(a*integral)
    # Half of each pointwise debit retains the stronger t cutoff L. The
    # dominant q and t coordinates are both in the constant Dickman segment.
    assert (1-a)/3 >= level/2
    strict = 2*TIGHT_EULER_HI**2*a*marked/(level/2-other)**2
    return min(simple, sharper)+strict


def certify_row(companion_cap, c, depth, beta, gap_lower, gap_upper,
                level=Q(24999, 50000), a=Q(21, 200), step=Q(1, 2000), other_gaps=(),
                dhr_depth=None, mark_candidate=None, base_candidate=None, companion_pair=None,
                mark_cut=None):
    assert mark_cut is None or mark_cut >= level/2
    values, _ = central_budgets(a, c, depth, a, beta, gap_lower, gap_upper,
                                tight=True, level=level, other_gaps=other_gaps,
                                dhr_depth=dhr_depth, mark_candidate=mark_candidate,
                                force_mark_candidate=companion_pair is not None, mark_cut=mark_cut)
    baseline, mark, triple, small, square, interior = values
    caps = (companion_cap, companion_cap) if isinstance(companion_cap, int) else companion_cap
    if companion_pair is not None:
        assert base_candidate is not None and sum(companion_pair) == 2*c
        baseline = base_candidate
    elif base_candidate is not None:
        baseline = max(baseline, base_candidate)
    c1, c2 = companion_pair or (c,c)
    tail1, tail2 = companion_tail(c1, caps[0]+1, step=step), companion_tail(c2, caps[1]+1, step=step)
    tail = (tail1+tail2)/2
    both = (tail1*tail_multiplier(a,c1,c2,level)+tail2*tail_multiplier(a,c2,c1,level))/2
    margin = baseline-mark-triple-small-square-interior-both
    print(f"P{companion_cap} baseline, mark, triple, tail, both, square, gap:",
          *(float(x) for x in (baseline, mark, triple, tail, both, square, interior)))
    print("remaining normalized lower bound:", float(margin))
    return both, margin


if __name__ == "__main__":
    _, margin = certify_row(15, Q(1, 1000), Q(127, 20), Q(491, 1000),
                            Q(29, 100), Q(296, 1000))
    assert margin > Q(4, 10000)
    _, margin = certify_row(16, Q(7, 10000), Q(13, 2), Q(491, 1000),
                            Q(288, 1000), Q(298, 1000))
    assert margin > Q(1, 1000)
    _, margin = certify_row(14, Q(14, 10000), Q(31, 5), Q(495, 1000),
                            Q(29, 100), Q(296, 1000))
    assert margin > Q(2, 10000)
    _, margin = certify_row(17, Q(43, 100000), Q(67, 10), Q(491, 1000),
                            Q(29, 100), Q(296, 1000),
                            other_gaps=((Q(2, 5), Q(809, 2000)),))
    assert margin > Q(5, 10000)
    _, margin = certify_row(14, Q(14, 10000), Q(31, 5), Q(491, 1000),
                            Q(29, 100), Q(583, 2000), dhr_depth=Q(19, 2))
    assert margin > Q(1, 10000)
    _, margin = certify_row(15, Q(1, 1000), Q(127, 20), Q(491, 1000),
                            Q(29, 100), Q(296, 1000), dhr_depth=Q(19, 2),
                            other_gaps=((Q(2, 5), Q(401, 1000)),))
    assert margin > Q(4, 100000)
    _, margin = certify_row(13, Q(21, 10000), Q(6), Q(4992, 10000),
                            Q(29, 100), Q(296, 1000), dhr_depth=Q(47, 5))
    assert margin > Q(3, 10000)
    _, margin = certify_row(15, Q(1, 1000), Q(63, 10), Q(491, 1000),
                            Q(29, 100), Q(296, 1000), a=Q(107, 1000),
                            dhr_depth=Q(48, 5))
    assert margin > Q(1, 1000)
