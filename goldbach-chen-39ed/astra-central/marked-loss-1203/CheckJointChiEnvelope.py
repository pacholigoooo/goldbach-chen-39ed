"""Upper-bound both clipped character factors on the actual prime-b progression."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from math import comb, isqrt
from pathlib import Path
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "weight-part"),
                str(HERE.parents[2] / "tools")]
from Chen39DHRLayeredCertificate import OUTPUT_SCALE, RHO_MESH, dickman_lower
from Chen39InteriorExcisionCertificate import TIGHT_EULER_HI
from Chen39CompanionInverseCertificate import companion_tails, ratio_log_upper, tail_multiplier

D, A, C, CP = map(Q, (".49998", ".092", ".0033", ".0035"))
R = D / 2
GRID = 5000
SCALE = 10000
OUT = 10**15
N = int(GRID * R)


@cache
def rho_table():
    return dickman_lower()[0]


@cache
def density(cut):
    """Lower density on each complete bin of the physical divisor logarithm."""
    rho = rho_table()
    values = np.zeros(N, dtype=np.int64)
    for i in range(1, N + 1):
        arg = Q(i * RHO_MESH, GRID) / cut
        j = arg.__ceil__()
        if j >= len(rho):
            break
        values[i - 1] = int(rho[j]) * SCALE // OUTPUT_SCALE
    return values


@cache
def two_prefix(cut):
    # This cumsum is at most N^2 * SCALE^2, strictly below 2^63.
    conv = np.convolve(density(A), density(cut))[:N]
    return np.cumsum(conv, dtype=np.int64) // SCALE


@cache
def price(level, u_cut, w_cut):
    """Integer upper price times OUT in the unchanged coloured forward unit."""
    boxes = int(GRID * level / 2)
    assert 3 <= boxes <= N
    # Rectangles with (i+1)+(j+1)+(k+1) <= boxes lie inside the simplex.
    last = boxes - 3
    area = int(two_prefix(u_cut)[:last + 1] @ density(w_cut)[last::-1])
    assert area > 0
    return (OUT * TIGHT_EULER_HI**3 * A * C * CP *
            GRID**3 * SCALE**2 / area).__ceil__()


@cache
def coloured_price(level, u_cut, w_cut):
    """Both split roots are rough through the whole residual sieve radius."""
    radius = level/2
    low, high = sorted((min(radius,u_cut),min(radius,w_cut)))
    best = min(price(level,low,high),price(level,R,low))
    # A larger available inert cutoff may be lowered. The two half-dimensional
    # inert sums are exchangeable given their full Dickman sum.
    for ratio in map(Q, (1, "1.5", 2, 3, 4)):
        v = min(high,ratio*low)
        mean = (low+v)/2
        scale = 10**12
        geom = Q(isqrt((low*v*scale*scale).__floor__()),scale)
        trial = (mean*price(level,R,mean)/geom).__ceil__()
        best = min(best,trial)
    return best


def floors(g, mesh):
    """Weights for raising the two centre cuts by their clipped heights."""
    assert g >= Q(".02")
    parts = defaultdict(Q)
    for i in range(mesh):
        # Above R the density on the simplex is already constant.
        cut = min(R, max(g, Q(i, 2 * mesh)))
        parts[cut] += Q(1, mesh)
    return parts


def tags(g, step):
    """Upper endpoint for level spent and an upper real clipped tag mass."""
    output = []
    for lo, hi, coeff in ((C, Q(".02"), 2), (Q(".02"), g, 1)):
        if lo >= hi:
            continue
        for i in range(int(lo * step), (hi * step).__ceil__()):
            left, right = max(lo, Q(i, step)), min(hi, Q(i+1, step))
            output.append((right, coeff * (right - left)))
    return output


def joint_upper(g, mesh=100, step=200):
    bound = coloured_price
    clean, marked = floors(g, mesh), tags(g, step)
    none = sum(wu * ww * bound(D, cu, cw)
               for cu, wu in clean.items() for cw, ww in clean.items())
    one = sum(weight * width * bound(D - x, R, cut)
              for x, weight in marked for cut, width in clean.items())
    two = sum(mass * weight * bound(D - x - y, R, R)
              for x, mass in marked for y, weight in marked)
    return tuple(v.__ceil__() for v in (none, 2 * one, two, none + 2 * one + two))


@cache
def lg(x):
    return ratio_log_upper(x)


def false_mother(t, low=C, high=Q(".51")):
    """Angle of the genuine coloured products with T>t, up to an o(1)."""
    eta, last = Q(".49"), min(Q(".51"),high)
    small = max(low, t/2)
    one = lg(last*(1-small)/((1-last)*small))/2 if small < last else Q(0)
    small = max(low, t/4)
    last = min(high,1-2*eta)
    two = Q(0)
    if small < last:
        # Positive integrand: freeze its logarithmic numerator at the left endpoint.
        two = lg((1-eta-small)/eta)*lg(last*(1-small)/((1-last)*small))/4
    return one+two


def raw_tags(g, t, step):
    """The specified real inert mark is unique when the opposite kernel is positive."""
    ans = []
    for small, last, power in ((C, Q(".02"), 4), (Q(".02"), g, 2)):
        small = max(small, t/power)
        if small >= last:
            continue
        for i in range(int(small*step), (last*step).__ceil__()):
            left, right = max(small, Q(i,step)), min(last, Q(i+1,step))
            ans.append((right, lg(right/left)/2))
    return tuple(ans)


def up(value):
    return value.__ceil__()


def split_layers(g, mesh=200, tag_mesh=200, start=Q(0)):
    """Each height cell is split into the two real short-inert flags."""
    bound = coloured_price
    pp = bound(D,R,R)
    rows = []
    for i in range(mesh):
        t = start+(1-start)*Q(i,mesh)
        cut = min(R, max(g,t/2))
        marks = raw_tags(g,t,tag_mesh)
        marked_opposite = up(sum(mass*bound(D-x,R,R) for x,mass in marks))
        short = false_mother(t, C, g)
        long = false_mother(t, g)
        rows.append((cut,marks,marked_opposite,short,long,bound(D,R,cut)))
    forward=0
    false=0
    for i,(cu,mu,pu,su,lu,nu) in enumerate(rows):
        for j in range(i+1):
            cw,mw,pw,sw,lw,nw = rows[j]
            both_free = bound(D,cu,cw)
            just_u = up(sum(mass*bound(D-x,R,cw) for x,mass in mu))
            just_w = up(sum(mass*bound(D-y,R,cu) for y,mass in mw))
            both_marked = up(sum(mx*my*bound(D-x-y,R,R) for x,mx in mu for y,my in mw))
            no = min(both_free, up(lu*nw+lw*pp), up(lw*nu+lu*pp))
            yes_u = min(just_u, up(su*nw), up(su*pp+lw*pu))
            yes_w = min(just_w, up(sw*nu), up(sw*pp+lu*pw))
            yes_both = min(both_marked,up(su*pw),up(sw*pu))
            mult=1 if i==j else 2
            forward += mult*(both_free+just_u+just_w+both_marked)
            false += mult*(no+yes_u+yes_w+yes_both)
    return up(Q(forward,mesh**2)),up(Q(false,mesh**2))


def both_split_false(g):
    """Charge points on which an active centre contains two large split primes."""
    eta = Q(".49")
    end = 1-2*eta
    angle = lg((1-eta-C)/eta)*lg(end*(1-C)/((1-end)*C))/4
    marks = raw_tags(g,Q(0),200)
    opposite = coloured_price(D,R,g) + sum(
        mass*coloured_price(D-x,R,R) for x,mass in marks)
    return up(2*angle*opposite)


def short_semiprime_debit(delta):
    """Two single-short cases and the double-short case on the filtered P12 bank."""
    free = sum(width*coloured_price(D,R,cut)
               for cut,width in floors(delta,200).items())
    tagged = Q(0)
    for i in range(int(1000*C),(1000*delta).__ceil__()):
        left, right = max(C,Q(i,1000)), min(delta,Q(i+1,1000))
        tagged += (right-left)*coloured_price(D-right,R,R)
    angle = lg((1-C)/(1-delta))
    return up(free),up(tagged),up(angle*(2*free+tagged))


def main():
    assert N**3 * SCALE**2 < 2**63
    # An independent simplex count checks the convolution's offset and scaling.
    low_level = Q(".16")
    denominator = comb(int(GRID*low_level/2),3)
    expected = up(OUT*TIGHT_EULER_HI**3*A*C*CP*GRID**3/denominator)
    assert price(low_level,R,R) == expected

    weighted = split_layers(Q(".035"),200)[1]
    whole_parts = joint_upper(Q(".035"))
    assert weighted == 2_676_691_801_833
    assert whole_parts == (2_797_893_226_831,286_210_837_842,7_380_479_330,3_091_484_544_002)
    print("Units are 10^-15. All fees are upper bounds.")
    print("Whole gate, its three forward contributions and total:",*whole_parts)
    print("Complete weighted false union:",weighted)

    g = Q(".03")
    raw_whole, raw_false = split_layers(g,1)
    high_false = split_layers(g,1,start=Q(".045"))[1]
    two_split_false = both_split_false(g)
    plateau = split_layers(g,1,start=Q(1))[1]
    assert (raw_whole,raw_false,high_false,two_split_false,plateau) == (
        17_756_521_454_951,17_182_103_281_429,6_604_369_795_810,206_016_970_408,101_115_261_548)
    print("Raw entire gate; raw false union; raw high false; two-split false; unit-height false:",
          raw_whole,raw_false,high_false,two_split_false,plateau)

    tails = companion_tails(C,Q(1,1200),32)
    rate = CP/C*tail_multiplier(A,C,C,D)
    tail12,tail13 = (up(OUT*rate*tails[cap+1]) for cap in (12,13))
    base = 28_348_602_963_000  # Independent ordinary half-level forward certificate.
    net13 = base-tail13-raw_false
    net12 = base-tail12-high_false-two_split_false
    print("Two-centre P12/P13 rank fees:",tail12,tail13)
    print("P13 cleaned supply; P13 exact-zero gate supply; P12 cleaned supply:",
          net13,base-tail13-raw_whole,net12)
    assert (tail12,tail13,net13,net12) == (
        21_233_544_428_029,6_084_693_382_349,5_081_806_299_222,304_671_768_753)
    residue = short_semiprime_debit(Q(".0225"))
    assert residue == (2_706_898_101_941,52_282_764_009,106_323_599_649)
    print("P12 remaining mark-free price, tagged price and complete weighted false union:",*residue)


if __name__ == "__main__":
    main()
