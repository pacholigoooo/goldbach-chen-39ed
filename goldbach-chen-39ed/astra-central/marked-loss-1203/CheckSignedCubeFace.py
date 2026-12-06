"""Same-fibre Chen weight, clipped semiprime debits, and the two-mark Selberg check."""
from fractions import Fraction as Q
from functools import cache
from math import isqrt
from pathlib import Path
import sys
import numpy as np

import CheckJointChiEnvelope as old
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"odd-supply-1203"/"weight"))
from CheckEta49ActualFalse import two_prime
from Chen39InteriorExcisionCertificate import log_interval

D, R, A, C, CP, UNIT = old.D, old.R, old.A, old.C, old.CP, old.OUT
ETA = Q(".49")
HALF_MESH = 2000
HALF_SCALE = 10**10
SQRT_SCALE = 10**12


@cache
def root_lo(x):
    return Q(isqrt((x*SQRT_SCALE**2).__floor__()),SQRT_SCALE)


def root_hi(x):
    lower = root_lo(x)
    return lower if lower*lower==x else lower+Q(1,SQRT_SCALE)


@cache
def half_rho():
    """Enclose sqrt(x) times the unnormalised half-dimensional density."""
    h = HALF_MESH
    bound = 7*h
    lo = [HALF_SCALE]*(bound+1)
    hi = lo.copy()
    for i in range(h+1,bound+1):
        left, right = Q(i-1,h),Q(i,h)
        d_lo = (root_lo(right-1)-root_hi(left-1))/root_hi(right)
        d_hi = (root_hi(right-1)-root_lo(left-1))/root_lo(left)
        lo[i] = max(0,lo[i-1]-(d_hi*hi[i-h-1]).__ceil__())
        hi[i] = hi[i-1]-(d_lo*lo[i-h]).__floor__()
        assert 0 <= lo[i] <= hi[i] <= hi[i-1]
    return lo,hi


@cache
def half_bins(cut):
    tab,_ = half_rho()
    ans = np.zeros(old.N,dtype=np.int64)
    for i in range(1,old.N+1):
        j = (Q(i*HALF_MESH,old.GRID)/cut).__ceil__()
        if j >= len(tab):
            break
        width = 2*(root_lo(Q(i))-root_hi(Q(i-1)))
        ans[i-1] = max(0,(width*tab[j]*old.SCALE/HALF_SCALE).__floor__())
    return ans


@cache
def v_triangle(strong):
    # tri[k] sums rho-cell weights times k-l over complete one-based bins l<=k.
    density = old.density(R if strong else A)
    prefix = np.cumsum(density,dtype=np.int64)
    return np.concatenate(([0,0],np.cumsum(prefix,dtype=np.int64)))


@cache
def direct_halves(level,u,v,strong):
    boxes = int(old.GRID*level/2)
    # x and y use one-based bins. Their zero-based convolution index is i+j-2.
    size = boxes-1
    combined = np.convolve(half_bins(u),half_bins(v))[:size]
    triangle = v_triangle(strong)[boxes-2::-1]
    mass = sum(int(ab)*int(t) for ab,t in zip(combined,triangle))
    assert mass>0 and 4*old.N*old.SCALE**2<2**63
    # 355/113 is an upper bound on pi from Machin's arctangent formula.
    return (Q(355,113)*UNIT*old.TIGHT_EULER_HI**3*A*C*CP*
            old.GRID**3*old.SCALE**3/mass).__ceil__()


@cache
def strong_prefix(cut):
    conv = np.convolve(old.density(R), old.density(cut))[:old.N]
    return np.cumsum(conv, dtype=np.int64) // old.SCALE


@cache
def price(level,u,v,strong):
    if not strong:
        return old.price(level,u,v)
    end = int(old.GRID*level/2)-3
    assert end >= 0
    mass = int(strong_prefix(u)[:end+1] @ old.density(v)[end::-1])
    return (UNIT*old.TIGHT_EULER_HI**3*A*C*CP*
            old.GRID**3*old.SCALE**2/mass).__ceil__()


@cache
def coloured(level,u,v,strong):
    radius = level/2
    low,high = sorted((min(u,radius),min(v,radius)))
    if strong:
        best = min(price(level,low,high,strong),price(level,R,low,strong))
        for ratio in map(Q, (1,"1.5",2,3,4)):
            hi = min(high,ratio*low)
            mean = (low+hi)/2
            geom = root_lo(low*hi)
            best = min(best,(mean*price(level,R,mean,strong)/geom).__ceil__())
    else:
        best = old.coloured_price(level,u,v)
    if low==radius:
        if strong:
            full = 6*old.TIGHT_EULER_HI**3*A*C*CP/radius**3
        else:
            full = two_prime(level)
        best = min(best,(UNIT*full).__ceil__())
    elif high!=low:
        # A fixed full R is identical to R' on its actual simplex.
        large = R if high==radius else high
        best = min(best,direct_halves(level,low,large,strong))
    return best


def external(low,high,mesh=1000):
    if low>=high:
        return
    for i in range(int(low*mesh),(high*mesh).__ceil__()):
        left,right = max(low,Q(i,mesh)),min(high,Q(i+1,mesh))
        yield right,old.lg(right/left)/2


def actual_angle(low,high):
    if low>=high:
        return Q(0)
    return old.lg(high*(1-low)/((1-high)*low))/2


def high_pair_fee(delta,g,strong):
    """Only one split prime per composite after the triple-product deletion."""
    assert C < delta <= g < R
    short,long = actual_angle(delta,g),actual_angle(g,1-ETA)
    marks = tuple(external(delta,g))
    pp = coloured(D,R,R,strong)
    unmarked = coloured(D,R,g,strong)
    tagprime = sum(mass*coloured(D-x,R,R,strong) for x,mass in marks)
    f0 = coloured(D,g,g,strong)
    f1 = sum(mass*coloured(D-x,R,g,strong) for x,mass in marks)
    f2 = sum(mx*my*coloured(D-x-y,R,R,strong) for x,mx in marks for y,my in marks)
    no = min(f0,long*(unmarked+pp))
    one = min(f1,short*unmarked,short*pp+long*tagprime)
    both = min(f2,short*tagprime)
    return (no+2*one+both).__ceil__()


@cache
def two_split_angle():
    # Integrate the two true sorted split primes before summing over the inert one.
    end = 1-2*ETA
    mesh = 20000
    angle = Q(0)
    for i in range(int(C*mesh), (end*mesh).__ceil__()):
        left, right = max(C,Q(i,mesh)), min(end,Q(i+1,mesh))
        angle += old.lg((1-ETA-left)/ETA)*old.lg(right*(1-left)/((1-right)*left))/4
    return Q((angle*UNIT).__ceil__(),UNIT)


def triple_fee(g,strong):
    opposite = coloured(D,R,g,strong)+sum(
        mass*coloured(D-x,R,R,strong) for x,mass in external(C,g))
    return (2*two_split_angle()*opposite).__ceil__()


def rebate(level):
    """A pair of different medium primes dividing the real v is forbidden."""
    b = Q(".102")
    radius = level/2
    assert 2*b < radius
    h = log_interval(b/A)[0]
    return ((radius-2*b)/radius)**3*h**2/(h**2+4*h+2)


@cache
def actual_upper(level,s,t):
    if min(s,t) >= level/2:
        return ((1-rebate(level))*two_prime(level)*UNIT).__ceil__()
    return coloured(level,s,t,False)


@cache
def exact_residue(delta,mesh=200):
    """Real G, unit-weight v in P2, one or both centres short."""
    upper = actual_upper
    options = sorted({delta,*[x for x in map(Q,(".025",".030",".035",".040",".05",".06",".07"))
                              if x>delta]})
    clean = 0
    for i in range(mesh):
        ht = Q(i,2*mesh)
        costs = []
        for g in options:
            base = upper(D,R,min(R,max(g,ht)))
            extra = sum(mass*upper(D-x,R,R) for x,mass in external(max(delta,ht),g))
            costs.append((base+extra).__ceil__())
        clean += min(costs)
    clean = Q(clean,mesh)
    tagged = Q(0)
    for i in range(int(1000*C),(1000*delta).__ceil__()):
        left, right = max(C,Q(i,1000)),min(delta,Q(i+1,1000))
        tagged += (right-left)*upper(D-right,R,R)
    angle = old.lg((1-C)/(1-delta))
    return clean.__ceil__(),tagged.__ceil__(),(angle*(2*clean+tagged)).__ceil__()


def shoulder_cost(low,high,g,strong):
    # A raw semiprime in (low,high] and no inert prime <= X^g on the opposite.
    angle = actual_angle(low,high)
    free = coloured(D,R,g,strong)
    full = coloured(D,R,R,strong)
    external_mark = sum(mass*coloured(D-x,R,R,strong) for x,mass in external(low,high))
    return (2*min(angle*free,angle*full+actual_angle(g,1-ETA)*external_mark)).__ceil__()


def clipped_short_angle(low,high):
    assert C <= low <= high < Q(1,2)
    return old.lg((1-low)/(1-high))


@cache
def weighted_external(low,high):
    # Before .08 the true external mark stays below the forbidden v-prime band.
    assert high <= Q(".08")
    result = Q(0)
    for i in range(int(1000*low),(1000*high).__ceil__()):
        left,right = max(low,Q(i,1000)),min(high,Q(i+1,1000))
        result += (right-left)*actual_upper(D-right,R,R)
    return result


def double_shoulder(low,high,g):
    i_angle, j_angle = clipped_short_angle(low,high), clipped_short_angle(high,g)
    i_mark, j_mark = weighted_external(low,high),weighted_external(high,g)
    return (i_angle*i_mark + 2*min(i_angle*j_mark,j_angle*i_mark)).__ceil__()


def check_half_density():
    lower,upper = half_rho()
    idx = 2*HALF_MESH
    # On [1,2] the analytic answer is 1 - log(sqrt(x)+sqrt(x-1)).
    log_lo = log_interval(1+root_lo(Q(2)))[0]
    log_hi = log_interval(1+root_hi(Q(2)))[1]
    assert lower[idx] <= HALF_SCALE*(1-log_hi) <= HALF_SCALE*(1-log_lo) <= upper[idx]
    series = lambda x,n: sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n))
    pi_hi = 16*series(Q(1,5),9)-4*series(Q(1,239),8)
    assert pi_hi < Q(355,113)
    assert old.N**3*old.SCALE**2 < 2**63
    # For three full roots the two half densities convolve to a constant.
    full = 6*UNIT*old.TIGHT_EULER_HI**3*A*C*CP/R**3
    disc = direct_halves(D,R,R,True)
    assert full <= disc <= Q(102,100)*full


def main():
    check_half_density()
    base = 28_348_602_963_000 - 21_233_544_428_029
    g_triple = Q(".025")
    weak,strong = (triple_fee(g_triple,s) for s in (False,True))
    triple = Q(weak+strong,2).__ceil__()
    assert (weak,strong,triple) == (129_005_885_047,116_999_012_591,123_002_448_819)
    assert UNIT*two_split_angle() == 9_832_680_163_443
    print("Units 10^-15, two-split costs (weak, strong, mean):",weak,strong,triple)
    # delta, certified lower stock, certified upper error for the unchanged G.
    rows = (
        (".0225",974_700_786_402,104_891_447_913),
        (".020",504_825_938_827,91_252_172_665),
        (".019",294_677_732_131,85_791_340_545),
        (".018",69_569_259_555,80_334_451_529),
        (".0178",22_602_331_646,79_243_446_988),
    )
    print("delta, weak high, strong high, stock lower, actual false upper")
    for label,stock,error in rows:
        delta = Q(label)
        weak = high_pair_fee(delta,Q(".035"),False)
        strong = high_pair_fee(delta,Q(".030"),True)
        calculated = base - triple - Q(weak+strong,2).__ceil__()
        assert calculated == stock and exact_residue(delta)[2] == error
        print(label,weak,strong,stock,error)
    high,g = Q(".0225"),Q(".08")
    print("new short cut, two raw costs, lower stock, very short fee, two semiprime fee, total, one-sign fee")
    for label,stock,error,one_sign in (
        (".016",73_357_397_610,71_750_080_930,35_597_756_747),
        (".0156",6_644_451_346,69_715_267_664,34_586_493_223),
    ):
        low = Q(label)
        weak,strong = (shoulder_cost(low,high,g,s) for s in (False,True))
        assert rows[0][1] - Q(weak+strong,2).__ceil__() == stock
        opposite,_,very_short = exact_residue(low)
        two_semis = double_shoulder(low,high,g)
        assert very_short+two_semis == error
        marked = min(clipped_short_angle(low,high)*weighted_external(high,g),
                     clipped_short_angle(high,g)*weighted_external(low,high))
        assert (clipped_short_angle(C,low)*opposite + marked).__ceil__() == one_sign
        print(label,weak,strong,stock,very_short,two_semis,error,one_sign)


if __name__ == "__main__":
    main()
