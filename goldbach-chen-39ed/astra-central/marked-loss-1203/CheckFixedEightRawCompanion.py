"""Integer enclosures for the fixed mod-8 P4 and the raw q+2 rank."""

from array import array
from bisect import bisect_left
from fractions import Fraction as Q
from math import ceil, comb, factorial, gcd, isqrt

from CheckFixedNormBuchstabP4 import SCALE, Window, arsinh_root, ceil_div, grid_point, log_scaled
from weight.CheckSharedSquareVTail import EXP_GAMMA_UPPER, shared_denominator, verify_constants


V = Q(".000110")
D = Q(".499998")
A = Q(".0361")
B0 = Q(".135")
B = Q(".375")
DS = Q(".116")
MESH = 500_000


def zeros(size):
    return array("Q", [0]) * size


def signed_start(case):
    ratios = (case.d_split / case.a, (case.level - case.d_split) / case.b0)
    upper = [ceil(z * MESH) for z in ratios]
    lower = [int(z * MESH) for z in ratios]
    top = max(upper)
    fl, fu = zeros(top + 1), zeros(top + 1)
    ul, uu = array("Q", [SCALE]) * (top + 1), array("Q", [SCALE]) * (top + 1)
    for j in range(MESH + 1, min(2 * MESH, top) + 1):
        fl[j], fu[j] = arsinh_root(j, MESH)
    for j in range(2 * MESH, top):
        root_lo = isqrt(j * (j - MESH) * SCALE**2)
        root_hi = isqrt((j + 1) * (j + 1 - MESH) * SCALE**2) + 1
        fl[j+1] = fl[j] + ul[j-MESH] * SCALE // (2 * root_hi)
        fu[j+1] = fu[j] + ceil_div(uu[j-MESH] * SCALE, 2 * root_lo)
        ul[j+1] = ul[j] + fl[j-MESH] * SCALE // (2 * root_hi)
        uu[j+1] = uu[j] + ceil_div(fu[j-MESH] * SCALE, 2 * root_lo)
    left, right = lower
    hi_left, hi_right = upper
    bracket = fl[left]*ul[right] + ul[left]*fl[right] - uu[hi_left]*uu[hi_right]
    sq = case.d_split * (case.level-case.d_split)
    root = isqrt(int(sq * SCALE**2))
    assert root > 0 and bracket > 0
    # 3.14 < pi < 355/113; same bounds as the primary norm certificate.
    low = 4*113*bracket // (355*(root+1))
    high = ceil_div(400*uu[hi_left]*uu[hi_right], 314*root)
    return low, high


def split_ratio(a, top):
    # At u=i/(2*MESH) the arrays enclose G_s(u)/u times SCALE.
    cut = grid_point(a, 2*MESH)
    low, high = array("Q", [SCALE])*(top+1), array("Q", [SCALE])*(top+1)
    for i in range(cut, top):
        denom = 2*i*(i+1)
        low[i+1] = low[i] - ceil_div((i+1-cut)*high[i+1-cut], denom)
        high[i+1] = high[i] - (i-cut)*low[i-cut]//denom
    return low


def shifted_moment():
    moments = [Q(1)]
    for k in range(1, 7):
        moments.append(sum(Q(comb(k-1, j-1), j)*moments[k-j] for j in range(1, k+1)))
    return moments[6]


def middle():
    level, lower, upper = (grid_point(z, MESH) for z in (D, B0, B))
    v, a = grid_point(V, 2*MESH), grid_point(A, 2*MESH)
    h = 8*v
    moment = shifted_moment()
    tail = moment / 8**5
    assert tail < Q(".003") and (Q(1)-tail) > Q(".997")
    ratios = split_ratio(A, level-lower)
    total = 0
    for i in range(lower, upper):
        r = level-i-1  # smallest R in this cell, in 1/(2*MESH).
        x = 2*i        # smallest x in the same units.

        def lower_g(y):
            if y <= 0:
                return 0
            bound = y*ratios[y]//(2*MESH)
            if y > x:
                hi = log_scaled(y, x)[1]
                bound -= ceil_div(y*hi-(y-x)*SCALE, 4*MESH)
            return max(0, bound)

        full = lower_g(r)
        # At the physical x, y=R-h-x=(D-3x)/2 is decreasing in x.
        # The largest x is used in this shift; the smallest x is safe as
        # the inert cutoff in every G, since enlarging that cutoff adds labels.
        returned = lower_g(r-h-a) + lower_g(r-h-(x+2))
        denominator = (2000*full*(r-v) + 997*returned*v) // (2000*r)
        assert denominator > 0
        total += ceil_div(SCALE**2, 2*i*denominator)
    return total


def reverse():
    # Cumulative integral for the two-inert and high all-split costs.
    a, b = grid_point(A, MESH), grid_point(B, MESH)
    p0, p1, p2 = (zeros(MESH+1) for _ in range(3))
    for j in range(1, MESH+1):
        d0 = SCALE//2 + ceil_div(p0[j-a], 2) if j >= a else 0
        d1 = SCALE + p0[j-b] + ceil_div(p1[j-a], 2) if j >= b else 0
        d2 = p1[j-b] + ceil_div(p2[j-a], 2) if j >= 2*b else 0
        for values, term, start in ((p0,d0,a),(p1,d1,b),(p2,d2,2*b)):
            values[j] = values[j-1] + (ceil_div(term,j-1) if j > start else 0)
    del p1,p2,values
    prev = p0
    del p0
    for k in range(2,6):
        next_row = zeros(MESH+1)
        for j in range(k*a, MESH+1):
            highest = ceil_div(prev[j-a], 2)
            next_row[j] = next_row[j-1] + (ceil_div(highest,j-1) if j > k*a else 0)
        prev = next_row
    level = D-2*V
    return ceil(Q(d2, 1)/level), ceil(Q(4*highest, 1)/level)


def angular_tail(v, first_bad_rank, length=55):
    # F_j(z) = integral_{sum x<=z} prod(dx/x)/j!, x_i>=v.
    # z F'_j(z)=F_{j-1}(z-v), with F_0=1. All cell endpoints are integers.
    unit = 10**12
    cut = grid_point(v, unit)
    grid = [0,cut]
    while grid[-1] < unit:
        step = max(1, grid[-1]//8000)
        grid.append(min(unit, grid[-1]+step))
    previous = [SCALE]*len(grid)
    shifts = [bisect_left(grid, z-cut) for z in grid]
    total = 0
    for j in range(1,length+1):
        row = [0]*len(grid)
        for i in range(bisect_left(grid,j*cut), len(grid)):
            base = max(grid[i-1],j*cut)
            row[i] = row[i-1] + ceil_div((grid[i]-base)*previous[shifts[i]],base)
        if j >= first_bad_rank-1:
            # Evaluation at 1 is an upper bound for F_j(1-v).
            total += row[-1]
        previous = row
    # log(1/v)<10, checked by a positive Taylor lower bound on exp(10).
    assert sum(Q(10**k,factorial(k)) for k in range(31)) > 1/v
    remainder = Q(10**(length+1),factorial(length+1))/(1-Q(10,length+2))
    return Q(total,SCALE)+remainder


def dickman_gap():
    # Monotonicity in u*rho(u)=integral_{u-1}^u rho(t) dt.
    mesh = 10_000
    block = [SCALE]*mesh
    window = sum(block)
    for i in range(mesh+1,6*mesh+1):
        upper = ceil_div(window,i)
        slot = (i-1) % mesh
        window += upper-block[slot]
        block[slot] = upper
    return 2*EXP_GAMMA_UPPER*Q(upper,SCALE*7)


def wheels():
    seen = set()
    for n in range(210):
        if n % 6 != 4:
            continue
        forced = n % 30 in (4,16,28)
        b = (1397 if forced else 1061) if n % 7 not in (2,4) else (3797 if forced else 3461)
        g = (b+8)//5 if forced else b+8
        assert b % 8 == 5 and gcd(b*(b+2)*(b+6)*g*(n-b)*(n-b+2),210) == 1
        assert (b+8) % 5 == 0 if forced else (b+8) % 5 != 0
        if forced:
            assert (b+8) % 25 != 0
        seen.add(b)
    assert seen == {1397,3797,1061,3461}
    return sorted(seen)


def mod8_colors():
    units = (1,3,5,7)
    for n_factors in range(1,29):
        for n_inert in range(n_factors+1):
            counts = {1:1}
            for i in range(n_factors):
                choices = (5,7) if i < n_inert else (1,3)
                updated = dict.fromkeys(units,0)
                for residue,count in counts.items():
                    for color in choices:
                        updated[residue*color % 8] += count
                counts = updated
            expected = 0 if n_inert % 2 else 2**(n_factors-1)
            assert counts[3] == expected
    assert {(a,b) for a in units for b in units if a <= b and a*b % 8 == 7} == {(1,7),(3,5)}


def main():
    verify_constants()
    mod8_colors()
    start, high = signed_start(Window(A,B0,B,D-7*V,DS,4))
    middle_cost = middle()
    inert, split = reverse()
    gap = dickman_gap()
    assert gap < Q(".00001003")
    # G_2 is monotone in both the common radius and the split root cutoff.
    denominator = shared_denominator(4000, Q(".2499"), Q(".036"))[0]
    angles = angular_tail(V,22)
    rank_fee = EXP_GAMMA_UPPER*V*angles/denominator
    signed = (Q(start-middle_cost-inert-split,SCALE)-Q(high,SCALE)*gap-rank_fee-Q("0.000001"))/2
    maximum = Q(".264")
    shortfall = 4*maximum-1
    smooth_fee = Q(2,1)/(D-2*V) * shortfall**3/(8*factorial(4)*6*maximum**4*(1-shortfall/maximum))
    eps = Q(".0000005")
    # exp(2.66) > (.5+eps)/a; the sum bounds the central strip on all ranks 2..4.
    assert sum(Q("2.66")**k/factorial(k) for k in range(21)) > (Q(".5")+eps)/A
    assert (1+Q("2.66")+Q("2.66")**2/2)/((D-2*V)*Q(".2499")) < 58
    assert Q(".25")-eps**2 > Q(".2499")
    geometric_net = signed-(smooth_fee+58*eps)/2
    for name,value in (("start",Q(start,SCALE)),("start upper",Q(high,SCALE)),
                       ("middle",Q(middle_cost,SCALE)),("two inert",Q(inert,SCALE)),
                       ("split rank",Q(split,SCALE)),("linear gap",gap),
                       ("G2 lower",denominator),("rank angular sum",angles),
                       ("raw rank >=22 fee",rank_fee),("signed net lower",signed),
                       ("max-factor fee",smooth_fee),("signed geometric net lower",geometric_net)):
        # Both endpoints below are exact decimal enclosures.
        print(name, value*10**12//1, ceil(value*10**12), "in units 1e-12")
    print("mod 4200 wheels:",wheels())
    assert signed > Q(".000104305795") and geometric_net > Q(".000010105605")


if __name__ == "__main__":
    main()
