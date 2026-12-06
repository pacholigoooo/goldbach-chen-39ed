"""Outward integer enclosures for the six-factor signed rough-composite estimate."""

from array import array
from fractions import Fraction as Q

from CheckFees import log_bounds
from CheckMarkedRoughComposite import sorted_product_upper
from CheckRoughPrimeMobius import outward_decimal


THETA = Q(499, 1000)
S = Q(32, 5)
A = THETA/S
D = Q(7, 5)
SCALE = 10**16


def ceil_ratio(n, d):
    return -(-n//d)


def dickman_and_tag(grid, first=Q(1), last=D):
    assert first*grid == int(first*grid) and last*grid == int(last*grid)
    top = int(S*grid)
    rho = [SCALE]*(top+1)
    total = grid*SCALE
    for m in range(grid+1, top+1):
        rho[m] = ceil_ratio(total, m)
        total += rho[m]-rho[m-grid]
    base = 2*Q(rho[top-grid], SCALE)/THETA
    tag_sum = 0
    for m in range(int(first*grid)+1, int(last*grid)+1):
        tag_sum += ceil_ratio(2*grid*A.denominator*rho[top-grid-m],
                              A.numerator*(m-1)*(top-m))
    return base, Q(tag_sum, SCALE)


def tail(grid):
    # Only two consecutive degrees and the nonzero part of each class are stored.
    top = Q(grid)/A
    limit = ceil_ratio(top.numerator, top.denominator)
    last_floor = limit if top == limit else limit-1
    middle = int(D*grid)
    def value(band, k):
        offset, values = band
        return values[k-offset] if k >= offset else 0

    unit = (0, array('q', [SCALE])*(limit+1))
    blank = (limit+1, ())
    low, high = [unit], [unit]
    result = Q(0)
    for j in range(1, int(1/A)+1):
        lo_new, hi_new = [], []
        mass = Q(0)
        angle_upper, cancelled_lower = 0, 0
        for h in range(j+1):
            a_lo = low[h-1] if 1 <= h <= len(low) else blank
            a_hi = high[h-1] if 1 <= h <= len(high) else blank
            b_lo = low[h] if h < len(low) else blank
            b_hi = high[h] if h < len(high) else blank
            threshold = h*grid+(j-h)*middle
            xlo = array('q', [0])*max(0, limit-threshold+1)
            xhi = array('q', [0])*max(0, limit-threshold+1)
            # Both cumulative small/large-labelled volumes vanish below this point.
            for m in range(threshold+1, limit+1):
                pos = m-threshold
                if h == j and m-1 >= j*middle:
                    xhi[pos], xlo[pos] = xhi[pos-1], xlo[pos-1]
                    continue
                i, v = m-grid, m-middle
                small_hi = value(a_hi, i)-value(a_lo, v-1)
                small_lo = value(a_lo, i-1)-value(a_hi, v)
                top_hi = small_hi+value(b_hi, v)
                top_lo = max(0, small_lo+value(b_lo, v-1))
                xhi[pos] = xhi[pos-1]+ceil_ratio(top_hi, m-1)
                xlo[pos] = xlo[pos-1]+top_lo//m
            lo_new.append((threshold, xlo))
            hi_new.append((threshold, xhi))
            if top > threshold and not (j == h and top > j*middle):
                upper = (value(a_hi, limit-grid)-value(a_lo, last_floor-middle)
                         +value(b_hi, limit-middle))
                assert upper >= 0
                angle_upper += upper
                lower = (value(a_lo, last_floor-grid)-value(a_hi, limit-middle)
                         +value(b_lo, last_floor-middle))
                if h == 3:
                    cancelled_lower = max(0, lower)
                if j == 2:
                    b = A*D
                    expected = (1-b)/b if h == 0 else b*(1-A)/(A*(1-b))
                    log_lo, log_hi = log_bounds(expected)
                    assert Q(lower, SCALE) <= log_lo <= log_hi <= Q(upper, SCALE)
                if j >= 7:
                    mass += abs(1-Q(h, 3))*Q(upper, SCALE)
        if j >= 7:
            result += mass
        if 4 <= j <= 6:
            fraction = Q(cancelled_lower, angle_upper)
            print(f'k={j}, h=3 bare angular fraction >= {outward_decimal(fraction, upper=False)}')
            minimum = {4: Q('.0078317'), 5: Q('.0527766'), 6: Q('.1795898')}
            assert fraction > minimum[j]
        low, high = lo_new, hi_new
    return result


def debit_inner_semiprimes(grid, base_cost):
    first, last = Q(11, 8), Q(139, 100)
    u, v = A*first, A*last
    _, tag_fee = dickman_and_tag(grid, first, last)
    # Release one factor in the collar. There are at least six rough primes left.
    angles = sorted_product_upper(A/(1-u), grid=4096)
    rest = sum(value for k, value in angles.items() if k >= 6)
    intensity = rest*log_bounds(v*(1-u)/(u*(1-v)))[1]
    total = base_cost+Q(2,3)*(tag_fee+2/Q('.498')*intensity)
    left_margin = Q(1,21)-total/Q('.14655')
    print(f'semiprime collar=[{u},{v}], width={v-u}, tag <= {outward_decimal(tag_fee)}, '
          f'high mark intensity <= {outward_decimal(intensity)}')
    print(f'collar total <= {outward_decimal(total)}, '
          f'remaining per actual stock >= {outward_decimal(left_margin, upper=False)}')
    assert tag_fee < Q('.00026092753') and intensity < Q('.00026689905')
    assert total < Q('.00690456') and v-u == Q(1497, 1280000)
    assert Q(1,21)-Q('.00690456')/Q('.14655') > Q('.00050502')


def main(grid=20000):
    assert grid % 5 == 0 and S*grid == int(S*grid) and D*grid == int(D*grid)
    base, tag = dickman_and_tag(grid)
    charged = tail(grid)
    net = base+tag/3+2/Q('.498')*charged
    relative = net/Q('.13087250')
    print(f'grid={grid}, a={A}, b={A*D}, base <= {outward_decimal(base)}, '
          f'tag/3 <= {outward_decimal(tag/3)}, charged angular mass <= {outward_decimal(charged)}')
    print(f'combined <= {outward_decimal(net)}, per actual G stock <= {outward_decimal(relative)}')
    assert base < Q('.00046016218') and tag/3 < Q('.00167527714')
    assert charged < Q('.00096626006') and net < Q('.00601601')
    cost = Q('.00601601')
    local_margin = Q(1,21)-cost/Q('.13087250')
    joint_margin = Q(1,21)-cost/Q('.14655')
    assert local_margin > Q('.00165056') and joint_margin > Q('.00656814')
    assert (joint_margin-Q('.004'))/2 > Q('.001284')
    debit_inner_semiprimes(grid, cost)
    return net, relative


if __name__ == '__main__':
    main()
