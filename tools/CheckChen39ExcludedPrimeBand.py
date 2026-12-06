"""Outward bounds for a rough number with no prime factor in a prescribed band."""

from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb, factorial, gcd, prod

from CheckChen39SiftedParity import dickman_interval


THETA = Q(499, 1000)
REVERSE = Q(498, 1000)
V_FLOOR = Q(14655, 100000)


def log_ratio_upper(upper, lower):
    x = (upper - lower) / (upper + lower)
    terms = 6
    assert 0 <= x < 1
    return 2 * (sum(x**(2*i+1) / (2*i+1) for i in range(terms))
                + x**(2*terms+1) / ((2*terms+1) * (1-x*x)))


def gap_fees(a, b, c, cells=12):
    width = (c-b) / cells
    endpoint = [b + (i+1)*width for i in range(cells)]
    masses = [log_ratio_upper(v, v-width) for v in endpoint]

    @cache
    def gap(level):
        assert level / a > 2
        _, upper = dickman_interval(16384, level/a-1, 10**21)
        return 2*upper / level

    # In distinct or repeated bins, pass from ordered distinct primes to
    # unordered marks by 1/k!. Diagonals can be added for an upper bound.
    zero = gap(THETA)
    one = sum(m * gap(THETA-v) for v, m in zip(endpoint, masses))
    two = sum(masses[i]*masses[j]*gap(THETA-endpoint[i]-endpoint[j])
              for i, j in product(range(cells), repeat=2)) / factorial(2)
    upper_level = min(THETA-3*c, 3*a)
    three = 2 / upper_level * log_ratio_upper(c, b)**3 / factorial(3)
    assert 2*c < Q(1, 4) and 2*c+2*a < THETA
    assert 3*c < Q(1, 3) and 3*c+upper_level <= THETA
    return zero, one, two, three


def band_free_tail(a, b, c, last_retained, grid=320000, scale=10**21):
    """Bound the simplex density with every coordinate outside (b,c].

    At each integration cell use opposite endpoints and opposite enclosing
    arrays for the subtracted volume. All endpoints must lie on this grid.
    """
    shifts = [x*grid for x in (a, b, c)]
    assert all(x.denominator == 1 for x in shifts)
    left, middle, right = map(int, shifts)
    low = [scale]*(grid+1)
    high = low.copy()

    def value(values, index):
        return values[index] if index >= 0 else 0

    tail = Q(0)
    densities = {}
    for k in range(1, int(1/a)+1):
        # t=1 on the boundary of a k-dimensional product.
        lower = max(0, low[grid-left]-high[grid-middle]+low[grid-right])
        upper = high[grid-left]-low[grid-middle]+high[grid-right]
        assert 0 <= lower <= upper
        densities[k] = Q(lower, scale), Q(upper, scale)
        if k > last_retained:
            tail += Q(upper, scale)
        new_low = [0]*(grid+1)
        new_high = [0]*(grid+1)
        for i in range(k*left+1, grid+1):
            # On [(i-1)/grid,i/grid] all three input volumes increase.
            d_low = (value(low, i-1-left) - value(high, i-middle)
                     + value(low, i-1-right))
            d_high = (value(high, i-left) - value(low, i-1-middle)
                      + value(high, i-right))
            new_low[i] = new_low[i-1] + max(0, d_low)//i
            new_high[i] = new_high[i-1] + (max(0, d_high)+i-2)//(i-1)
        low, high = new_low, new_high

    # For two factors only the small coordinate can lie in this band.
    # The exact integral for the retained density is log((1-a)b(1-c)/(a c(1-b))).
    ratio = (1-a)*b*(1-c)/(a*c*(1-b))
    # Subdivide the positive log to get matching tight bounds even for large ratios.
    parts = 128
    points = [1+(ratio-1)*i/parts for i in range(parts+1)]
    upper_log = sum(log_ratio_upper(hi, lo) for lo, hi in zip(points, points[1:]))
    def log_lower(hi, lo):
        x = (hi-lo)/(hi+lo)
        return 2 * sum(x**(2*i+1)/(2*i+1) for i in range(6))
    lower_log = sum(log_lower(hi, lo) for lo, hi in zip(points, points[1:]))
    assert densities[2][0] <= lower_log <= upper_log <= densities[2][1]
    return tail, densities


def ceiling(value):
    return (value*10**9).__ceil__()


def check_integer_rows():
    from CheckChen39CompanionFibers import ROWS, TAG, X, certified_arithmetic, check_rows

    check_rows()
    _, integer = certified_arithmetic()
    one = (10000019,)
    three = (10000079, 10000103, 10000121)
    outside = (1000000007,)
    targets = [
        (15800000000000000000000000000000000000000000000284378096428607595256556, one, outside),
        (15800000000000000000000000000000000000000000013387444893277989338501606, outside, one),
        (15900000000000000000000000000000103938984336938918567900552109656723206, three, outside),
        (15800000000000000000000000000000284379439355626966161203265970590076556, outside, three),
    ]
    signed_triples = set()
    for target, plus, minus in targets:
        assert X+X//2 < target <= 2*X and target % 30 == 16
        for factors, (_, v, _, _), sign in zip((plus, minus), (ROWS[1], ROWS[3]), (1, -1)):
            p = target-v
            s, rem = divmod(p, prod(factors))
            w, rem_w = divmod(p+2, 5)
            assert rem == rem_w == 0 and X < 2*p <= 2*X and w % 210 == 11
            assert (v+8) % TAG == 0 and gcd(w, v) == 1
            assert gcd(p, v*(v+2)*(v+6)*(v+8)) == 1
            fs = (*factors, s)
            assert fs == tuple(sorted(set(fs))) and all(integer(f).is_prime() for f in (*fs, w))
            for a, c in ((71, 110), (85, 104)):
                assert fs[0]**1000 >= X**a
                hits = sum(f**10 > X and f**1000 <= X**c for f in fs)
                assert hits == (0 if factors == outside else len(factors))
                if hits == 3:
                    signed_triples.add(sign*(1-hits+comb(hits, 2)))
    assert signed_triples == {-1, 1}
    print('8 true rows at 4 original targets; both signs attain the cubic remainder')


def check():
    for j in range(30):
        no_hit = int(j == 0)
        polynomial = 1-j+comb(j, 2)
        assert 0 <= polynomial-no_hit <= comb(j, 3)
        for prime, two in product((Q(0), Q(1), Q(1, 4)), repeat=2):
            g = two-prime
            assert -two*comb(j, 3) <= g*(no_hit-polynomial) <= prime*comb(j, 3)
    cases = [
        (Q('.071'), Q('.100'), Q('.110'), 7, Q('1.10'), Q('.015'), Q('.00448')),
        (Q('.085'), Q('.100'), Q('.104'), 6, Q('1.15'), Q('.003'), Q('.00947')),
    ]
    for a, b, c, last, ratio, allowance, fee_ceiling in cases:
        assert 1-last*a < Q(2, 3)
        fees = gap_fees(a, b, c)
        tail, _ = band_free_tail(a, b, c, last)
        price = max(2/REVERSE, 1/REVERSE+2)
        total = sum(fees) + price*tail
        assert total < fee_ceiling, (last, float(total), float(fee_ceiling))
        margin = ((ratio-1)/(ratio+1)-fee_ceiling/V_FLOOR-allowance)/2
        assert margin > Q(1, 1000)
        print(f'a={a}, banned=({b},{c}], retained orders=2..{last}')
        print('  ceilings in billionths for 0,1,2,3 marks:', *(ceiling(f) for f in fees))
        print('  banned-band-free angular tail:', ceiling(tail),
              ' high-factor debit:', ceiling(price*tail), ' total:', ceiling(total))
        print('  rational lower margin after fee ceiling and signed allowance:',
              margin, f'({float(margin):.8f})')
    check_integer_rows()


if __name__ == '__main__':
    check()
