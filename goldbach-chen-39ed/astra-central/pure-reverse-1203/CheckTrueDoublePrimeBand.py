"""Outward rational bounds for the true p=r*s strip, the physical signs, and the angle cap."""

from fractions import Fraction as Q
from itertools import combinations

from CheckFees import log_bounds
from CheckLeftChenSwitch import decreasing_integral, forward, triple_kernel, triple_mass
from CheckRoughPrimeMobius import outward_decimal


THETA = Q('.499')
R0, R1 = Q('.08'), Q('.10')
W0, W1 = Q('.10'), Q(1, 3)-Q('.0001')
STOCK = Q('.0541')


def stock_and_price():
    intensity = log_bounds(R1*(1-R0)/(R0*(1-R1)))
    cost = tuple(2*x/THETA for x in log_bounds(R1*(THETA-R0)/(R0*(THETA-R1))))
    positive = forward(W0, W1)
    all_high = triple_mass(W1, 1024)
    one_low = decreasing_integral(lambda x: triple_kernel(x, W1), W0, W1, 4096)
    negative = all_high[1]+one_low[1]/2
    stock = intensity[0]*positive[0]-cost[1]*negative
    assert stock > Q('.0542') and stock/2 > Q('.0271') and cost[1] < Q('1.0904')
    print(f'I >= {outward_decimal(intensity[0], False)}, reverse cost <= {outward_decimal(cost[1])}')
    print(f'forward >= {outward_decimal(positive[0], False)}, J0+J1/2 <= {outward_decimal(negative)}')
    print(f'true P2 stock >= {outward_decimal(stock, False)}, '
          f'negative physical terms >= {outward_decimal(stock/2, False)}')
    return cost[1]


def check_critical_sign(price):
    # At S1 >= T/3 - 10^-6 Z the rigorous lower bound for D/Z exceeds .036.
    assert Q(2, 3)*STOCK-Q('.000001')/2 > Q('.036')
    gain = Q(0)
    for j in range(1, 84):
        l, r = Q(j-1, 10000), Q(j, 10000)
        upper = price*log_bounds((Q(1, 2)+r)/(Q(1, 2)-r))[1]
        gain += 2*(r*r-l*l)*max(0, Q('.036')-upper)
    assert gain > Q('.00000160')
    assert gain-Q(3, 4)*Q('.000002') > Q('.0000001')
    assert Q(3, 4)*Q('.0180')-STOCK/4 == -Q('.000025')
    print(f'critical signed angular gain >= {outward_decimal(gain, False)}')


def check_complementary_m():
    ratios = [Q(i, 1000) for i in range(100, 501)]
    for y in ratios:
        # d=b (the larger prime) is always retained. If d=l is near the cutoff,
        # only use d=b. The test deliberately leaves a fixed safety interval.
        real_terms = -(1-y)**2
        if y >= Q('.13'):
            real_terms -= y*y
        assert real_terms <= -Q(1, 2)
        g = 2*y*(1-y)
        assert g == Q(1, 2)-2*(Q(1, 2)-y)**2
        assert g >= Q('.18')
    # Möbius regrouping with nonuniform steps. For t^k the k-th difference is
    # k! times the product of the k backward steps, independent of the base.
    steps = (Q(1, 31), Q(2, 41), Q(1, 47), Q(3, 59), Q(1, 67))
    base = Q(11, 13)
    for k in range(1, len(steps)+1):
        for degree in range(k+1):
            actual = sum((-1)**size*(base-sum(group))**degree
                         for size in range(k+1) for group in combinations(steps[:k], size))
            expected = Q(1)
            for i, step in enumerate(steps[:k], 1):
                expected *= i*step
            assert actual == (expected if degree == k else 0)
    check_pairs = 0
    for n in range(80, 116):
        for t in (7, 11, 13, 17, 31):
            if (n+10) % t == 0:
                continue
            for cofactor in range(1, 80):
                labels = [a for a in range(20, 20+t) if (n+10-a*cofactor) % t == 0]
                assert len(labels) <= 1
                check_pairs += 1
    print(f'complementary signs and finite differences verified, {check_pairs} fixed-label fibers')


if __name__ == '__main__':
    check_critical_sign(stock_and_price())
    check_complementary_m()
