"""Outward two-mother companion prices in the fixed-norm P4 unit."""

from fractions import Fraction as Q
from functools import cache
from math import ceil, comb, factorial, floor, isqrt, prod


N = 12800
SCALE = 10**18
ETA = Q('.000006')


def log_interval_upper(u):
    power = 0
    while u > 2:
        u /= 2
        power += 1

    def log_near_one(x):
        z = (x - 1) / (x + 1)
        return 2 * sum(z**(2*i+1) / (2*i+1) for i in range(10)) + 2*z**21/(21*(1-z*z))

    return power * log_near_one(Q(2)) + log_near_one(u)


def convolution(u, v):
    width = ((sum(u)*sum(v)).bit_length() + 7) // 8

    def packed(poly):
        coefficients = b''.join(coef.to_bytes(width, 'little') for coef in poly)
        return int.from_bytes(coefficients, 'little')

    product = packed(u) * packed(v)
    raw = (product % (1 << (8*N*width))).to_bytes(N*width, 'little')
    return [ceil(Q(int.from_bytes(raw[i:i+width], 'little'), SCALE))
            for i in range(0, N*width, width)]


def moments(k_max):
    result = [Q(1)]
    for k in range(1, k_max+1):
        result.append(sum(comb(k-1, j-1)*result[k-j]/(2*j) for j in range(1, k+1)))
    return result


MOMENTS = moments(8)
COEFS = [Q(comb(2*j, j), 4**j) for j in range(8)]


def sqrt_expectation_lower(y):
    power = y
    subtotal = Q(1)
    bounds = []
    for j in range(1, 8):
        subtotal -= (COEFS[j-1] - COEFS[j]) * MOMENTS[j] * power
        power *= y
        bounds.append(subtotal - COEFS[j]*MOMENTS[j+1]*power)
    lower = max(bounds)
    assert lower > 0
    return lower


def recip_sqrt_upper(square):
    return Q(SCALE, isqrt(floor(square*SCALE**2)))


@cache
def price(upper):
    radius = (Q('.9997') - upper) / 2
    cutoff = min(Q('.036'), radius/2)
    integer_price = Q('.998') * recip_sqrt_upper(cutoff*(radius - cutoff/2)**3)

    radius = (Q('.4998') - upper) / 2
    if radius <= 0:
        return integer_price

    prices = [integer_price]
    for ratio in map(Q, ('.60', '.65', '.70', '.75')):
        cutoff = min(Q('.036'), ratio*radius)
        probability = sqrt_expectation_lower(cutoff/radius)
        prices.append(Q('.665') * recip_sqrt_upper(cutoff*radius*probability**2))
    return min(prices)


def fee(poly, rank, marked, cut):
    cut = Q(cut)
    assert marked < rank*cut
    total = sum(price(min(Q(i+marked, N), cut)) * Q(poly[i], SCALE) * (1-Q(i,N)/cut)
                for i in range(ceil(N*cut)))
    return total / ((1-marked/(rank*cut))*prod(range(rank-marked+1, rank+1)))


def verify_normalizations():
    gamma_lower = sum(Q(1, n) for n in range(1, 2501)) - log_interval_upper(Q(2501))
    assert gamma_lower > Q('.577')
    exp_gamma_lower = sum(Q('.577')**n / factorial(n) for n in range(9))

    for exponent, mass, exp_upper, limit in [
        (Q('3.31'), Q('3.30'), 28, Q('5e-8')),
        (Q('4.41'), Q('4.40'), 83, Q('.001')),
    ]:
        partial_exp = sum(exponent**n / factorial(n) for n in range(20))
        exp_tail = exponent**20 / factorial(20) / (1 - exponent/21)
        assert partial_exp + exp_tail < exp_upper
        block_tail = exp_upper*mass**21 / factorial(21) / (1 - mass**2/(22*23))
        assert block_tail < limit

    assert Q(22, 7)/4/exp_gamma_lower * (1 + Q('1e-7'))**2 < Q('.665')**2
    assert Q(22, 7)*Q(9, 16)/exp_gamma_lower * (1 + Q('.001'))**2 < Q('.998')**2


def main():
    verify_normalizations()
    specifications = [(28, 15, '.692'), (31, 19, '.756'), (32, 20, '.77')]
    bins = [ceil(SCALE*log_interval_upper(Q(i+1)/max(Q(i), N*ETA))) for i in range(N)]
    polynomials = {1: bins}
    for j in range(2, max(marked for _, marked, _ in specifications)+1):
        polynomials[j] = convolution(polynomials[j-1], bins)

    prices = [ceil(fee(polynomials[marked], rank, marked, cut)*10**9)
              for rank, marked, cut in specifications]
    assert prices[0] + prices[1] <= 3215444
    for row, bound in zip(specifications, prices):
        print(row, bound)
    print('combined at ranks 28 and 31:', prices[0] + prices[1])
    print('combined at ranks 28 and 32:', prices[0] + prices[2])


if __name__ == '__main__':
    main()
