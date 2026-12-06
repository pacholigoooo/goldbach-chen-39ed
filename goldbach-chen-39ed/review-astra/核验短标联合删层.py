"""两种短标截断的独立有限核验。所有比较均用整数或有理数。"""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial, prod


def exponential_interval(x, degree=55):
    terms = [x**i / factorial(i) for i in range(degree + 1)]
    first_omitted = terms[-1] * x / (degree + 1)
    ratio = x / (degree + 2)
    assert 0 <= ratio < 1
    return sum(terms), sum(terms) + first_omitted / (1 - ratio)


def upper_decimal(number, places=12):
    unit = 10**places
    scaled = -((-number * unit) // 1)
    return f"{scaled // unit}.{scaled % unit:0{places}d}"


def prefix(j, n):
    return sum((-1) ** k * comb(n, k) for k in range(j + 1))


def check_finite_identities():
    for j in range(1, 13):
        assert prefix(j, 0) == 1
        for n in range(1, 39):
            assert prefix(j, n) == (-1) ** j * comb(n - 1, j)
            if j % 2:
                assert 0 <= -prefix(j, n) <= comb(n, j + 1)
    primes = (11, 13, 17)
    for marks in combinations(primes, 2):
        modulus = prod(marks)
        for roots in ((-8, -6), (-2, 0)):
            choices = list(product(roots, repeat=len(marks)))
            classes = [
                [x for x in range(modulus) if all(x % p == a % p for p, a in zip(marks, xs))]
                for xs in choices
            ]
            assert all(len(solutions) == 1 for solutions in classes)
            assert len({solutions[0] for solutions in classes}) == 2 ** len(marks)
    for u in range(3, 400, 2):
        w = 5 * u - 2
        for q, roots in ((w - 6, (-8, -6)), (w, (-2, 0))):
            for p in primes:
                for value, root in zip((u, w), roots):
                    assert (value % p == 0) == ((q - root) % p == 0)


def coarse_constants():
    # gamma <= H_n - log(n) - 1/(2(n+1)), by the integral remainder.
    n = 64
    exponent = sum(Q(1, i) for i in range(1, n + 1)) - Q(1, 2 * (n + 1))
    gamma_exp_upper = Q(891, 500)
    assert exponential_interval(exponent)[1] / n < gamma_exp_upper
    assert exponential_interval(Q(694, 1000))[0] > 2
    return gamma_exp_upper


def reverse_price(j, mu, tags, sharpen, gamma_upper):
    tau = Q(1, 100000)
    gap = Q(24999, 100000) - Q(92, 1000)
    exp_lo, exp_hi = exponential_interval(mu)
    inv_upper = 1 / exp_lo
    h = j + int(sharpen)
    tail = 1 - sum(mu**k / factorial(k) for k in range(h)) / exp_hi
    if sharpen:
        tail /= 1 - (j + 1) * tau
    # c <= tau suffices in the denominator of the double-high price.
    zero = gamma_upper * inv_upper**2 / (gap - tau)
    mixed = gamma_upper * inv_upper * tail / (gap - tau)
    high = gamma_upper * tail * mu**tags / (
        (gap - tags * tau / 2 - tau) * factorial(tags) * comb(j + 1, tags)
    )
    return (1 if sharpen else 2) * zero + 2 * mixed + high


def forward_price(gamma_upper):
    mu, tau, a = Q(11, 5), Q(1, 100000), Q(92, 1000)
    j, cutoff = 4, 12
    radius = Q(249, 1000)
    assert (Q(49998, 100000) - 2 * cutoff * tau) / 2 > radius > 2 * a
    p_lower = (3 - 2 * Q(694, 1000)) / gamma_upper - 2 * tau / (radius - 2 * a)
    assert p_lower > Q(904, 1000)
    inv_upper = 1 / exponential_interval(mu)[0]
    marginal = inv_upper * (1 + sum(
        mu**k / factorial(k) for k in range(j + 1, cutoff)
    )) + mu**cutoff / factorial(cutoff)
    price = Q(10, 9) * marginal**2
    assert price < Q(37342, 1000000)
    assert Q(47712, 10**6) - price > Q(10370, 1000000)
    return price


def true_left_bound():
    t, mu = 256, 4
    y = Q(1, t**2)
    exp_lo, exp_hi = exponential_interval(Q(mu))
    assert 50 < exp_lo < exp_hi < 55
    signed_support = (t - 1) * y
    rounding_power = t * y + 2064 * y / exp_lo
    abs_error = 8 * (2 * exp_hi * t**2) ** 6 * Q((2 * mu) ** t, factorial(t))
    assert signed_support < Q(1, 250) and rounding_power < Q(1, 200)
    assert abs_error < Q(1, 10**233)
    assert Q(4, 1050) * (Q(7, 8) - Q(5, 6)) == Q(1, 6300)
    assert abs_error / (8 * 6300) < Q(4033, 10**242)
    return rounding_power


if __name__ == "__main__":
    check_finite_identities()
    gamma_bound = coarse_constants()
    plain = reverse_price(9, Q(39, 10), 7, False, gamma_bound)
    tight = reverse_price(7, Q(159, 50), 5, True, gamma_bound)
    assert plain < Q(23, 1000) and tight < Q(44, 1000)
    print("degree 9 reverse <=", upper_decimal(plain))
    print("degree 7 reverse <=", upper_decimal(tight))
    print("degree 4 forward <=", upper_decimal(forward_price(gamma_bound)))
    print("t=256 rounding exponent <=", upper_decimal(true_left_bound()))
    print("t=256: normalized limiting error < 10^-233; on the fixed wheel < 4.033e-239")
