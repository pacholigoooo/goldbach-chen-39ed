from fractions import Fraction as Q
from math import factorial

def exp_lower(x, end):
    return sum(x**j / factorial(j) for j in range(end + 1))

kappa = Q(1, 454400)
assert kappa == Q(1, 400 * 8 * (140 + 2))
assert 168 - 280 * Q(693, 1000) < -25
assert exp_lower(Q(5, 2), 5) > 10
assert 6 * Q(1, 10**10) / ((Q(27, 8)) * kappa) < Q(81, 10**6)
assert exp_lower(Q(39, 4), 18) > Q(454400, 27)
ratio = (1 + Q(1, 10**4)) * Q(39, 4)**4 / (24 * 23 * 22 * 21)
assert ratio < Q(3544, 100000)
net = Q(357, 10000) - Q(81, 10**6) - Q(3544, 100000)
assert net > Q(1, 10000)
print("four-mark debit <", Q(3544, 100000))
print("reserved net margin =", net)

a = Q(417, 40)
h = Q(347, 500)
assert exp_lower(a, 22) > Q(908800, 27)
assert exp_lower(h, 7) > 2
assert Q((37 - 27) * 36 * 35 * 34, 24) == 17850
product_ratio = (1 + Q(1, 10**4)) * (a**4 + 4*h*a**3) / (24 * 17850)
assert product_ratio < Q(3492, 100000)
product_net = Q(357, 10000) - Q(81, 10**6) - Q(3492, 100000)
assert product_net > Q(1, 2000)
print("product-mark debit <", Q(3492, 100000))
print("reserved product-mark net margin =", product_net)

assert Q(35 * 34 * 33 * 32 * 31, 120 * 7) == 46376
five_ratio = (1 + Q(1, 10**4)) * (a**5 + 5*h*a**4) / (120 * 46376)
assert five_ratio < Q(295, 10000)
five_net = Q(357, 10000) - Q(81, 10**6) - Q(295, 10000)
assert five_net > Q(1, 200)
print("five-mark debit <", Q(295, 10000))
print("reserved five-mark net margin =", five_net)
