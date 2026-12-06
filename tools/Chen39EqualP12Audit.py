"""Independent rational audit of the reverse-debit components of EqualP12."""

from fractions import Fraction as Q
from math import factorial


A0 = Q(21, 200)
C0 = Q(33, 10000)
LEVEL = Q(24999, 50000)
MARK_TOP = Q(29, 100)
PAIR_TOP = Q(1249, 2500)
EULER_HI = Q(17810724185, 10**10)
UNIT = 10**14


def ceil_scaled(value, scale=UNIT):
    return -((-value.numerator * scale) // value.denominator)


def log_small(x, terms=12):
    assert 1 <= x <= Q(9, 4)
    t = (x - 1) / (x + 1)
    z = t * t
    power = t
    low = Q(0)
    for j in range(terms):
        low += 2 * power / (2 * j + 1)
        power *= z
    return low, low + 2 * power / ((2 * terms + 1) * (1 - z))


def log_upper(x):
    twice = 0
    while x > 2:
        x /= 2
        twice += 1
    return twice * log_small(Q(2))[1] + log_small(x)[1]


def monotone_integral_upper(f, lo, hi, bins):
    width = (hi - lo) / bins
    return Q(sum(ceil_scaled(width * f(lo + i * width)) for i in range(bins)), UNIT)


def cubic_and_quartic_upper():
    a, l = A0, MARK_TOP
    j1 = monotone_integral_upper(
        lambda x: log_small((1 - x - l) / l)[1] / (x * (1 - x)),
        a, l, 2**14
    )
    j0 = monotone_integral_upper(
        lambda x: log_small((1 - 2 * x) / x)[1] / (x * (1 - x)),
        l, Q(1, 3), 2**13
    )
    j4 = (1 - a - 3*l)**3 / (36*a*l**3)
    return EULER_HI*a/(LEVEL-4*C0) * (j1 + 2*j0 + j4)


def near_square_upper():
    b = PAIR_TOP
    area = (Q(1, 2) - b) / (b * (1-b))
    return 2*EULER_HI*A0*area/(LEVEL-4*C0)


def dickman_weighted_lower(d, grid=4096):
    assert 2 < d < 3
    # rho = 1 on [0,1], and rho = 1-log x on [1,2].
    integral = (d - Q(1, 2)) * UNIT
    h = Q(1, grid)
    for k in range(grid):
        x = 1 + k*h
        rho_low = 1 - log_small(x + h)[1]
        area = h*(d-x-h/2)
        integral += (area*rho_low*UNIT).__floor__()
    # From 2 onwards subtract an upper left sum for (1-log(x-1))/x.
    rho = ((1-log_small(Q(2))[1])*UNIT).__floor__()
    for k in range(((d-2)*grid).__ceil__()):
        x = 2 + k*h
        y = min(d, x+h)
        dx = y-x
        debit = dx*(1-log_small(x-1)[0])/x
        rho -= ceil_scaled(debit)
        assert rho > 0
        integral += (dx*(d-(x+y)/2)*rho).__floor__()
    return integral / UNIT


def companion_tail_upper(mesh=4096):
    c = C0
    max_order = 30
    step = Q(1, mesh)
    weights = []
    max_bin = ((1-2*c)*mesh).__floor__()
    for k in range(max_bin + 1):
        lo = c + k*step
        hi = lo + step
        # Exact outward Simpson weight for 1/x on this interval.
        weight = step*(1/lo + 4/((lo+hi)/2) + 1/hi)/6
        weights.append(ceil_scaled(weight))
    width = ((sum(weights)**max_order).bit_length() + 7)//8 + 1
    radix = 1 << (8*width)
    polynomial = int.from_bytes(b"".join(w.to_bytes(width, "little") for w in weights), "little")
    packed = 1
    total = Q(0)
    for n in range(1, max_order+1):
        cap = ((1-(n+1)*c)*mesh).__floor__()
        packed = packed*polynomial & ((1 << (8*width*(cap+1)))-1)
        if n >= 12:
            # Modulo the radix minus one, a packed coefficient vector reduces
            # to the sum of its coefficients. That sum is below radix minus one.
            total += Q(packed % (radix - 1), UNIT**n * factorial(n))
    full_log = log_upper(1/c)
    assert full_log < max_order + 2
    total += full_log**(max_order+1)/(
        factorial(max_order+1)*(1-full_log/(max_order+2))
    )
    return total


def companion_debits_upper():
    a, c, radius = A0, C0, LEVEL/2
    j = companion_tail_upper()
    i = dickman_weighted_lower((radius-c)/a)
    weak = EULER_HI**2*c/(a*i)
    strong = 2*EULER_HI**2*a*c/(radius-c)**2
    print("tail angle upper", Q(ceil_scaled(j), UNIT), flush=True)
    print("Dickman integral lower", Q((i*UNIT).__floor__(), UNIT), flush=True)
    return (weak+strong)*j


def audit():
    # Forward terms are outward values from the independently rerun
    # original forward recurrence, kept separate from these reverse debits.
    main = Q("0.9936103731435")
    mark = Q("0.659355840932")
    cube = cubic_and_quartic_upper()
    print("three- and four-prime debit upper", Q(ceil_scaled(cube), UNIT), flush=True)
    pair = near_square_upper()
    print("near-square debit upper", Q(ceil_scaled(pair), UNIT), flush=True)
    companion = companion_debits_upper()
    print("two whole-companion debits upper", Q(ceil_scaled(companion), UNIT), flush=True)
    net = main-mark-cube-pair-companion
    print("net lower", Q((net*UNIT).__floor__(), UNIT), flush=True)
    assert net > Q("0.00008")


if __name__ == "__main__":
    audit()
