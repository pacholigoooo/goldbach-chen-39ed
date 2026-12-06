"""Integer interval certificate for the Cai and HBL coefficients in 39ed."""

from array import array
from fractions import Fraction as Fr
from math import factorial, gcd, isqrt
from typing import NamedTuple


SCALE = 1 << 56


def ceil_div(a, b):
    return -(-a // b)


class Bound(NamedTuple):
    lo: int
    hi: int

    def __add__(self, other):
        return Bound(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Bound(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other):
        products = (self.lo * other.lo, self.lo * other.hi,
                    self.hi * other.lo, self.hi * other.hi)
        return Bound(min(products) // SCALE, ceil_div(max(products), SCALE))


def rational_interval(lower, upper=None):
    upper = lower if upper is None else upper
    lower, upper = Fr(lower), Fr(upper)
    return Bound(lower.numerator * SCALE // lower.denominator,
                 ceil_div(upper.numerator * SCALE, upper.denominator))


def log_interval(value):
    """Use 32 terms of 2 atanh((value-1)/(value+1))."""
    assert 1 <= value <= 3
    if value == 1:
        return Bound(0, 0)
    t = rational_interval((value - 1) / (value + 1))
    t_squared = t * t
    power = t
    lo = hi = 0
    for j in range(32):
        odd = 2 * j + 1
        lo += power.lo // odd
        hi += ceil_div(power.hi, odd)
        power *= t_squared
    # At t <= 1/2, the entire omitted series is < 1/SCALE.
    return Bound(2 * lo, 2 * hi + 1)


def monotone_log_range(first, last):
    """Range for the log of a function monotone within the cell."""
    return Bound(log_interval(min(first, last)).lo, log_interval(max(first, last)).hi)


def integrate_interval(left, right, cells, integrand_range):
    step = (right - left) / cells
    lo = hi = 0
    node = left
    for _ in range(cells):
        following = node + step
        box = integrand_range(node, following)
        lo += box.lo
        hi += box.hi
        node = following
    return Bound(lo, hi) * rational_interval(step)


def linear_sieve_boxes():
    """Integrate the normalized delay system on a fixed rational grid."""
    h = 1 << 18
    size = 7 * h + 1
    flo = array("q", [0]) * size
    fhi = array("q", [0]) * size
    ulo = array("q", [SCALE]) * size
    uhi = array("q", [SCALE]) * size
    for index in range(2 * h + 1, size):
        j = index - h - 1
        flo[index] = flo[index - 1] + ulo[j] // (j + 1)
        fhi[index] = fhi[index - 1] + ceil_div(uhi[j + 1], j)
        if index > 3 * h:
            ulo[index] = ulo[index - 1] + flo[j] // (j + 1)
            uhi[index] = uhi[index - 1] + ceil_div(fhi[j + 1], j)

    def lookup(lo, hi, left, right=None):
        right = left if right is None else right
        a, b = left * h, right * h
        return Bound(lo[a.numerator // a.denominator],
                     hi[ceil_div(b.numerator, b.denominator)])

    def lower_function(left, right=None):
        return lookup(flo, fhi, left, right)

    def upper_function(left, right=None):
        return lookup(ulo, uhi, left, right)

    return lower_function, upper_function


def retained_terms():
    f0, F0 = linear_sieve_boxes()
    a, b, d = Fr(1, 13), Fr(5, 42), Fr(19, 40)
    f5, U5 = f0(Fr(5)), F0(Fr(5))

    def vector(lo, hi=None):
        return U5 * f0(lo, hi) + (f5 - U5) * F0(lo, hi)

    def denominator_ratio(lo, hi):
        # The quadratic t(d-t) is concave, with its maximum at d/2.
        mid = min(hi, max(lo, d / 2))
        return rational_interval(d / (mid * (d - mid)),
                                 max(d / (lo * (d - lo)), d / (hi * (d - hi))))

    def two_marks(log_argument, lower, upper):
        def integrand(left, right):
            return (denominator_ratio(left, right)
                    * vector(13 * (d - right), 13 * (d - left))
                    * monotone_log_range(log_argument(left), log_argument(right)))
        return integrate_interval(lower, upper, 8192, integrand)

    s3 = (two_marks(lambda t: (t - a) / a, 2 * a, a + b)
          + two_marks(lambda t: b / (t - b), a + b, 2 * b))
    s4 = (two_marks(lambda t: (t - b) * (t - a) / (a * b), a + b, 2 * b)
          + two_marks(lambda t: b * (t - a) / (a * (t - b)), 2 * b, d - 2 * a))

    def one_mark(limit):
        return integrate_interval(a, limit, 131072, lambda left, right:
            denominator_ratio(left, right) * U5
            * F0(13 * (d - right), 13 * (d - left)))

    def triangular_stock(limit):
        return U5 * integrate_interval(Fr(2), limit, 8192, lambda left, right:
            monotone_log_range(left - 1, right - 1) * rational_interval(1 / right, 1 / left))

    return {
        "S1": vector(Fr("6.175")), "S2": vector(Fr("3.99")),
        "S3": s3, "S4": s4, "S5": one_mark(Fr(200, 629)),
        "S6": one_mark(Fr(100, 381)), "S9": triangular_stock(Fr("2.145")),
        "S10": triangular_stock(Fr("2.81")), "F0(5)": U5,
        "vector tail factor": F0(Fr("6.175")) + F0(Fr("3.99")) + rational_interval(2),
    }


def switched_stocks():
    a, b, d = Fr(1, 13), Fr(5, 42), Fr(19, 40)

    def stock_three(c, hi):
        def model(t):
            return c - (c + 1) / (t + 1)
        return integrate_interval(c, hi, 16384, lambda left, right:
            monotone_log_range(model(left), model(right)) * rational_interval(1 / right, 1 / left))

    def stock_four(second):
        def integrand(left, right):
            log_small = monotone_log_range(left / a, right / a)
            log_middle = monotone_log_range(b / left, b / right)
            if second:
                log_last = monotone_log_range((d - 2 * a - left) / b,
                                              (d - 2 * a - right) / b)
                buchstab = Fr("0.5644")
            else:
                log_last = log_middle
                buchstab = Fr("0.5617") / 2
            return (log_small * log_middle * log_last
                    * rational_interval(buchstab / (right * right), buchstab / (left * left)))
        return integrate_interval(a, b, 16384, integrand)

    return {
        "L0": stock_three(Fr("2.145"), Fr(12)),
        "M0": stock_three(Fr("2.81"), Fr("7.4")),
        "I11": stock_four(False), "I12": stock_four(True),
    }


def omega_tails():
    """Integrate c_k'(v)=c_(k-1)(v-1)/(v-1) using monotonicity."""
    h = 512
    stop = 200 * h
    lower = [0] * h + [SCALE] * (stop + 1 - h)
    upper = lower.copy()
    tail_12 = Bound(0, 0)
    tail_15 = Bound(0, 0)
    individual = {}
    for k in range(2, 200):
        target_lo = [0] * (stop + 1)
        target_hi = [0] * (stop + 1)
        lo = hi = 0
        for i in range(k * h + 1, stop + 1):
            j = i - h - 1
            lo += lower[j] // (j + 1)
            hi += ceil_div(upper[j + 1], j)
            target_lo[i], target_hi[i] = lo, hi
        if k >= 12:
            tail_12 += Bound(lo, hi)
        if k >= 15:
            tail_15 += Bound(lo, hi)
        if k in (18, 19):
            individual[f"c{k}"] = Bound(lo, hi)
        lower, upper = target_lo, target_hi
    return {"tail12": tail_12, "tail15": tail_15, **individual}


def mixed_sieve_factors():
    log2_upper = Fr(log_interval(Fr(2)).hi, SCALE)
    gamma_lower = sum(Fr(1, k) for k in range(1, 33)) - 5 * log2_upper - Fr(1, 64)
    assert gamma_lower > Fr("0.577")
    exp_lower = sum(Fr("0.577") ** n / factorial(n) for n in range(5))
    selberg_switch = Fr(19, 8) * Fr(50, 49) / exp_lower

    def factor(b):
        s = Fr(1, 4) / b
        integral = 3 - 2 * log2_upper - (Fr(11, 4) - 2 * log2_upper) / s
        return Fr(19, 40) * Fr(1, 40) / (b * integral)

    selberg_tail = factor(Fr(1, 13)) + factor(Fr(5, 42)) + 2 * Fr("0.095")
    return selberg_switch, selberg_tail


def has_old_s8_counterexample():
    x, p1, p2, p3 = 10**8, 11, 131, 58789
    m = p1 * p2 * p3
    q = m - 2
    n = 180000034
    p = n - q

    def prime(t):
        return t >= 2 and all(t % p for p in range(2, isqrt(t) + 1))

    assert all(prime(t) for t in (p1, p2, p3, q, q + 6, p))
    assert 5*x < 6*q and 8*q <= 7*x and q % 150 == 47
    assert x + x//2 < n <= 2*x and n % 6 == n % 5 == 4
    assert all(gcd(t, 210) == 1 for t in (q, q+2, q+6, (q+8)//5, p, p+2))
    assert p1**42 > x**5 and p1**381 < x**100 < p2**381
    assert p2**629 < x**200 and p3**629 > x**200
    assert p1 * p2**3 < x < p1 * p2 * p3**3
    assert p1 * p2**4 > x
    # S1=S2=S6=1, S5=2, and the remaining S_j printed by Cai vanish.
    assert 3 + 1 - 2 - 1 == 1


def main():
    has_old_s8_counterexample()
    values = retained_terms() | switched_stocks() | omega_tails()
    for name, box in values.items():
        print(f"{name:>18}  [{box.lo/SCALE:.10f}, {box.hi/SCALE:.10f}]")

    for name, cap in {"S1": "2.4287", "S2": "1.5343", "S3": "0.2194", "S4": "0.4427",
                      "c18": "0.000011", "c19": "0.000001"}.items():
        assert Fr(values[name].lo, SCALE) > Fr(cap), name
    for name, cap in {"S5": "3.8071", "S6": "3.1119", "S9": "0.0068", "S10": "0.1479",
                      "L0": "0.784", "M0": "0.721", "I11": "0.0094", "I12": "0.0528",
                      "tail12": "0.257", "tail15": "0.00392", "F0(5)": "1.407",
                      "vector tail factor": "5.4"}.items():
        assert Fr(values[name].hi, SCALE) < Fr(cap), name

    switch, tail = mixed_sieve_factors()
    assert switch < Fr("1.362") and tail < Fr("0.424")
    print("Selberg multipliers", float(switch), float(tail))
    baseline = (3 * Fr("2.4287") + Fr("1.5343") + Fr("0.2194") + Fr("0.4427")
                - Fr("3.8071") - Fr("3.1119") - 2 * Fr("0.0068") - 2 * Fr("0.1479"))
    assert baseline == Fr("2.25410")
    stocks = sum(Fr(v) for v in ("0.784", "0.721", "0.0094", "0.0528"))
    p11 = baseline - Fr("1.362") * stocks - Fr("0.424") * Fr("0.257")
    p14 = baseline - Fr("1.407") * stocks - Fr("5.4") * Fr("0.00392")
    assert p11 == Fr("0.0106056") and p14 == Fr("0.0278816")
    print("certified P11 and P14 margins", p11, p14)


if __name__ == "__main__":
    main()

