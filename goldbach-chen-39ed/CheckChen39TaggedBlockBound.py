"""Rational upper Riemann sum for the two-coordinate Selberg extension."""

from fractions import Fraction as F
from functools import cache


SCALE = 10**9


def round_up(x):
    return F(-((-x * SCALE) // 1), SCALE)


def log_unit_upper(x):
    """Logarithm on [1,2] by an upper bound on the atanh tail."""
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    term = z
    value = F(0)
    for index in range(9):
        value += term / (2*index + 1)
        term *= z*z
    return round_up(2 * (value + term / (19 * (1 - z*z))))


LOG_TWO = log_unit_upper(F(2))


@cache
def log_upper(x):
    assert x >= 1
    power = x.numerator.bit_length() - x.denominator.bit_length()
    if x < 2**power:
        power -= 1
    return power * LOG_TWO + log_unit_upper(x / 2**power)


def run():
    r, level = F(174, 1000), F(995, 1000)
    vertical, horizontal = 128, 256
    step = F(1, 2 * horizontal)
    largest = F(0)
    worst = None
    for j in range(vertical):
        v = F(j+1, vertical)  # maximise v in the integrand and in the inverse depth
        s = 1 - F(j, vertical)  # maximise the length 1-v separately

        def cost(t):
            depth = (level - t) / (2*r) - v
            assert depth > 0
            return 2 / depth**2

        a_full = v*s + s*s/2
        upper = round_up(cost(0) * a_full)
        # In the first cell bound A/t by (1+v+v*log(r/t))/r and integrate.
        first = step / r * (1 + v + v*(1 + log_upper(r/step)))
        upper += round_up(cost(step) * first)
        for i in range(1, horizontal):
            t = i * step
            h = min(F(1), t/r)
            if h >= s:
                a = a_full
            else:
                a = (v+s)*h - h*h/2 + v*h*log_upper(s/h)
            # A(t/r)/t decreases; the inverse squared depth increases.
            upper += round_up(step * cost(t+step) * a/t)
        if upper > largest:
            largest, worst = upper, j
    print("upper on the numerator coefficient", largest, float(largest))
    print("largest cell for the remaining coordinate sum", worst, "/", vertical)
    assert largest < F(987, 1000)
    # Smooth extensions can have squared norm 2.002 instead of the optimum 2.
    assert F(1001, 1000) * largest < F(99, 100)


def integrated_bound(r, level):
    """Integrate in t exactly on each of the two sides of tau=r*s."""
    bins = 1024
    largest = F(0)
    worst = None
    for j in range(bins):
        v = F(j+1, bins)
        s = 1 - F(j, bins)
        a = v*s + s*s/2
        c = level - 2*r*v
        tau = r*s
        assert 0 < tau < F(1, 2) < c
        log_shift = log_upper(c / (c-tau))
        log_interval = log_upper((c-tau) / (2*tau*(c-F(1, 2))))
        value = 8*r*r * (
            a/c**2
            + (v+s)*tau/(r*c*(c-tau))
            + v*log_shift/(r*c)
            + a*log_interval/c**2
            + a/c*(1/(c-F(1, 2)) - 1/(c-tau))
        ) + 4*(log_shift - tau/(c-tau))
        bound = round_up(value * F(1001, 1000))
        if bound > largest:
            largest, worst = bound, j
    return largest, worst


if __name__ == "__main__":
    run()
    for r, level, cap in ((F(176, 1000), F(995, 1000), F(985, 1000)),
                          (F(178, 1000), F(9995, 10000), F(997, 1000))):
        upper, cell = integrated_bound(r, level)
        print("r, level, smoothed upper, extremal cell", r, level, upper, cell)
        assert upper < cap
