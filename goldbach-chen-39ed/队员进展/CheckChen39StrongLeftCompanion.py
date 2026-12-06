from fractions import Fraction as Q


PRECISION = 10**12
PANELS = 512
TERMS = 24


def log_bounds(x):
    """Bound log(x) by a finite atanh series and a geometric tail."""
    assert x >= 1
    ratio = (x - 1) / (x + 1)
    ratio_squared = ratio * ratio
    power = ratio
    partial = Q(0)
    for term in range(TERMS):
        partial += 2 * power / (2 * term + 1)
        power *= ratio_squared
    tail = 2 * power / ((2 * TERMS + 1) * (1 - ratio_squared))
    return partial, partial + tail


def floor_scaled(value):
    scaled = value * PRECISION
    return scaled.numerator // scaled.denominator


def upper_darboux(a, b, log_argument):
    width = (b - a) / PANELS
    total = 0
    for index in range(PANELS):
        t = a + index * width
        _, upper = log_bounds(log_argument(t))
        total += floor_scaled(upper / (t * (1 - t))) + 1
    return width * Q(total, PRECISION)


def main():
    a, b, h = Q(3, 20), Q(71, 250), Q(999, 2000)
    assert a + 3 * b > 1
    assert 1 <= (Q(1, 2) - b) / a < (Q(1, 2) - a) / a <= 3

    main_low, _ = log_bounds(Q(1, 2) / a - 1)
    _, marked_upper = log_bounds(b * (Q(1, 2) - a) / (a * (Q(1, 2) - b)))
    first = upper_darboux(a, b, lambda t: (1 - t - b) / b)
    second = upper_darboux(b, Q(1, 3), lambda t: (1 - 2 * t) / t)
    _, semiprime_upper = log_bounds((1 - h) / h)
    assert first + 2 * second < Q(564, 1000)
    assert 2 * semiprime_upper < Q(401, 100000)

    net_lower = 2 * main_low - marked_upper - first - 2 * second - 2 * semiprime_upper
    assert net_lower > Q(5, 1000)
    print("Scaled strict lower bound for the net:", floor_scaled(net_lower), "/", PRECISION)
    print("The net exceeds 1/200 in the stated unit.")


if __name__ == "__main__":
    main()

