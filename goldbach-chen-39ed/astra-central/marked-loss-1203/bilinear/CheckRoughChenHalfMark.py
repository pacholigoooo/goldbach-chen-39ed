"""Outward fixed-point certificate for the half-mark Chen sieve. Standard library."""
from fractions import Fraction as Q
from math import ceil, floor


SCALE = 10**14
ETA, G, LEVEL = Q(3, 20), Q(71, 250), Q(4999, 10000)


def log_bounds(x):
    """The positive atanh series, with a geometric bound for all omitted terms."""
    v = (x - 1) / (x + 1)
    assert 0 <= v < 1
    power = v
    total = Q(0)
    for i in range(30):
        total += 2 * power / (2 * i + 1)
        power *= v * v
    tail = 2 * power / (61 * (1 - v * v))
    return floor(total * SCALE), ceil((total + tail) * SCALE)


def triple_upper(left, right, short):
    width = (right - left) / 1000
    fee = 0
    for i in range(1000):
        x = left + i * width
        y = G if short else x
        _, upper = log_bounds((1 - x - y) / y)
        fee += ceil(width * upper / (x * (1 - x)) / (2 if short else 1))
    return fee


if __name__ == "__main__":
    assert ETA + 3 * G > 1
    forward, _ = log_bounds(LEVEL / ETA - 1)
    _, label_log = log_bounds(G * (LEVEL - ETA) / (ETA * (LEVEL - G)))
    label = ceil(Q(label_log, 2))
    one = triple_upper(ETA, G, True)
    zero = triple_upper(G, Q(1, 3), False)
    # Relative allowance for each combined low sieve, after choosing its depth.
    tolerance = Q(1, 10000)
    lower = floor((1 - tolerance) * forward - (1 + tolerance) * (label + one + zero))
    print("scale, lower, mark, one, zero, net:", SCALE, forward, label, one, zero, lower)
    assert lower > Q(45, 10000) * SCALE
