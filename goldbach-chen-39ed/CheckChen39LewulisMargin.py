"""Exact one-dimensional bounds for the shifted Chen sieve in physical intervals."""

from fractions import Fraction as F


def log_bounds(x):
    """Two terms of 2 atanh((x-1)/(x+1)); the tail is geometric for x >= 1."""
    assert x >= 1
    z = (x - 1) / (x + 1)
    lower = 2 * (z + z**3 / 3)
    return lower, lower + 2 * z**5 / (5 * (1 - z*z))


def run():
    lo, hi, cells = F(1, 8), F(1, 3), 256
    step = (hi - lo) / cells
    angular_upper = F(0)
    for index in range(cells):
        u = lo + index * step
        # log(2-3u) decreases and u(1-u) increases on the integration interval.
        angular_upper += step * log_bounds(2 - 3*u)[1] / (u * (1-u))
    s = 8 * F(499, 1000)
    linear_lower = log_bounds((s-1) * (3*s-8) / 8)[0]
    million = 10**6
    print("angular upper, millionths (up)", -((-angular_upper * million) // 1))
    print("linear lower, millionths (down)", (linear_lower * million) // 1)
    print("net lower, millionths (down)", ((linear_lower-angular_upper)*million) // 1)
    assert angular_upper < F(37, 100)
    assert linear_lower - angular_upper > F(3, 100)


if __name__ == "__main__":
    run()
