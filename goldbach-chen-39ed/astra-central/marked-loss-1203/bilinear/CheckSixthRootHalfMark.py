"""Integer upper cubature for q+6 rough to X^(1/6), with half-marks."""
from fractions import Fraction as Q
from CheckRoughChenHalfMark import log_bounds, SCALE


GRID = 12000
K = 100000
g = GRID * 235 // 1000
assert 1000 * g == 235 * GRID


def up(a, b):
    return (a + b - 1) // b


# H[k] >= SCALE log(k/K) by the integral test on each cell, with upward rounding.
H = [0] * (4 * K + 1)
for k in range(K + 1, len(H)):
    H[k] = H[k - 1] + up(SCALE, k - 1)


def upper_log(a, b):
    k = up(K * a, b)
    assert K <= k < len(H)
    return H[k]


def fee(eta, rank, one):
    """First rank-2 primes span grid cells; integrate the two largest analytically."""
    cost = 0
    start = eta if one else g
    end = min(g, GRID - (rank - 1) * g) if one else GRID // rank
    for x in range(start, end):
        low = g if one else x
        if rank == 3:
            cost += up(GRID * upper_log(GRID - x - low, low),
                       x * (GRID - x - 1))
            continue
        for y in range(low, up(GRID - x, 3)):
            cost += up(GRID * upper_log(GRID - x - 2 * y, y),
                       x * y * (GRID - x - y - 2))
    return up(cost, 2) if one else cost


def certify(e):
    eta = int(e * GRID)
    assert Q(eta, GRID) == e and eta + 4 * g > GRID
    d = Q(4999, 10000)
    z = Q(g, GRID)
    first = log_bounds(d/e - 1)[0]
    mark = up(log_bounds(z*(d-e)/(e*(d-z)))[1], 2)
    cells = [fee(eta, rank, one) for rank in (3, 4) for one in (False, True)]
    net = ((10000-1)*first - (10000+1)*(mark+sum(cells))) // 10000
    print("eta, scale, forward, mark, k3/k4 each zero/one, net:", e, SCALE, first, mark, cells, net)
    return net


if __name__ == "__main__":
    assert certify(Q(1, 6)) > 121 * SCALE // 100000
    assert certify(Q(167, 1000)) > SCALE // 2000
