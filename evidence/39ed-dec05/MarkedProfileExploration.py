"""Numerical search over monotone three-step companion marks; all outputs are diagnostic."""

from functools import cache
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import argparse
import sys

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "goldbach-chen-39ed"))
import CheckChen39WuTwoColor as wu


def angular_mass(first, second, third):
    left, right = first
    right = min(right, 1 / 3)
    if right <= left:
        return 0.
    dx = (right - left) / 160
    x = left + (np.arange(160) + .5) * dx
    low = np.maximum.reduce((x, np.full_like(x, second[0]), 1 - x - third[1]))
    high = np.minimum.reduce(((1 - x) / 2, np.full_like(x, second[1]), 1 - x - third[0]))
    keep = high > low
    x, low, high = x[keep], low[keep], high[keep]
    return float(np.sum(np.log(high * (1 - x - low) / (low * (1 - x - high))) / (x * (1 - x))) * dx)


def counts(bins, cuts):
    return tuple(sum(i < j for i in bins) for j in range(1, cuts + 1))


@cache
def vertices(coverage, triples, k):
    eye = np.eye(k)
    cone = [(tuple(row), 0) for row in eye]
    cone += [(row, 1) for row in coverage]
    cone += [(tuple(-np.ones(k)), -1)]
    # Vertices inside the feasible region include bends of the positive triple part.
    hyperplanes = tuple(dict.fromkeys(cone + [(row, 1) for row in triples]))
    normals = np.array([row for row, _ in hyperplanes])
    intercepts = np.array([value for _, value in hyperplanes])
    idx = np.array(list(combinations(range(len(normals)), k)))
    matrices = normals[idx]
    good = np.abs(np.linalg.det(matrices)) > 1e-6
    solved = np.linalg.solve(matrices[good], intercepts[idx[good]][..., None])[:, :, 0]
    points = np.unique(np.round(solved, 9), axis=0)
    rows = np.array([row for row, _ in cone])
    bound = np.array([value for _, value in cone])
    return points[np.all(points @ rows.T >= bound - 1e-7, axis=1)]


def profile(a, c, cuts, upper, lower, tail_mass):
    edges = (a, *cuts, 1.)
    boxes = tuple(zip(edges, edges[1:]))
    k = len(cuts)
    feasible = {counts(ix, k) for ix in combinations_with_replacement(range(k + 1), 4)
                if sum(edges[i] for i in ix) < 1 + 1e-10}
    dominated = {x for x in feasible if any(y != x and all(v <= u for u, v in zip(x, y)) for y in feasible)}
    feasible = tuple(sorted(feasible - dominated))
    entries = {}
    for combo in combinations_with_replacement(range(k + 1), 3):
        amount = angular_mass(*(boxes[i] for i in combo))
        if amount > 1e-13:
            entries[counts(combo, k)] = amount
    triples = tuple(entries)
    p = vertices(feasible, triples, k)
    if not len(p):
        return None
    base = float(lower(a, wu.D))
    gamma = wu.EULER**2 * a * c * tail_mass
    forward = np.array([wu.integral(lambda t: upper(a, wu.D - t) / t, a, b, 750) for b in cuts])
    marginal = np.array([gamma * (1 / wu.area(b) - 1 / wu.area(a)) for b in cuts])
    reverse = 2 * wu.EULER * a / (wu.D - 2 * c)
    triple_debt = np.maximum(0., 1. - p @ np.array(triples).T) @ np.array(list(entries.values()))
    net = base - gamma / wu.area(a) - p @ (forward + marginal) - reverse * triple_debt
    chosen = int(net.argmax())
    return (float(net[chosen]), cuts, tuple(p[chosen]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rough", type=float, default=.008)
    parser.add_argument("--rank", type=int, default=10, help="first excluded factor count")
    parser.add_argument("--mesh", type=int, default=1000)
    parser.add_argument("--left", nargs="+", type=float, default=[.072, .082, .094])
    args = parser.parse_args()
    upper, lower = wu.build_tables(args.rough, args.mesh)
    tail_mass = wu.tail(args.rough, args.rank)
    for a in args.left:
        mid = (1 - a) / 3 + .00001
        control = profile(a, args.rough, (mid,), upper, lower, tail_mass)
        print("rough", a, "single", control, flush=True)
        records = []
        for cuts in product((.20, .23, .25001, .262, .275), (mid - .012, mid, mid + .014),
                            (.337, .347, .363, .386, .412, (1 - 2*a)/2 + .00001)):
            if not cuts[0] < cuts[1] < cuts[2]:
                continue
            row = profile(a, args.rough, cuts, upper, lower, tail_mass)
            if row is not None:
                records.append(row)
        for row in sorted(records, reverse=True)[:3]:
            print("best", a, row, flush=True)


if __name__ == "__main__":
    main()
