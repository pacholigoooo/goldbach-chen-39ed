"""Exact finite checks for the fixed auxiliary-prime order tests."""

from fractions import Fraction as Q
from math import ceil, isqrt, prod
from pathlib import Path
from runpy import run_path


def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def order_tag(h, p, ell):
    return p != ell and (p - 1) % ell == 0 and pow(-h, (p - 1) // ell, p) != 1


def check_affine_actions():
    for ell in (13, 17, 19, 23):
        group = [(a, b) for a in range(1, ell) for b in range(ell)]
        nonzero_translations = [(a, b) for a, b in group if a == 1 and b]
        assert Q(len(nonzero_translations), len(group)) == Q(1, ell)
        for p in (29, 31, 53, 79, 103, 131, 157, 239, 313, 419):
            assert is_prime(p)
            for h in (2, 6, 8):
                if order_tag(h, p, ell):
                    order = next(j for j in range(1, p) if pow(-h, j, p) == 1)
                    assert order % ell == 0
            assert order_tag(2, p, ell) == order_tag(8, p, ell)
        for s in (31, 541, 557):
            for gamma, gamma0 in ((2, 8), (8, 2)):
                roots = {j for j in range(ell)
                         if ((j + 5) * (j + gamma0 - 5) * (j + gamma - s)) % ell == 0}
                assert 0 < len(roots) <= 3
                assert Q(len(roots), ell - 6) <= Q(3, ell - 6) < 1


def check_products():
    factor = Q(1)
    for z in range(13, 10_001):
        if is_prime(z):
            local = 1 - Q(1, z) + Q(3, z * (z - 6))
            assert 0 < local < 1
            factor *= local
        if z in (29, 100, 1000, 10_000):
            print(f"Z={z} P(Z) upper (1e-9 units) {ceil(10**9 * factor)}")


def check_physical_minima():
    physical = run_path(str(Path(__file__).resolve().parent / "bilinear" / "CheckN333PhysicalFibre.py"))
    for s, q, factors, _ in physical["ROWS"]:
        if len(factors[0]) == 1:
            continue
        exponent = prod(prod(row) - 1 for row in factors)
        hits = []
        for h, row in zip((6, 8, 2), factors):
            r = min(row)
            for ell in range(13, r):
                if is_prime(ell) and order_tag(h, r, ell) and exponent % ell:
                    hits.append((r, ell))
        assert s**10_000 > physical["X"]
        print(f"s={s} q={q} composite minima / detected (r,ell): {tuple(map(min, factors))} {hits}")


if __name__ == "__main__":
    check_affine_actions()
    check_products()
    check_physical_minima()
