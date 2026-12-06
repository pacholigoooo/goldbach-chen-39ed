"""Exact checks of the two shift directions, four physical points and exponents."""

from fractions import Fraction
from math import gcd, prod
from pathlib import Path
from runpy import run_path


def constants(gamma, gamma0, label):
    return 5, gamma0 - 5, gamma - label


def root_differences(roots):
    a, b, c = roots
    return abs((a - b) * (a - c) * (b - c))


def omega_distinct(n):
    count = 0
    p = 2
    while p * p <= n:
        if n % p == 0:
            count += 1
            while n % p == 0:
                n //= p
        p += 1
    return count + (n > 1)


def check_root_reduction():
    for label in (13, 31, 541, 557):
        for gamma, gamma0 in ((2, 8), (8, 2)):
            roots = constants(gamma, gamma0, label)
            delta = root_differences(roots)
            expected = (2 * (label + 3) * (label + 1) if gamma == 2 else
                        8 * (label - 3) * (label - 11))
            assert delta == expected and gcd(label, delta) == 1
            start = 6 * label
            q = next(j for j in range(start, start + 5 * label)
                     if (j + gamma) % label == 0 and (j + gamma0) % 5 == 0)
            z_values = q + 6, (q + gamma0) // 5, (q + gamma) // label
            assert prod(q + c for c in roots) == 5 * label * prod(z - 1 for z in z_values)
            for g in range(1, 241):
                reduced = g // gcd(g, delta)
                classes = {j % reduced for j in range(g)
                           if prod(j + c for c in roots) % g == 0}
                assert len(classes) <= 3 ** omega_distinct(reduced)
                for multiple in (g, 2 * g, label * g):
                    assert gcd(g, delta) * gcd(label, reduced) <= gcd(multiple, label * delta)


def check_exponents():
    theta = Fraction(1, 10_000)
    cases = (
        ((1 - theta) / 3, Fraction(8889, 10_000)),
        ((1 - theta) / 7, Fraction(66_667, 70_000)),
        ((1 - theta) / 6, Fraction(18_889, 20_000)),
        (Fraction(24, 1000), Fraction(992, 1000)),
        (Fraction(76, 1000), Fraction(731, 750)),
    )
    for nu, exponent in cases:
        cutoff = nu / 3
        assert 1 - nu + 2 * cutoff == 1 - cutoff == exponent
        assert Fraction(1, 2) + theta < exponent
        print(f"nu={nu}  cutoff={cutoff}  exponent={exponent} ({float(exponent):.10f})")


def check_points():
    path = Path(__file__).resolve().parent / "bilinear" / "CheckN333PhysicalFibre.py"
    physical = run_path(str(path))
    expected_gcd_for_false = {541: 572_101, 557: 583}
    for label, q, factors, left in physical["ROWS"]:
        assert all(physical["prime"](p) for p in (q, physical["N"] - q, label, *left))
        assert prod(left) == physical["N"] - q + 2
        t, u, v = (prod(row) for row in factors)
        assert (t, 5 * u, label * v) == (q + 6, q + 8, q + 2)
        all_factors = tuple(p for row in factors for p in row)
        assert len(set(all_factors)) == len(all_factors) and all(map(physical["prime"], all_factors))
        ranks = tuple(map(len, factors))
        assert all(rank % 2 for rank in ranks)
        true = ranks == (1, 1, 1)
        assert true == all(min(row) ** 3 > prod(row) for row in factors)

        exponent = (t - 1) * (u - 1) * (v - 1)
        modulus = t * u * v
        residue = pow(q, exponent, modulus)
        common = gcd(modulus, residue - 1)
        passing = tuple(p for p in all_factors if (residue - 1) % p == 0)
        failing = tuple(p for p in all_factors if (residue - 1) % p != 0)
        phi = prod(p - 1 for p in all_factors)
        character_weight = Fraction((-1) ** len(failing), prod(p - 1 for p in failing))
        assert common == prod(passing) == (modulus if true else expected_gcd_for_false[label])
        assert phi * character_weight == (-1) ** len(failing) * prod(p - 1 for p in passing)
        assert (residue == 1) == true
        # Both supplied triple-composite rows pass at their actual smallest prime.
        assert pow(q, exponent, min(all_factors)) == 1
        assert label ** 10_000 > physical["X"]
        print(f"s={label} q={q} ranks={ranks} min={min(all_factors)} "
              f"D={common} weight={character_weight} outer_tag_in_range=False")


if __name__ == "__main__":
    check_exponents()
    check_root_reduction()
    check_points()
