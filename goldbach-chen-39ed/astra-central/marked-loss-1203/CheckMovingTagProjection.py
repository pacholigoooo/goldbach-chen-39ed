"""Check the determinant debit, moving-base exponents and original certified rows."""

import json
from fractions import Fraction as Q
from math import comb, gcd, prod
from pathlib import Path

import CheckSignedCubeFace as face


def determinant_debits():
    rank = Q(0)
    debit = Q(0)
    costs = []
    for k in range(6, 12):
        left, right = Q(k, 1000), Q(k + 1, 1000)
        price = face.actual_upper(face.D - right, face.R, face.R)
        costs.append(price)
        rank += Q(".05") * (right - left) * (1 - (right + left) / 2) * price
        debit += (right - left) * price
    debit *= face.old.lg(Q(82, 77))
    assert costs == [
        2_614_951_665_708, 2_629_518_117_102, 2_644_201_198_619,
        2_659_002_109_359, 2_673_922_063_343, 2_688_962_289_743,
    ]
    assert rank.__ceil__() == 788_355_170
    assert debit.__ceil__() == 1_000_994_034
    ratios = (1 - Q(".23")) * (1 - Q(".012")), (1 - Q(".18")) * (1 - Q(".006"))
    assert ratios == (Q(".76076"), Q(".81508"))
    print(f"price unit 1/{face.UNIT}, rank {rank.__ceil__()}, D_u {debit.__ceil__()}")


def exponents():
    delta, beta, alpha = Q(".0178"), Q(".012"), Q(".23")
    k = 81
    assert k * beta < 1 - delta < (k + 1) * beta
    theta = beta - delta / k
    short_save = 4 * theta - 2 * delta
    medium_save = alpha - 3 * delta
    assert theta == Q(4771, 405000)
    assert short_save == Q(2333, 202500) and medium_save == Q(".1766")
    assert 5 * theta - 3 * delta == Q(557, 101250)
    assert alpha - 4 * delta == Q(".1588") and 1 - 4 * delta == Q(".9288")
    assert 2 * (Q(".23") + Q(".012")) == Q(".484")
    assert 4 * delta == Q(".0712") and 3 * delta == Q(".0534")
    assert 3 * beta == Q(".036")
    print(f"short average saving {short_save}, medium average saving {medium_save}")


def residue_decomposition():
    """Check the shared one-prime blocks of the Fourier proof by exact CRT averages."""
    large, small = (5, 7), (2, 3)
    modulus = prod(large + small)
    constant = Q(0)
    singles = {p: [Q(0)] * p for p in large + small}
    mixed_energy = Q(0)
    signal = [Q(0)] * modulus
    for a in large:
        for r in small:
            table = [[Q((i*i + 2*i*j + j + a*r) % 7 - 3, 3)
                      for j in range(r)] for i in range(a)]
            mean = sum(map(sum, table)) / (a*r)
            constant += mean / (a*r)
            rows = [sum(row)/r - mean for row in table]
            cols = [sum(table[i][j] for i in range(a))/a - mean for j in range(r)]
            for i in range(a):
                singles[a][i] += rows[i]/(a*r)
            for j in range(r):
                singles[r][j] += cols[j]/(a*r)
            residual = sum((table[i][j] - mean - rows[i] - cols[j])**2
                           for i in range(a) for j in range(r))
            mixed_energy += residual / (a*r)**3
            for q in range(modulus):
                signal[q] += table[q % a][q % r]/(a*r)
    total = sum((v-constant)**2 for v in signal)/modulus
    shared = sum(sum(x*x for x in values)/p for p, values in singles.items())
    assert total == shared + mixed_energy and total > 0
    print("shared one-prime and primitive two-prime energies verified")


def original_rows():
    path = Path(__file__).resolve().parents[2]/"four-root-sol"/"marked-p12-finite"/"witnesses.json"
    data = json.loads(path.read_text(encoding="utf-8"))
    scale, n = data["X"], data["n"]
    assert scale == 2**228
    for label in ("true", "false"):
        row = data[label]
        p, b, u = row["p"], row["q"], row["u"]
        w, v = b + 6, b + 2
        assert p + b == n and w == 5*u-2 and b % 1050 == 647
        assert 5*scale//6 < b < w <= 7*scale//8
        assert all(gcd(base, w) == 1 for base in (u, b, v, p, p+2, 5))
        tests = tuple(pow(base, w-1, w) == 1 for base in (b, u, v, p, p+2, 5))
        if label == "true":
            assert row["w_factors"] == [w] and all(tests)
        else:
            r, s = row["w_factors"]
            assert r*s == w and r == 11
            for base in (u, b, v, p, p+2, 5):
                assert pow(base, w-1, s) == pow(base, r-1, s)
            assert (u % s, b % s, v % s) == (2*pow(5, -1, s) % s,
                                               -6 % s, -4 % s)
            assert not any(tests)
        print(f"certified physical {label} row, bases b,u,v,p,p+2,5: {tests}")
    # Products with repetitions are distinct as integers, even with fewer than k bases.
    for count in range(1, 15):
        assert comb(count+80, 81) * prod(range(1, 82)) >= count**81


if __name__ == "__main__":
    determinant_debits()
    exponents()
    residue_decomposition()
    original_rows()
