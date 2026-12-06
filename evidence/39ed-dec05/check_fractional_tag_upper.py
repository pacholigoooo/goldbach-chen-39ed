"""Outward Selberg prices for one extra actual tag in the fractional-mark bound."""

from fractions import Fraction as Q
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parents[2] / "goldbach-chen-39ed"
sys.path.insert(0, str(ROOT / "队员进展"))
import CheckChen39FractionalMarksSol as marks


def fractional_row(other, left, right, active):
    n = int(marks.RADIUS * marks.AREA_MESH)
    base = marks.area(marks.RADIUS, marks.A, other)
    one = [0] * (n + 1)
    a = int(marks.A * marks.AREA_MESH)
    b = int(marks.B * marks.AREA_MESH)
    scale = marks.SCALE
    for i in range(a + 1, min(b, n) + 1):
        weight = active if left < i <= right else Q(1, 4)
        one[i] = scale * weight.numerator // (i * weight.denominator)
    density = [scale] + [0] * n
    all_orders = density[:]
    for j in range(1, n // (a + 1) + 1):
        density = [v // (scale * j) for v in marks.convolve(density, one, n)]
        all_orders = [s + t for s, t in zip(all_orders, density)]
    return [v // scale for v in marks.convolve(all_orders, base, n)]


def upper(other, rank, left, right, active):
    n = int(marks.RADIUS * marks.AREA_MESH)
    denom = fractional_row(other, left, right, active)
    primary = 4 * Q(marks.AREA_SCALE, denom[n])
    extra = Q(0)
    if active > Q(1, 4):
        price = 4 * active - 1
        for i in range(left, right):
            radius = int((marks.LEVEL * marks.AREA_MESH - i - 1) / 2)
            # 1/x and the reciprocal denominator are bounded at opposite endpoints.
            extra += Q(marks.ceil_div(
                marks.SCALE * marks.AREA_SCALE, i * denom[radius]), marks.SCALE)
        primary += price * extra
    euler = marks.EULER_HI**3 * marks.A * marks.C * marks.D
    return primary * euler * marks.buchstab_tail_upper(
        marks.C if other == marks.D else marks.D, rank)


def main():
    for k in range(30):
        for lam in (Q(1, 4), Q(3, 8), Q(1, 2)):
            majorant = 4 * (1 - lam)**k
            if k:
                majorant += (4 * lam - 1) * k * (1 - lam)**(k - 1)
            assert Q(max(4 - k, 0)) <= majorant <= 4 * Q(3, 4)**k
    mesh = marks.AREA_MESH
    start = int(marks.A * mesh)
    for other, rank in ((marks.D, 5), (marks.C, 9)):
        base = upper(other, rank, start, int(marks.B * mesh), Q(1, 4))
        print(f"rank {rank} old {float(base):.9f}", flush=True)
        for end in (Q(".05"), Q(".08"), Q(".12"), marks.B):
            result = upper(other, rank, start, int(end * mesh), Q(1, 2))
            print(f"  [.039,{float(end):.3f}] half-activation {float(result):.9f}", flush=True)


if __name__ == "__main__":
    main()
