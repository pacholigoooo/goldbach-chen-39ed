"""Finite-box lower sums for the surviving Wu edges on the true prime coordinate."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import cache

from Chen39SharedCenterCapCertificate import (
    D, TIGHT_EULER_HI, UNIT, certify_with_one_companion, hybrid_certificate, print_bound,
)
from Chen39InteriorExcisionCertificate import log_interval
from MixedBuchstabCertificate import INIT, MESH, linear_table


A = Q(".072")
B = Q(".116")
Y = Q(".256")
OLD_SUM = A + Y - Q(".00001")
SIEVE_GRID = 10000
UNITS = 10**12


def mixed_lower(c, zheng):
    original = hybrid_certificate.certify
    hybrid_certificate.certify = certify_with_one_companion
    try:
        rows, _, packed, _, _, _ = hybrid_certificate.preparation(c / 2, SIEVE_GRID, (c, Q(0)))
    finally:
        hybrid_certificate.certify = original
    fw = hybrid_certificate.fw
    lower_line, upper_line = linear_table()

    @cache
    def two_root(cut, used):
        if not zheng:
            return Q(0)
        answer = 0
        for t_level, v_level in ((Q(".032"), Q(".4894")), (Q(".035"), Q(".4859"))):
            v = (MESH * (v_level - used) / cut).__floor__()
            t = (MESH * t_level / c).__floor__()
            if min(v, t) < 2 * MESH or max(v, t) >= len(lower_line):
                continue
            f_v, F_v = int(lower_line[v]), int(upper_line[v])
            f_t, F_t = int(lower_line[t]), int(upper_line[t])
            answer = max(answer, f_v * F_t + F_v * (f_t - F_t))
        return (A / cut) * Q(answer, INIT**2)

    @cache
    def lower(cut, used, pair=True):
        cutoff_index = (cut * fw.GRID).__ceil__()
        cut = Q(cutoff_index, fw.GRID)
        residual = D - used
        if residual <= 2 * cut:
            return Q(0)
        _, fine = rows[int(cut * SIEVE_GRID)]
        frame = (used * fw.GRID).__ceil__()
        strong = Q(0)
        if frame < len(packed):
            strong = A * Q(packed[frame][cutoff_index - fw.FIRST_CUT], fw.UNITS)
        basic = (A / cut) * Q(int(fine[(residual * SIEVE_GRID).__floor__()]), UNIT)
        if pair:
            return max(basic, strong, two_root(cut, used))
        return max(basic, strong)

    return lower


def k_interval(lo, hi):
    bounds = log_interval(hi / lo, terms=6)
    return max(Q(0), bounds[0]), bounds[1]


def rank_integral(c, mesh, zheng=False):
    ia, ib, iy = (int(x * mesh) for x in (A, B, Y))
    assert (A, B, Y) == tuple(Q(i, mesh) for i in (ia, ib, iy))
    assert (1 - 3 * B - Y) / B > Q(7, 4)
    edges = [Q(i, mesh) for i in range(iy + 1)]
    log_rows = [k_interval(edges[i], edges[i + 1]) for i in range(ia, iy)]
    lower = mixed_lower(c, zheng)
    rate = (2 * TIGHT_EULER_HI * A / (D - 2 * c)) * Q(4, 7)
    added = only_short = only_mixed = direct_gains = ordinary_old = 0

    for i in range(ia, ib):
        x_lo, x_hi = edges[i], edges[i + 1]
        xmass = log_rows[i - ia]
        reverse = rate * (1 / A - (1 + log_interval(x_hi / A, terms=10)[0]) / x_hi)
        for j in range(i, iy):
            y_lo, y_hi = edges[j], edges[j + 1]
            ymass = log_rows[j - ia]
            angle_lo, angle_hi = xmass[0] * ymass[0], xmass[1] * ymass[1]
            if i == j:
                angle_lo /= 2
                angle_hi /= 2
            used = x_hi + y_hi
            direct = lower(x_hi, used)
            for k in range(ia, i):
                used_with_first = used + edges[k + 1]
                if D - used_with_first <= 2 * x_hi:
                    break
                direct += log_rows[k - ia][0] * lower(x_hi, used_with_first, pair=False)
            signed = lower(A, used) - reverse
            chosen = max(signed, direct, Q(0))
            rounded = (UNITS * angle_lo * chosen).__floor__()
            if j < ib:
                only_short += rounded
            else:
                only_mixed += rounded
            inside = j < ib or used <= OLD_SUM
            outside = j >= ib and x_lo + y_lo >= OLD_SUM
            if inside:
                ordinary = signed * (angle_lo if signed >= 0 else angle_hi)
                ordinary_old += (UNITS * ordinary).__floor__()
                if direct > max(signed, 0):
                    direct_gains += (UNITS * angle_lo * (direct - max(signed, 0))).__floor__()
            if outside:
                added += rounded

    return {"short pair contribution": Q(only_short, 4 * UNITS),
            "mixed pair contribution": Q(only_mixed, 4 * UNITS),
            "new total pair contribution": Q(only_short + only_mixed, 4 * UNITS),
            "old certified pair contribution": Q(ordinary_old, 4 * UNITS),
            "change of lower method on old whole boxes": Q(direct_gains, 4 * UNITS),
            "disjoint additional pair contribution": Q(added, 4 * UNITS)}


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--rough", type=Q, default=Q(".010"))
    cli.add_argument("--mesh", type=int, default=2000)
    cli.add_argument("--zheng-pairs", action="store_true")
    args = cli.parse_args()
    for title, value in rank_integral(args.rough, args.mesh, args.zheng_pairs).items():
        print_bound(title, value)
