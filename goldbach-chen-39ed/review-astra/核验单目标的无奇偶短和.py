"""原目标 n=150000004。用整数对数区间核验两种无中心奇偶的下权。"""

from collections import defaultdict
from functools import cache
from itertools import combinations
from math import isqrt, prod

from 核验一亿物理窗的轴负项 import CUT, HIGH, LOW, factor, primes_through, wheel_centers


TARGET = 150_000_004
SCALE = 512
DEN = SCALE**2
MODULUS = 143


@cache
def log_ratio(center, divisor):
    """Enclose SCALE log(divisor)/log(center) using only integer powers."""
    power = divisor**SCALE
    low, high = 0, SCALE
    while low < high:
        mid = (low + high + 1) // 2
        if center**mid <= power:
            low = mid
        else:
            high = mid - 1
    return low, low + int(center**low != power)


def scores(center, factors):
    """Intervals for K_D and J_D minus its unweighted boundary count."""
    short = [p for p in factors if p <= CUT]
    klo = khi = (1 - len(short)) * SCALE
    for p, q in combinations(short, 2):
        if p * q <= CUT:
            lo, hi = log_ratio(center, p * q)
            klo += lo
            khi += hi

    jlo = jhi = SCALE
    for size in range(1, len(factors) + 1):
        for group in combinations(factors, size):
            d = prod(group)
            if d * d >= center:
                continue
            if d > CUT or size == 1:
                lo = hi = -SCALE
            else:
                a, b = log_ratio(center, d)
                inert = [p for p in group if p % 3 == 2]
                if not inert:
                    lo, hi = -b, -a
                elif len(inert) == 1:
                    c, e = log_ratio(center, inert[0])
                    lo, hi = -SCALE + 2*a - e, -SCALE + 2*b - c
                elif len(inert) % 2:
                    lo, hi = -SCALE + 2*a, -SCALE + 2*b
                else:
                    lo, hi = SCALE - 2*b, SCALE - 2*a
            jlo += lo
            jhi += hi
    return (klo, khi), (jlo, jhi)


def cross(u, w, uf, wf):
    lo = hi = 0
    for p in uf:
        for q in wf:
            if p * q <= CUT:
                a, b = log_ratio(u, p)
                c, e = log_ratio(w, q)
                lo += a * c
                hi += b * e
    return lo, hi


def inert_pair_refund(center, factors):
    lo = hi = 0
    inert = [p for p in factors if p % 3 == 2]
    for r, s in combinations(inert, 2):
        d = r * s
        if d <= CUT:
            weight = 2 * (int(r * r < center) + int(s * s < center))
            a, b = log_ratio(center, r)
            c, e = log_ratio(center, s)
            lo += weight * a * c
            hi += weight * b * e
    return lo, hi


def manuscript_pair_refund(center, factors):
    lo = hi = 0
    short = [p for p in factors if p * p < center]
    for r, s in combinations(short, 2):
        if r * s > CUT:
            continue
        ra, rb = log_ratio(center, r)
        sa, sb = log_ratio(center, s)
        ga, gb = (ra, rb) if r % 3 == 2 else (SCALE - rb, SCALE - ra)
        ha, hb = (sa, sb) if s % 3 == 2 else (SCALE - sb, SCALE - sa)
        lo += ga * sa + ha * ra
        hi += gb * sb + hb * rb
    return lo, hi


def additional_refund(center, factors):
    lo = hi = 0
    inert = [p for p in factors if p % 3 == 2]
    for size in range(1, len(factors)):
        for group in combinations(factors, size):
            d = prod(group)
            if d > CUT or d * d >= center:
                continue
            inside = [p for p in group if p % 3 == 2]
            outside = [p for p in inert if p not in group]
            complement = center // d
            if len(inside) == 1:
                a, b = log_ratio(center, inside[0])
                for s in outside:
                    if d * s <= CUT:
                        c, e = log_ratio(complement, s)
                        lo += a * c
                        hi += b * e
            elif not inside:
                a, b = log_ratio(center, d)
                ga, gb = SCALE - b, SCALE - a
                for r, s in combinations(outside, 2):
                    if d * r * s <= CUT:
                        ra, rb = log_ratio(complement, r)
                        sa, sb = log_ratio(complement, s)
                        lo += (2 * ga * ra * sa) // SCALE
                        hi += (2 * gb * rb * sb + SCALE - 1) // SCALE
    return lo, hi


def main():
    assert TARGET % 30 == 4 and TARGET % 7 not in (2, 4)
    primes = primes_through(isqrt(HIGH + 8))
    bins = defaultdict(lambda: [0] * 13)
    for w in wheel_centers(353):
        q = w - 6
        if q <= LOW:
            continue
        u, p = (w + 2) // 5, TARGET - q
        fs = [factor(m, primes) for m in (p, p + 2, q, q + 2, w, w + 2)]
        if len(fs[0]) != 1 or len(fs[2]) != 1 or len(fs[1]) > 2 or len(fs[3]) > 2:
            continue
        combined = tuple(prime for factors in fs for prime in factors)
        if len(combined) != len(set(combined)):
            continue
        uf, wf = factor(u, primes), fs[4]
        truth = int(len(uf) == len(wf) == 1)
        uk, uj = scores(u, uf)
        wk, wj = scores(w, wf)
        clo, chi = cross(u, w, uf, wf)
        # Both K axes are short. Only the two pretabulated A,353 residues can cost one.
        fee = int(w in (84_914_903, 85_913_453))
        assert fee == int(len(uf) == 1 and len(wf) > 1 and min(wf) > CUT)
        klo = (uk[0] + wk[0] - SCALE) * SCALE + clo - DEN * fee
        khi = (uk[1] + wk[1] - SCALE) * SCALE + chi - DEN * fee
        jlo = (uj[0] + wj[0] - SCALE) * SCALE + clo
        jhi = (uj[1] + wj[1] - SCALE) * SCALE + chi
        ru, rw = inert_pair_refund(u, uf), inert_pair_refund(w, wf)
        rlo, rhi = ru[0] + rw[0], ru[1] + rw[1]
        gu, gw = manuscript_pair_refund(u, uf), manuscript_pair_refund(w, wf)
        wlo, whi = gu[0] + gw[0], gu[1] + gw[1]
        eu, ew = additional_refund(u, uf), additional_refund(w, wf)
        elo, ehi = eu[0] + ew[0], eu[1] + ew[1]
        assert rlo % 2 == rhi % 2 == 0
        assert max(klo, jlo + rlo, jlo + wlo + rlo // 2, jlo + wlo + elo) <= DEN * truth
        record = bins[q % MODULUS]
        values = (1, truth, klo, khi, jlo, jhi, rlo, rhi, int(rlo > 0), wlo, whi, elo, ehi)
        for i, value in enumerate(values):
            record[i] += value
    counts = [sum(row[i] for row in bins.values()) for i in range(13)]
    positive = {a: row[2] for a, row in sorted(bins.items()) if row[2] > 0}
    certified = sum((lower + DEN - 1) // DEN for lower in positive.values())
    assert counts[:6] == [129, 12, -42_334_755, -42_276_133, -51_321_891, -51_223_333]
    assert certified == 5 <= counts[1]
    print("candidates, true, K endpoints, J endpoints, R endpoints, affected, W and U endpoints:", counts,
          "denominator", DEN)
    print("positive K bins modulo 143:", positive, "certified", certified)
    print("K certificate per bin:", {a: bins[a][:4] for a in positive})


if __name__ == "__main__":
    main()
