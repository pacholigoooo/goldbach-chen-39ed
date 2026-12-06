"""Enumerate an actual right zero mode in its original physical wheel."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from math import gcd, isqrt

import numpy as np


def floor_power(x, exponent):
    numerator, denominator = exponent.numerator, exponent.denominator
    target = x**numerator
    lo, hi = 0, x+1
    while hi-lo > 1:
        middle = (lo+hi)//2
        if middle**denominator <= target:
            lo = middle
        else:
            hi = middle
    return lo


def primes_up_to(bound):
    flags = bytearray(b"\x01")*(bound+1)
    flags[:2] = b"\x00\x00"
    for p in range(2, isqrt(bound)+1):
        if flags[p]:
            flags[p*p::p] = b"\x00"*((bound-p*p)//p+1)
    return [p for p in range(2, bound+1) if flags[p]]


def factors_in_progression(start, stride, size, primes):
    """Return Omega, least prime factor and squarefree mask, with multiplicity."""
    end = start + stride*(size-1)
    residual = start + stride*np.arange(size, dtype=np.int64)
    least = residual.copy()
    omega = np.zeros(size, dtype=np.int8)
    squarefree = np.ones(size, dtype=bool)
    assert gcd(start, stride) == 1
    for p in primes:
        if p*p > end:
            break
        if stride % p == 0:
            continue
        pk = p
        while pk <= end:
            offset = (-start*pow(stride, -1, pk)) % pk
            if offset < size:
                section = slice(offset, size, pk)
                omega[section] += 1
                residual[section] //= p
                if pk == p:
                    np.minimum(least[section], p, out=least[section])
                if pk == p*p:
                    squarefree[section] = False
            pk *= p
    large = residual > 1
    omega += large
    least[large] = np.minimum(least[large], residual[large])
    return omega, least, squarefree


def cross_check_counts(first, upper, cut, cut_t, cut_c, beta, x, half_mark, gaps):
    from sympy import factorint, isprime

    answer = np.zeros((2, 3), dtype=np.int64)
    for q in range(first, upper+1, 1050):
        if not isprime(q):
            continue
        v, t, u = q+2, q+6, (q+8)//5
        vf, tf, uf = factorint(v), factorint(t), factorint(u)
        if any(e > 1 for factors in (vf, tf, uf) for e in factors.values()):
            continue
        r = int(min(tf))
        if r <= max(cut, cut_t) or min(min(vf), min(uf)) <= max(cut, cut_c):
            continue
        if len(tf) == 1:
            column = 0
        elif len(tf) == 2 and r**beta.denominator < x**beta.numerator:
            if any(r**lo.denominator >= x**lo.numerator and
                   r**hi.denominator <= x**hi.numerator for lo, hi in gaps):
                continue
            column = 1 if r <= half_mark else 2
        else:
            continue
        if len(vf) <= 15 and len(uf) <= 15:
            answer[0, column] += 1
        if len(vf) <= 2 and len(uf) == 1:
            answer[1, column] += 1
    return answer


def census(x, wheel, extra_rough, block_size, cross_check=False):
    assert x >= 10**9 and wheel % 150 == 47 and 0 <= wheel < 1050
    assert all(gcd(wheel+h, 1050) == 1 for h in (0, 2, 6))
    assert gcd((wheel+8)//5, 210) == 1
    lower, upper = 5*x//6, 7*x//8
    first = lower+1+(wheel-lower-1) % 1050
    size = 1+(upper-first)//1050
    a, beta, c = Q(105, 1000), Q(491, 1000), Q(1, 1000)
    high_a, near_square, high_c = (floor_power(x, y) for y in (a, beta, c))
    half_mark = floor_power(x, (1-a)/3)
    gaps = [(Q(29, 100), Q(296, 1000)), (Q(2, 5), Q(401, 1000))]
    # At a closed lower endpoint, only r with r^den >= x^num are removed.
    cuts = []
    for lo, hi in gaps:
        floor_lo = floor_power(x, lo)
        ceil_lo = floor_lo if floor_lo**lo.denominator == x**lo.numerator else floor_lo+1
        cuts.append((ceil_lo, floor_power(x, hi)))
    primes = primes_up_to(isqrt(upper+8))
    counts = np.zeros((2, 3), dtype=np.int64)
    exponent_edges = [min(beta, a+j*Q(1, 50)) for j in range(21)]
    assert exponent_edges[0] == a and exponent_edges[-1] == beta
    power_edges = [floor_power(x, edge) for edge in exponent_edges[1:]]
    semi_bins = np.zeros((2, len(power_edges)), dtype=np.int64)
    for i in range(0, size, block_size):
        block = min(size-i, block_size)
        start = first + 1050*i
        qo, _, _ = factors_in_progression(start, 1050, block, primes)
        vo, vp, vs = factors_in_progression(start+2, 1050, block, primes)
        to, tp, ts = factors_in_progression(start+6, 1050, block, primes)
        uo, up, us = factors_in_progression((start+8)//5, 210, block, primes)
        rough = ((qo == 1) & ts & vs & us & (tp > max(extra_rough, high_a))
                 & (vp > max(extra_rough, high_c)) & (up > max(extra_rough, high_c)))
        semi = (to == 2) & (tp > high_a) & (tp <= near_square)
        if near_square**beta.denominator == x**beta.numerator:
            semi &= tp < near_square
        for lo, hi in cuts:
            semi &= (tp < lo) | (tp > hi)
        for row, companions in enumerate(((vo <= 15) & (uo <= 15), (vo <= 2) & (uo == 1))):
            stock = rough & companions
            counts[row] += [np.count_nonzero(stock & (to == 1)),
                            np.count_nonzero(stock & semi & (tp <= half_mark)),
                            np.count_nonzero(stock & semi & (tp > half_mark))]
            groups = np.searchsorted(power_edges, tp[stock & semi], side="left")
            semi_bins[row] += np.bincount(groups, minlength=len(power_edges))
    # Throughout this window, .99 log X < log q < log X for X >= 10^9.
    assert (lower+1)**100 > x**99 and upper < x
    if cross_check:
        direct = cross_check_counts(first, upper, extra_rough, high_a, high_c,
                                    beta, x, half_mark, gaps)
        assert np.array_equal(counts, direct)
        print("independent factorint census agrees")
    print(f"X={x}, wheel={wheel}, additional rough cutoff={extra_rough}, lengths={size}")
    for row, label in enumerate(("P15(v), P15(u)", "P2(v), u prime")):
        prime, semi_half, semi_full = map(int, counts[row])
        pos, neg = semi_half+2*semi_full, 2*prime
        assert pos+neg > 0
        lower_ratio = Q(99*pos-100*neg, 99*pos+100*neg)
        upper_ratio = Q(100*pos-99*neg, 100*pos+99*neg)
        print(label, "primes, marked semis, unmarked semis:", prime, semi_half, semi_full,
              "signed logarithmic ratio within", float(lower_ratio), float(upper_ratio))
        # The normalized second von Mangoldt weight at t=rs is 2y(1-y)
        # with y=log(r)/log(t) in [0,1/2]. The prime weight is exactly one.
        assert int(semi_bins[row].sum()) == semi_half+semi_full
        assert (lower+7)**100 > x**99 and upper+6 < x
        pos_lo, pos_hi = Q(0), Q(0)
        for i, count in enumerate(semi_bins[row]):
            y_lo = exponent_edges[i]
            y_hi = min(Q(1, 2), exponent_edges[i+1]*100/99)
            pos_lo += int(count)*2*y_lo*(1-y_lo)*Q(99, 100)
            pos_hi += int(count)*2*y_hi*(1-y_hi)
        sign_lo = (pos_lo-prime)/(pos_lo+prime)
        sign_hi = (pos_hi-Q(99, 100)*prime)/(pos_hi+Q(99, 100)*prime)
        print("normalized second von Mangoldt signed logarithmic ratio within",
              float(sign_lo), float(sign_hi))
    return counts


def easy_endpoints(x, wheel, extra_rough, block_size, cross_check=False):
    """Count q,t prime and both undivided companions squarefree in P2."""
    assert x >= 10**9 and wheel % 150 == 11
    assert all(gcd(wheel+h, 1050) == 1 for h in (0, 2, 6, 8))
    lo, upper = 5*x//6, 7*x//8
    first = lo+1+(wheel-lo-1) % 1050
    size = 1+(upper-first)//1050
    primes = primes_up_to(isqrt(upper+8))
    high = max(extra_rough, floor_power(x, Q(15, 10000)))
    high_t = max(extra_rough, floor_power(x, Q(105, 1000)))
    result = np.zeros((2, 2), dtype=np.int64)
    for i in range(0, size, block_size):
        block = min(size-i, block_size)
        start = first+1050*i
        qo, _, _ = factors_in_progression(start, 1050, block, primes)
        to, tp, _ = factors_in_progression(start+6, 1050, block, primes)
        vo, vp, vs = factors_in_progression(start+2, 1050, block, primes)
        uo, up, us = factors_in_progression(start+8, 1050, block, primes)
        accepted = (qo == 1) & (to == 1) & (tp > high_t) & vs & us & (vp > high) & (up > high)
        for j in (1, 2):
            for k in (1, 2):
                result[j-1, k-1] += np.count_nonzero(accepted & (vo == j) & (uo == k))
    if cross_check:
        from sympy import factorint, isprime
        direct = np.zeros((2, 2), dtype=np.int64)
        for q in range(first, upper+1, 1050):
            if not isprime(q) or not isprime(q+6) or q+6 <= high_t:
                continue
            vf, uf = factorint(q+2), factorint(q+8)
            if any(exponent != 1 for factors in (vf, uf) for exponent in factors.values()):
                continue
            if len(vf) <= 2 and len(uf) <= 2 and min(min(vf), min(uf)) > high:
                direct[len(vf)-1, len(uf)-1] += 1
        assert np.array_equal(result, direct)
        print("independent factorint easy-endpoint census agrees")
    # Pairwise differences of the four shifts have factors only 2 and 3.
    # All four original forms are units at 2,3 on these wheels.
    assert (lo+1)**100 > x**99 and upper+8 < x
    exponent = Q(9, 100) if 11**100 > x**9 else Q(15, 10000)
    jmin = 2*exponent*(1-exponent)
    mass = sum(int(result[j, k])*jmin**(j+k) for j in (0, 1) for k in (0, 1))
    print("X, easy wheel, endpoint count:", x, wheel, int(result.sum()))
    print("Omega(v,u)=(1,1),(1,2),(2,1),(2,2):", *map(int, result.flat))
    print("normalized easy zero-mode lower:", float(Q(99, 100)*mass), flush=True)
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("X", type=int, nargs="+", default=[10**9])
    parser.add_argument("--wheel", type=int, default=347)
    parser.add_argument("--cut", type=int, default=0)
    parser.add_argument("--block-size", type=int, default=750000)
    parser.add_argument("--cross-check", action="store_true", help="cross-check all counts with SymPy")
    parser.add_argument("--easy-endpoints", action="store_true",
                        help="use the undivided q+8 and report the two genuine P2 coordinates")
    args = parser.parse_args()
    for x in args.X:
        if args.easy_endpoints:
            easy_endpoints(x, args.wheel, args.cut, args.block_size, args.cross_check)
        else:
            census(x, args.wheel, args.cut, args.block_size, args.cross_check)
