"""Enumerate the real left- and right-masked joint second moment, with sign bounds."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from math import isqrt

import numpy as np

from Chen39RightParityCensus import factors_in_progression, floor_power, primes_up_to


def census(x, n, cut, wheel, stride, block_size):
    assert x+x//2 < n <= 2*x and n % 30 in (4, 16)
    assert stride in (150, 1050) and wheel % 150 == 47
    lo, hi = 5*x//6, 7*x//8
    first = lo+1+(wheel-lo-1) % stride
    size = 1+(hi-first)//stride
    primes = primes_up_to(isqrt(max(hi+8, n-first+2)))
    a, c, tau, k = Q(105, 1000), Q(1, 1000), Q(1, 5), 3
    cut_t, cut_c, mark = (floor_power(x, z) for z in (a, c, tau))
    good_prime_v = good_semi_v = bad_t = bad_u = bad_both = 0
    intersections = np.zeros(4, dtype=np.int64)
    all_intersections = np.zeros(4, dtype=np.int64)

    for i in range(0, size, block_size):
        block = min(block_size, size-i)
        qs = first+stride*(i+np.arange(block, dtype=np.int64))
        right = [qs, qs+6, qs+2, (qs+8)//5]
        left = [n-qs, n-qs+2]
        qo, _, _ = factors_in_progression(int(qs[0]), stride, block, primes)
        to, tr, tf = factors_in_progression(int(right[1][0]), stride, block, primes)
        vo, vr, vf = factors_in_progression(int(right[2][0]), stride, block, primes)
        uo, ur, uf = factors_in_progression(int(right[3][0]), stride//5, block, primes)
        po, _, _ = factors_in_progression(int(left[0][-1]), stride, block, primes)
        p2o, p2r, p2f = factors_in_progression(int(left[1][-1]), stride, block, primes)
        mask = ((qo == 1) & (po[::-1] == 1) & (p2o[::-1] <= 2) & (p2r[::-1] > cut)
                & p2f[::-1] & tf & vf & uf
                & (tr > max(cut, cut_t)) & (vr > max(cut, cut_c)) & (ur > max(cut, cut_c)))
        for r in right:
            for z in left:
                mask &= np.gcd(r, z) == 1
        for j, r in enumerate(right):
            for z in right[:j]:
                mask &= np.gcd(r, z) == 1
        assert np.all(np.gcd(left[0], left[1]) == 1)
        ab, ac, bc = (to == 1) & (vo <= 2), (to == 1) & (uo == 1), (vo <= 2) & (uo == 1)
        prepared = mask & (to <= 2) & (vo <= 15) & (uo <= 15)
        for j, event in enumerate((ab, ac, bc, ab & ac)):
            all_intersections[j] += np.count_nonzero(mask & event)
            intersections[j] += np.count_nonzero(prepared & event)
        mask &= (to <= 2) & (vo <= 2) & (uo <= 2)
        good = mask & (to == 1) & (uo == 1)
        good_prime_v += np.count_nonzero(good & (vo == 1))
        good_semi_v += np.count_nonzero(good & (vo == 2))
        unmarked_t = (to == 2) & (tr > mark)
        unmarked_u = (uo == 2) & (ur > mark)
        bad_t += np.count_nonzero(mask & unmarked_t & (uo == 1))
        bad_u += np.count_nonzero(mask & (to == 1) & unmarked_u)
        bad_both += np.count_nonzero(mask & unmarked_t & unmarked_u)

    assert (lo+1)**100 > x**99 and hi+8 < x and (cut+1)**10 > x
    # At v=rs, y=log(r)/log(v) is in [.1,.5], so j(v) >= .18.
    target_lo = Q(99, 100)*(int(good_prime_v)+Q(18, 100)*int(good_semi_v))
    target_hi = int(good_prime_v)+Q(1, 2)*int(good_semi_v)
    single = (1-2*tau)**(4*k+2)/2
    double = Q(3, 4)*(1-2*tau)**(8*k)
    debit_hi = single*int(bad_t+bad_u) + double*int(bad_both)
    strict = good_prime_v+good_semi_v == 0 and bad_t+bad_u+bad_both > 0
    print("X n wheel/mod cut:", x, n, wheel, stride, cut)
    print("P2(t), P15(v,u) carrier, joint intersections AB, AC, BC, ABC:", *map(int, intersections))
    print("full rough carrier, joint intersections AB, AC, BC, ABC:", *map(int, all_intersections))
    if (x, cut, wheel, stride) == (10**9, 31, 47, 150):
        expected = {1855519654: (28, 8, 24, 0), 1843006426: (27, 3, 25, 0)}
        if n in expected:
            assert tuple(map(int, intersections)) == expected[n]
    print("target v-prime / v-semiprime; signed single-t / single-u / double:",
          good_prime_v, good_semi_v, bad_t, bad_u, bad_both)
    print("rigorous S/log(X) lower and upper:", float(target_lo-debit_hi), float(target_hi),
          "(strictly negative)" if strict else "")
    return (int(good_prime_v+good_semi_v), strict, target_lo-debit_hi)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("X", type=int)
    parser.add_argument("n", type=int, nargs="+")
    parser.add_argument("--cut", type=int, default=31)
    parser.add_argument("--wheel", type=int, default=47)
    parser.add_argument("--mod", type=int, choices=[150, 1050], default=150)
    parser.add_argument("--block-size", type=int, default=700000)
    args = parser.parse_args()
    for target in args.n:
        census(args.X, target, args.cut, args.wheel, args.mod, args.block_size)
