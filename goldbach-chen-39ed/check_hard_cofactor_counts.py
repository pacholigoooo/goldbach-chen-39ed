"""Count genuine shared Chen witnesses in the narrow prime-cofactor window."""

import argparse
import json
from math import gcd, isqrt

import numpy as np

from check_balanced_39 import direct_witness, factors_of, right_band
from check_chen_window import trial_factors
from check_segmented_39 import left_flags, odd_primes, offset, trial_chen


def target_row(x, residue):
    first = x + x // 2 + 1
    first += (residue - first) % 30
    return first, (2 * x - first) // 30 + 1


def actual_rights(x, cut):
    """Verify the entire right list independently by trial division, with both endpoints."""
    first = x // 6 + 1
    found = []
    for u in range(first + (11 - first) % 30, 7 * x // 40 + 1, 30):
        q = 5 * u - 8
        if len(trial_factors(u)) != 1 or not trial_chen(q) or not trial_chen(q + 6):
            continue
        factors = [q, *trial_factors(q + 2), q + 6, 5, u]
        if min(q, q + 6, u, *trial_factors(q + 2)) <= cut:
            continue
        if len(factors) == len(set(factors)):
            found.append(q)
    return found


def wider_witness(x, n, cut):
    """Search outside the cofactor interval, retaining the same row and all six squarefree conditions."""
    scale = 3 * x // 5
    lower = x // 6
    upper = 7 * x // 40
    a = lower - (lower - 11) % 30
    b = upper + 1 + (11 - upper - 1) % 30
    while 5 * a - 8 >= 4 * x // 5 or 5 * b - 8 <= 9 * x // 10:
        for u in (a, b):
            q = 5 * u - 8
            if not 4 * x // 5 <= q <= 9 * x // 10 or len(trial_factors(u)) != 1:
                continue
            if direct_witness(n, q, cut, scale):
                p = n - q
                return {"n": n, "p": p, "q": q, "u": u,
                        "factorizations": [trial_factors(v) for v in (p, p+2, q, q+2, q+6, q+8)]}
        a -= 30
        b += 30
    return None


def count_from_left(first, length, rights, left, j0):
    """Accumulate from eligible left endpoints and test divisibility of p*(p+2)."""
    p_values = (np.flatnonzero(left) + j0) * np.int64(6) + 5
    p_values = p_values[p_values % 30 == (first - 17) % 30]
    left_products = p_values * (p_values + np.int64(2))
    counts = np.zeros(length, dtype=np.uint32)
    for q, _ in rights:
        begin = np.searchsorted(p_values, first - q)
        end = np.searchsorted(p_values, first + 30 * length - q)
        products = left_products[begin:end]
        allowed = np.ones(len(products), dtype=np.bool_)
        factors = [q, q + 6, *trial_factors(q + 2), *trial_factors(q + 8)]
        for r in factors:
            allowed &= products % r != 0
        positions = (p_values[begin:end][allowed] + q - first) // 30
        counts[positions] += 1
    return counts


def alternate_target(x, n, cut):
    """Count true witnesses with p+2=5v and Chen v inside the original narrow q interval."""
    if not (10000 <= x <= 10**9 and x + x // 2 < n <= 2*x and n % 30 in (4,16) and 2 <= cut < x // 6):
        raise ValueError("The alternate rows need a target congruent to 4 or 16 mod 30 in the physical window")
    double = n % 30 == 16
    residue = 23 if double else 11
    scale = 3*x // 5
    lo = max(5*(x//6+1)-8, scale+1, n-2*scale)
    hi = min(5*(7*x//40)-8, 2*scale, n-scale-1)
    candidates = np.arange(lo + (residue-lo) % 30, hi+1, 30, dtype=np.int64)
    for r in range(2, cut+1):
        if len(trial_factors(r)) != 1:
            continue
        p = n-candidates
        v = (p+2)//5
        if double:
            u = (candidates+2)//5
            tail = (u,u+2)
        else:
            tail = (candidates+2,)
        keep = np.ones(len(candidates), dtype=np.bool_)
        for form in (v,v+2,p,candidates,candidates+6,candidates+8,*tail):
            keep &= form % r != 0
        candidates = candidates[keep]
    witnesses = []
    for candidate in candidates:
        q = int(candidate)
        p = n-q
        v = (p+2)//5
        primes = [p,q,q+6,v]
        forms = {"v+2":v+2,"q+8":q+8}
        if double:
            u = (q+2)//5
            primes.append(u)
            forms["u+2"] = u+2
        else:
            forms["q+2"] = q+2
        if any(len(trial_factors(form)) != 1 for form in primes):
            continue
        tails = {name:trial_factors(val) for name,val in forms.items()}
        if any(len(factors) > 2 for factors in tails.values()):
            continue
        factors = primes + [r for row in tails.values() for r in row]
        witness = {"p":p,"q":q,"v":v,"tail_factors":tails,
                   "normalized_squarefree":len(set(factors)) == len(factors)}
        if double:
            witness["u"] = u
        witnesses.append(witness)
    return {"X":x,"n":n,"cut":cut,"after_presieve":len(candidates),"witnesses":witnesses}


def factor_profile(first, stride, length, primes):
    """Count factors with multiplicity, and detect repeated factors on one wheel row."""
    last = first + stride*(length-1)
    remainder = np.arange(first, last+1, stride, dtype=np.int64)
    omega = np.zeros(length, dtype=np.uint8)
    smallest = np.full(length, last+1, dtype=np.int64)
    squarefree = np.ones(length, dtype=np.bool_)
    for prime in primes:
        if prime*prime > last:
            break
        if stride % prime == 0:
            if first % prime == 0:
                raise ArithmeticError("The requested wheel form has a fixed prime divisor")
            continue
        power = prime
        while power <= last:
            start = -first * pow(stride, -1, power) % power
            if start < length:
                remainder[start::power] //= prime
                omega[start::power] += 1
                if power == prime:
                    smallest[start::power] = np.minimum(smallest[start::power], prime)
                elif power == prime*prime:
                    squarefree[start::power] = False
            power *= prime
    residual_prime = remainder > 1
    omega += residual_prime
    smallest[residual_prime] = np.minimum(smallest[residual_prime], remainder[residual_prime])
    return omega, smallest, squarefree


def prime_q_parity(x, targets, cut):
    """Split actual P2(q+6) witnesses by primality and by the two companion conditions."""
    if not (10000 <= x <= 10**9 and 7 <= cut < x//6):
        raise ValueError("Use a supported X and a cutoff below the cofactor interval")
    if any(not (x+x//2 < n <= 2*x and n % 30 in (4, 16)) for n in targets):
        raise ValueError("The requested targets must lie in the hard rows of the right window")
    first = 5*x//6 + 1
    first += (47-first) % 150
    last = 7*x//8
    q_values = np.arange(first, last+1, 150, dtype=np.int64)
    primes = [int(2*i+1) for i in np.flatnonzero(odd_primes(isqrt(2*x+8))) if i >= 2]
    q_omega, _, _ = factor_profile(first, 150, len(q_values), primes)
    v_omega, v_min, v_sf = factor_profile(first+2, 150, len(q_values), primes)
    t_omega, t_min, t_sf = factor_profile(first+6, 150, len(q_values), primes)
    u_omega, u_min, u_sf = factor_profile((first+8)//5, 30, len(q_values), primes)
    keep = ((q_omega == 1) & (t_omega <= 2) & (v_omega <= 15) & (u_omega <= 15) &
            (t_min > cut) & (v_min > cut) & (u_min > cut) & v_sf & t_sf & u_sf)
    # Bit 2 marks a prime t, bit 1 marks a P2 v, and bit 0 marks a prime u.
    codes = 4*(t_omega == 1).astype(int) + 2*(v_omega <= 2).astype(int) + (u_omega == 1)
    global_bins = np.bincount(codes[keep], minlength=8)
    checked = [0]*8
    checked_rows = {n: [0]*8 for n in targets}
    vector_rows = {n: [0]*8 for n in targets}
    scale = 3*x//5
    small_primes = [d for d in primes if d <= cut]
    for index, candidate in enumerate(q_values):
        q = int(candidate)
        t, v, u = q+6, q+2, (q+8)//5
        # An independent trial sieve walks the full row, including rejected points.
        if any(value % d == 0 for d in small_primes for value in (q, t, v, u)):
            continue
        qf, tf, vf, uf = (factors_of(value, primes) for value in (q, t, v, u))
        right_factors = [*qf, *tf, *vf, *uf, 5]
        if (len(qf) != 1 or len(tf) > 2 or len(vf) > 15 or len(uf) > 15 or min(qf+tf+vf+uf) <= cut or
                len(set(right_factors)) != len(right_factors)):
            continue
        code = 4*(len(tf) == 1) + 2*(len(vf) <= 2) + (len(uf) == 1)
        checked[code] += 1
        if not keep[index] or code != codes[index]:
            raise ArithmeticError(f"Factor or sign disagreement at q={q}")
        for n in targets:
            p = n-q
            if not scale < p <= 2*scale:
                continue
            pf, pf2 = factors_of(p, primes), factors_of(p+2, primes)
            left_factors = pf + pf2
            if (len(pf) == 1 and len(pf2) <= 2 and min(left_factors) > cut and
                    len(set(left_factors + right_factors)) == len(left_factors + right_factors)):
                checked_rows[n][code] += 1
    if checked != global_bins.tolist():
        raise ArithmeticError("The two full-row factor counts disagree")
    for n in targets:
        p0 = n - int(q_values[-1])
        # Reversing the q list makes p an increasing arithmetic progression.
        po, pmin, psf = factor_profile(p0, 150, len(q_values), primes)
        vo, vmin, vsf = factor_profile(p0+2, 150, len(q_values), primes)
        left = ((po == 1) & (vo <= 2) & (pmin > cut) & (vmin > cut) & psf & vsf)[::-1]
        p_values = n-q_values
        positions = np.flatnonzero(keep & left & (p_values > scale) & (p_values <= 2*scale))
        for idx in positions:
            p, q = int(p_values[idx]), int(q_values[idx])
            if gcd(p*(p+2), q*(q+2)*(q+6)*(q+8)) == 1:
                vector_rows[n][int(codes[idx])] += 1
        if checked_rows[n] != vector_rows[n]:
            raise ArithmeticError(f"Target-level parity counts disagree at n={n}")
    return {"X":x,"cut":cut,"q_mod_150":47,"bin_bits":["prime(q+6)","P2(q+2)","prime((q+8)/5)"],
            "right_bins":checked,"target_bins":checked_rows}


def count_row(x, residue, scale, cut, rights, left, j0, audit_count, audit_all):
    first, length = target_row(x, residue)
    counts = np.zeros(length, dtype=np.uint32)
    for q, divisors in rights:
        p0 = first - q
        start = (p0 - 5) // 6 - j0
        if start < 0 or start + 5 * (length - 1) >= len(left):
            raise ArithmeticError("A left endpoint escaped its physical block")
        mask = left[start:start + 5 * length:5].copy()
        for r in divisors:
            if gcd(30, r) != 1:
                raise ArithmeticError("The right sieve returned a wheel prime")
            inv = pow(30, -1, r)
            mask[(-p0 * inv) % r::r] = False
            mask[(-(p0 + 2) * inv) % r::r] = False
        counts += mask
    if audit_all:
        other = count_from_left(first, length, rights, left, j0)
        if not np.array_equal(counts, other):
            n = first + 30 * int(np.flatnonzero(counts != other)[0])
            raise ArithmeticError(f"Counting by left and right endpoints disagrees at n={n}")
    lo = int(np.argmin(counts))
    hi = int(np.argmax(counts))
    sample = {lo, hi, *np.linspace(0, length - 1, min(length, audit_count), dtype=int).tolist()}
    for i in sample:
        n = first + 30 * i
        check = sum(direct_witness(n, q, cut, scale) for q, _ in rights)
        if check != counts[i]:
            raise ArithmeticError(f"Trial division disagrees for n={n}: {check} vs. {counts[i]}")
    return {
        "residue": residue, "targets": length, "missing": int(np.count_nonzero(counts == 0)),
        "minimum": int(counts[lo]), "first_at_minimum": first + 30 * lo,
        "maximum": int(counts[hi]), "first_at_maximum": first + 30 * hi,
        "total_representations": int(counts.sum(dtype=np.uint64)), "audited_targets": len(sample),
    }


def check(x, cut, audit_count, audit_all=False):
    if not 10000 <= x <= 10**9 or not 7 <= cut < x // 6 or audit_count < 2:
        raise ValueError("Use 10000 <= X <= 10^9, 7 <= cutoff < X/6 and at least two audit targets")
    scale = 3 * x // 5
    j0 = (scale - 5) // 6 + 1
    j1 = (2 * scale - 5) // 6
    primes = [2 * int(i) + 1 for i in np.flatnonzero(odd_primes(isqrt(2 * scale + 2))) if i >= 2]
    quotients = odd_primes((2 * scale + 2) // 5)
    left = np.empty(j1 - j0 + 1, dtype=np.bool_)
    for start in range(j0, j1 + 1, 2**19):
        end = min(j1 + 1, start + 2**19)
        left[start - j0:end - j0] = left_flags(start, end - 1, primes, quotients, True)
    qlo = 5 * (x // 6 + 1) - 8
    qstop = 5 * (7 * x // 40) - 8 + 1
    rights = [(q, ds) for q, ds in right_band(qlo, qstop, left, j0, primes, cut) if q % 150 == 47]
    if [q for q, _ in rights] != actual_rights(x, cut):
        raise ArithmeticError("The sieve and trial division give different right endpoints")
    p0 = 6 * j0 + 5
    for r in primes:
        if r > cut:
            break
        left[offset(p0 + 2, r)::r] = False
    for v in range(isqrt(p0 + 1) + 1, isqrt(6 * j1 + 7) + 1):
        if v * v % 6 == 1:
            left[(v * v - 7) // 6 - j0] = False
    rows = [count_row(x, res, scale, cut, rights, left, j0, audit_count, audit_all) for res in (4, 16)]
    return {"X": x, "cut": cut, "right_endpoints": len(rights), "audited_all_counts": audit_all, "rows": rows}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("X", type=int)
    parser.add_argument("--cut", type=int, default=31)
    parser.add_argument("--audit-targets", type=int, default=32)
    parser.add_argument("--audit-all", action="store_true", help="Count every target again from the left")
    parser.add_argument("--wider-witness", type=int, nargs="+", help="Check specified targets outside the narrow row interval")
    parser.add_argument("--alternate-row-target", type=int, help="Check a different mod 30 row inside the same q interval")
    parser.add_argument("--prime-q-parity", type=int, nargs="*", help="Count the joint right conditions, optionally at given hard targets")
    args = parser.parse_args()
    if args.prime_q_parity is not None:
        print(json.dumps(prime_q_parity(args.X, args.prime_q_parity, args.cut)))
    elif args.alternate_row_target is not None:
        print(json.dumps(alternate_target(args.X, args.alternate_row_target, args.cut)))
    elif args.wider_witness:
        print(json.dumps([wider_witness(args.X, n, args.cut) for n in args.wider_witness]))
    else:
        print(json.dumps(check(args.X, args.cut, args.audit_targets, args.audit_all)))
