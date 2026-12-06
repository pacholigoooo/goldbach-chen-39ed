"""Check the odd divisor kernels by exact integer moments and on the original Chen rows."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import gcd, isqrt, log, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from CheckChen39GapSixStock import wheel


def subset_terms(values, multiply=False):
    terms = [(1 if multiply else 0, 1)]
    for value in values:
        terms += [(t*value if multiply else t+value, -mu) for t, mu in terms]
    return terms


def audit_integer_logs():
    """Compare the half-divisor sum to independently iterated parity walks."""
    checked = 0
    equality5 = 0
    for h in (1, 3, 5, 7, 9):
        for labels in combinations_with_replacement(range(1, 7), h):
            if sum(labels) > 22:
                continue
            total = sum(labels)
            base = [(total-2*t, mu) for t, mu in subset_terms(labels) if 2*t < total]
            prob = [1] + [0]*((1 << h)-1)
            moments = {}
            for s in range(1, 10):
                nxt = [0]*len(prob)
                for state, count in enumerate(prob):
                    if count:
                        for i, value in enumerate(labels):
                            nxt[state ^ (1 << i)] += value*count
                prob = nxt
                if s % 2 == 0:
                    continue
                numerator = sum(mu*t**s for t, mu in base)
                assert numerator == (1 << (h-1))*prob[-1]
                moments[s] = Fraction(numerator, total**s)
            assert moments[1] == (h == 1)
            for s, A in ((3, 10), (5, 91)):
                lower = A*moments[s] - (A-1)*moments[s+2]
                assert lower <= (h == 1) <= moments[s]
            if h == 3 and 90*moments[7] == 91*moments[5]:
                assert len(set(labels)) == 1
                equality5 += 1
            checked += 1
    return checked, equality5


@cache
def primes_to(n):
    flags = bytearray([1])*(n+1)
    flags[:2] = b"\0\0"
    for t in range(2, isqrt(n)+1):
        if flags[t]:
            flags[t*t::t] = bytes((n-t*t)//t+1)
    return [p for p in range(2, n+1) if flags[p]]


TRIAL_PRIMES = primes_to(15000)


@cache
def factors(n):
    if n < 2 or TRIAL_PRIMES[-1]**2 < n:
        raise ValueError(n)
    out = []
    for p in TRIAL_PRIMES:
        if p*p > n:
            break
        while n % p == 0:
            out.append(p)
            n //= p
    if n > 1:
        out.append(n)
    return tuple(out)


Q = 4096


@cache
def bracket(m, d):
    """Exact enclosure of 1-2 log(d)/log(m); the floating guess is verified."""
    if d == 1:
        return (Q, Q)
    k = int(Q*log(d)/log(m))
    right = pow(d, Q)
    low = pow(m, k)
    while low > right:
        low //= m
        k -= 1
    while low*m <= right:
        low *= m
        k += 1
    assert low <= right < low*m
    return max(0, Q-2*(k+1)), Q-2*k


def kernel_box(s, A, x, y):
    """Integer bounds with denominator Q^(2s+2), for 0<=x,y<=1."""
    xl, xu = x
    yl, yu = y
    lo = (xl*yl)**s*((2*A-1)*Q**2-(A-1)*(xu*xu+yu*yu))
    hi = (xu*yu)**s*((2*A-1)*Q**2-(A-1)*(xl*xl+yl*yl))
    return lo, hi


@cache
def signed_bounds(u, w, X, s, A):
    """Short score, full score, and absolute mass of the omitted terms."""
    den = Q**(2*s+2)
    sums = [0]*5
    ds = [(d, mu, bracket(u, d)) for d, mu in subset_terms(factors(u), True) if d*d < u]
    es = [(e, mu, bracket(w, e)) for e, mu in subset_terms(factors(w), True) if e*e < w]
    for d, md, x in ds:
        for e, me, y in es:
            kl, ku = kernel_box(s, A, x, y)
            a, b = (kl, ku) if md == me else (-ku, -kl)
            sums[2] += a
            sums[3] += b
            if (d*e)**1000 <= X**423:
                sums[0] += a
                sums[1] += b
            else:
                sums[4] += ku
    return tuple(Fraction(t, den) for t in sums)


def marked_rights(X, branch, residue):
    lo, hi = 5*X//6, 7*X//8
    results = []
    for q in range(lo+1+(residue-lo-1)%1050, hi+1, 1050):
        u = (q+(8 if branch == "A" else 2))//5
        w = 5*u-2
        if not (lo < 5*u-8 and w <= hi):
            continue
        b = q if branch == "A" else q+6
        fu, fw = factors(u), factors(w)
        if len(fu)%2 != 1 or len(fw)%2 != 1:
            continue
        if len(factors(b)) != 1 or len(factors(b+2)) > 2:
            continue
        labels = sum((factors(v) for v in (q, q+2, q+6, q+8)), ())
        if len(set(labels)) == len(labels):
            results.append((q, u, w, set(labels)))
    return results


def literal_witnesses(X, targets):
    """Directly sieve the original six values; choose the right wheel class by gcd."""
    lo, hi = 5*X//6, 7*X//8
    limit = max(hi+8, targets[-1]-lo+2)
    odd = bytearray([1])*((limit+1)//2)
    odd[0] = 0
    for d in range(3, isqrt(limit)+1, 2):
        if odd[d//2]:
            start = d*d//2
            odd[start::d] = bytes((len(odd)-1-start)//d+1)

    def prime(v):
        return v == 2 or (v > 2 and v%2 == 1 and odd[v//2] == 1)

    small = [d for d in range(2, isqrt(limit)+1) if d**3 <= limit and prime(d)]

    def companion(v):
        # The original Chen predicate allows squares; the audited subfamily is squarefree.
        if isqrt(v)**2 == v:
            return False
        for d in small:
            if d**3 > v:
                break
            if v%d == 0:
                return prime(v//d)
        return True

    rights = {}
    for residue in (347, 647, 353, 653):
        low, high = (lo+1, hi-6) if residue%5 == 2 else (lo+7, hi)
        right = []
        for q in range(low+(residue-low)%1050, high+1, 1050):
            if prime(q) and prime(q+6) and companion(q+2) and companion(q+8):
                values = (q, q+2, q+6, q+8)
                if all(gcd(a,b) == 1 for a,b in combinations(values,2)):
                    right.append((q, prod(values)))
        rights[residue] = right
    represented = set()
    for n in targets:
        base = 347 if gcd((n-347)*(n-345), 5) == 1 else 353
        residue = base if gcd((n-base)*(n-base+2), 7) == 1 else base+300
        for q, right_product in rights[residue]:
            p = n-q
            if prime(p) and companion(p+2) and gcd(p*(p+2), right_product) == 1:
                represented.add((n,q))
    return represented


def audit_rows():
    X = 100_000_000
    rows = {(b, r): marked_rights(X, b, r)
            for b, r in (("A", 347), ("A", 647), ("B", 353), ("B", 653))}
    status = Counter()
    losses = {cut: Counter() for cut in ("cube", 423, 450, 490, 499)}
    # 11 and 13 are the first two primes outside the original wheel.
    bin_keys = [(cut, modulus) for cut in ("cube", 423, 490) for modulus in (11, 11*13)]
    first_miss = {}
    edge_rows = []
    targets = range(150_000_004, 150_006_004, 6)
    represented = set()
    for n in targets:
        counts = Counter()
        sums = {3: Fraction(0), 5: Fraction(0)}
        full_sums = {3: Fraction(0), 5: Fraction(0)}
        full_upper = {3: Fraction(0), 5: Fraction(0)}
        marked = Counter()
        residues = {key: Counter() for key in bin_keys}
        witness_bins = {modulus: Counter() for modulus in (11, 11*13)}
        for q, u, w, right_labels in rows[wheel(n)]:
            p = n-q
            fp, fy = factors(p), factors(p+2)
            if len(fp) != 1 or len(fy) > 2 or len(set(fp+fy)) != len(fp)+len(fy):
                continue
            if right_labels.intersection(fp+fy):
                continue
            true = len(factors(u)) == len(factors(w)) == 1
            frozen = all(len(factors(v)) == 1 and len(factors(v+2)) <= 2 for v in (p,q,q+6))
            assert true == frozen
            if frozen:
                represented.add((n,q))
                for modulus, bins in witness_bins.items():
                    bins[q%modulus] += 1
            counts["points"] += 1
            counts["frozen"] += true
            bad_u = len(factors(u)) > 1
            bad_w = len(factors(w)) > 1
            ru, rw = factors(u)[0], factors(w)[0]
            assert (not bad_u or ru**3 <= u) and (not bad_w or rw**3 <= w)
            cross = bad_u and bad_w and (ru*rw)**1000 <= X**423
            score = 1-int(bad_u)-int(bad_w)+int(cross)
            long_cross = bad_u and bad_w and not cross
            assert score == int(true)-int(long_cross)
            counts["least_score"] += score
            counts["long_cross"] += long_cross
            counts["both_composite"] += bad_u and bad_w
            for cut in losses:
                missed = bad_u and bad_w and (
                    (ru*rw)**3 > X if cut == "cube" else (ru*rw)**1000 > X**cut)
                signed = int(true)-int(missed)
                marked[cut] += signed
                for modulus in (11, 11*13):
                    if (cut, modulus) in residues:
                        residues[cut, modulus][q%modulus] += signed
                if cut == 490 and n == 150005626 and (true or missed):
                    edge_rows.append((p,q,u,w,ru,rw,int(true)-int(missed)))
                if missed:
                    losses[cut][tuple(sorted((len(factors(u)),len(factors(w)))))] += 1
            for s, A in ((3,10), (5,91)):
                short_lo, _, full_lo, full_hi, tail = signed_bounds(u,w,X,s,A)
                if true:
                    assert full_lo == full_hi == short_lo == 1
                else:
                    assert full_lo <= 0
                # Subtracting the actual absolute tail gives a valid finite lower bound.
                sums[s] += short_lo-tail
                full_sums[s] += full_lo
                full_upper[s] += full_hi
        status["targets"] += 1
        status["candidate_pairs"] += counts["points"]
        status["frozen_pairs"] += counts["frozen"]
        status["targets_with_frozen_pair"] += counts["frozen"] > 0
        for key in ("both_composite", "long_cross", "least_score"):
            status[key] += counts[key]
        status["positive_least_score"] += counts["least_score"] > 0
        certified = {}
        for (cut, modulus), bins in residues.items():
            assert all(value <= witness_bins[modulus][a] for a, value in bins.items())
            counted = sum(max(value, 0) for value in bins.values())
            assert max(marked[cut], 0) <= counted <= counts["frozen"]
            certified[cut, modulus] = counted
            status[f"positive_bin{modulus}_{cut}"] += counted > 0
            status[f"certified_count_bin{modulus}_{cut}"] += counted
        for cut in ("cube", 423, 490):
            assert certified[cut, 11] <= certified[cut, 11*13]
        for cut, val in marked.items():
            status[f"positive_least_{cut}"] += val > 0
            if val <= 0 and counts["frozen"] and cut not in first_miss:
                first_miss[cut] = (n, counts["frozen"], val)
        for s, val in sums.items():
            if val > 0:
                assert counts["frozen"] > 0
            status[f"positive_s{s}"] += val > 0
            status[f"positive_full_s{s}"] += full_sums[s] > 0
            status[f"negative_full_s{s}"] += full_upper[s] < 0
    assert (status["targets"], status["candidate_pairs"], status["frozen_pairs"],
            status["targets_with_frozen_pair"]) == (1000, 22587, 5562, 995)
    assert status["negative_full_s3"] == status["negative_full_s5"] == 1000
    assert status["positive_bin143_cube"] == 995
    assert status["certified_count_bin143_cube"] == 5419
    assert represented == literal_witnesses(X, targets)
    return dict(status), {k: dict(v) for k,v in losses.items()}, first_miss, edge_rows


def marked_counterexample():
    n, q = 150002386, 84175997
    u, w = (q+8)//5, q+6
    assert (factors(u), factors(w)) == ((31,199,2729), (179,421,1117))
    assert wheel(n) == ("A", q%1050)
    raw = bracket(u,2729)
    out = {}
    for s,A in ((1,1),(3,10),(5,91)):
        lo,hi = kernel_box(s,A,raw,(Q,Q))
        out[s] = (float(Fraction(lo,Q**(2*s+2))),float(Fraction(hi,Q**(2*s+2))))
    assert out[1][0] > .04 and out[5][1] < .0001
    return out


if __name__ == "__main__":
    print("integer profiles, equal triples:", audit_integer_logs(), flush=True)
    print("negative coefficient magnitudes, rigorous integer brackets:", marked_counterexample(), flush=True)
    print("actual double-Chen rows:", audit_rows())

