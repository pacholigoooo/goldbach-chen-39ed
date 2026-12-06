"""Check the independence sums, physical divisor corrections and integral bounds for 39ed."""

from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import gcd, isqrt, prod
from random import Random

from CheckChen39SieveCutoff import divisors_with_sign, factors


def graph_bounds():
    count = 0
    for size in range(7):
        possible = list(combinations(range(size), 2))
        subsets = []
        for vertex_mask in range(1 << size):
            internal = sum(1 << i for i, (a, b) in enumerate(possible)
                           if (vertex_mask >> a) & (vertex_mask >> b) & 1)
            subsets.append((internal, (-1) ** vertex_mask.bit_count()))
        for edge_mask in range(1 << len(possible)):
            total = sum(sign for mask, sign in subsets if not (mask & edge_mask))
            assert abs(int(size == 0) - total) <= edge_mask.bit_count()
            count += 1
    return count


def genuine_graph_rows():
    rows = corrected = hit = 0
    for scale in (10**6, 10**7):
        for i in range((scale // 2 - 53) // 1050 + 1, (scale - 53) // 1050 + 1):
            w, p = 11 + 210*i, 53 + 1050*i
            if len(factors(p)) != 1:
                continue
            small = {q for q in factors(w) if q**3 < scale}
            top = {q for q in small if (2*q)**3 >= scale}
            mid = {q for q in small - top if 11 <= q <= 43}
            rest = small - top - mid
            edges = [a*b for a, b in combinations(sorted(mid), 2) if a*b <= 1050 and a*a*b > 2200]
            f = sum(sign for d, sign in divisors_with_sign(sorted(mid)) if all(d % e for e in edges))
            true = int(not small)
            whole = sum(sign for d, sign in divisors_with_sign(sorted(small-top))
                        if all(d % e for e in edges))
            graph_correction = (int(not mid) - f) if not rest else 0
            top_correction = int(not (mid or rest) and bool(top))
            assert true == whole + graph_correction - top_correction
            assert abs(graph_correction) <= len(edges)
            hit += bool(edges)
            corrected += bool(graph_correction)
            rows += 1
    assert corrected
    return rows, hit, corrected


def negative_physical_correction():
    """Verify a negative graph correction by Lucas certificates and exact integer powers."""
    x = 10**30
    mid = [86011, 88211, 652019, 674017, 40002257]
    w = prod(mid)
    p = 5*w - 2
    q = 1618676667021209196493
    certificates = {
        q: (2, {2: 2, 3: 2, 7: 1, 13: 1, 23: 1, 421: 1, 644863: 1, 79129573: 1}),
        p: (2, {2: 2, 71: 1, 127: 1, 11423: 1, q: 1}),
    }

    def prove_prime(n):
        if n < 10**8:
            assert n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))
            return
        witness, divisors = certificates[n]
        assert prod(r**e for r, e in divisors.items()) == n-1 and pow(witness, n-1, n) == 1
        for r in divisors:
            prove_prime(r)
            assert gcd(pow(witness, (n-1)//r, n)-1, n) == 1

    for n in [p, *mid]:
        prove_prime(n)
    assert w % 210 == 11 and x//2 < p <= x
    assert all(x**156 < a**1000 <= x**265 for a in mid)
    edges = [a*b for a, b in combinations(mid, 2) if (a*b)**1000 <= x**421 and (a*a*b)**1000 > x**578]
    assert edges == [mid[0]*mid[4], mid[1]*mid[4], mid[2]*mid[3]]
    score = sum(sign for d, sign in divisors_with_sign(mid) if all(d % e for e in edges))
    assert score == 1 and sum(sign for _, sign in divisors_with_sign(mid)) == 0
    return p, -score


def log_enclosure(value):
    """Rational atanh series bounds for log(value), 1 <= value <= 3."""
    assert 1 <= value <= 3
    z = (value - 1) / (value + 1)
    term = z
    lower = F(0)
    for j in range(10):
        lower += 2*term/(2*j+1)
        term *= z*z
    return lower, lower + 2*term/(21*(1-z*z))


def reciprocal_integral(b, forced, cells=1024):
    gamma = 1-b
    left = F(2,5) if forced else 2*gamma/3
    step = (b-left) / cells
    scale = 10**16
    units_low = units_high = 0

    def ratio(t):
        return (3*t-1)/(1-2*t) if forced else (2*t-gamma)/(gamma-t)

    low_log, _ = log_enclosure(ratio(left))
    for _ in range(cells):
        right = left + step
        next_low, next_high = log_enclosure(ratio(right))
        # The logarithm increases and 1/t decreases throughout each cell.
        rectangle_low = scale*step*low_log/right
        rectangle_high = scale*step*next_high/left
        units_low += rectangle_low.numerator // rectangle_low.denominator
        units_high += -(-rectangle_high.numerator // rectangle_high.denominator)
        left, low_log = right, next_low
    return F(units_low,scale), F(units_high,scale)


def suffix_checks():
    unit = 12000
    margin = 1
    rng = Random(3904)
    splits = coefficients = triples = 0
    for b in (5040, 5143, 5244, 5280, 5330):
        gamma, top = unit-b-2*margin, b+margin
        def forbidden(xs):
            return len(xs) >= 2 and sum(xs) <= top and sum(xs)+min(xs) > gamma
        for _ in range(1100):
            total = rng.randint(1, b)
            cuts = sorted({0, total, *(rng.randrange(total+1) for _ in range(rng.randrange(2,9)))})
            xs = sorted((y-x for x, y in zip(cuts,cuts[1:])), reverse=True)
            if xs[0] >= unit//3-8:
                continue
            if any(forbidden(tag) for k in range(2,len(xs)+1) for tag in combinations(xs,k)):
                continue
            for m in range(unit//2-1, 2*unit//3+2, 19):
                r = xs[0]
                for i, x in enumerate(xs[1:], 1):
                    assert x-sum(xs[i+1:]) <= unit-2*total-2*margin
                    if r+x <= unit-m-margin:
                        r += x
                assert 2*total-m+margin <= r <= unit-m-margin
                splits += 1
        labels = range(gamma-top+1, 2*top-gamma, 23)
        for k in range(1,4):
            for multiset in combinations_with_replacement(labels,k):
                if sum(multiset) > b:
                    continue
                support = sorted(set(multiset))
                coefficient = 0
                for size in range(len(support)+1):
                    for group in combinations(support,size):
                        if all(not forbidden(tag) for j in range(2,size+1) for tag in combinations(group,j)):
                            coefficient += (-1)**size
                expected = (-1)**(k+1) if len(support)==k and forbidden(multiset) else 0
                assert coefficient == expected
                coefficients += 1
                triples += k==3 and coefficient==1
    log_two, _ = log_enclosure(F(2))
    _, log_three_upper = log_enclosure(F(3))
    assert 1-log_three_upper+log_two*(2*log_two-1)/2 > F(35,1000)
    assert triples > 0
    return splits, coefficients, triples


def fourth_order_checks():
    unit = 10000
    checked = negative_four = nested_three = 0
    for b in (4450, 4500, 4540, 4600):
        gamma = unit-b-2
        min_label = gamma-(b+1)
        # Distinct labels denote distinct primes. Repeated labels denote prime powers.
        labels = range(min_label+1, unit//3-7, 77)
        for k in range(2,5):
            for multiset in combinations_with_replacement(labels,k):
                t = sum(multiset)
                if not b-160 < t <= b:
                    continue
                support = set(multiset)
                banned = []
                for size in range(2,len(support)+1):
                    banned.extend(set(xs) for xs in combinations(support,size) if sum(xs)+min(xs)>gamma)
                coeff = sum((-1)**size for size in range(len(support)+1)
                            for xs in combinations(support,size) if not any(g.issubset(xs) for g in banned))
                proper = any(g != support for g in banned)
                expected = (-1)**(k-1) if len(support)==k and support in banned and not proper else 0
                assert coeff == expected
                if b <= 4540 and min(multiset)>gamma-t:
                    assert not proper
                negative_four += k==4 and coeff==-1
                nested_three += k==3 and support in banned and proper
                checked += 1
    assert negative_four and nested_three and log_enclosure(F(49,40))[0] > F(1,5)
    return checked, negative_four, nested_three


if __name__ == "__main__":
    print(f"{graph_bounds()} labeled graphs on at most six vertices")
    print("physical prime rows, meetings of an edge, nonzero corrections:", *genuine_graph_rows())
    print("certified physical prime and signed graph correction:", *negative_physical_correction())
    print("suffix splitting windows, Euler coefficients, positive triple coefficients:", *suffix_checks())
    print("near-boundary coefficients, negative quartics, nested triples:", *fourth_order_checks())
    for b in (F(21,50), F(17,40)):
        for forced in (False, True):
            lo, hi = reciprocal_integral(b, forced)
            print(f"b={b}, forced={forced}: {lo} <= mass <= {hi}")
