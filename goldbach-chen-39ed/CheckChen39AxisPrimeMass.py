"""Certify short signed sums on the original Chen rows by integer log enclosures."""

from collections import Counter, defaultdict
from dataclasses import dataclass, field
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import isqrt, log, prod

from CheckChen39HalfDivisorKernel import (
    factors, literal_witnesses, marked_rights, primes_to, subset_terms, wheel,
)


X = 10**8
MAX_W = 7*X//8
SCALE = 4096
DEN = SCALE**2


@cache
def log_interval(m, d):
    """Return integer endpoints for SCALE times log(d)/log(m)."""
    if d == 1 or d == m:
        value = SCALE if d == m else 0
        return value, value
    j = int(SCALE*log(d)/log(m))
    power, low = d**SCALE, m**j
    while low > power:
        low //= m
        j -= 1
    while low*m <= power:
        low *= m
        j += 1
    assert low <= power < low*m
    return j, j if low == power else j+1


def check_tail_geometry(D):
    assert D >= 8317
    assert (MAX_W+2)//5 < D**2
    assert prod((11,13,17,19,23,29,31)) > MAX_W
    assert 11*D**2 > MAX_W and 11*13*17*19*D > MAX_W
    assert (11*13)**4 > MAX_W
    assert MAX_W**3 < (34*D)**4 * 11**2
    assert 64*MAX_W < 81*D**2
    small = [p for p in range(11,34) if factors(p) == (p,)]
    assert all(8*c >= 9*a for a, _, c in combinations(small,3))
    if D >= 9120:
        assert MAX_W < D*143*68
        assert MAX_W*67**2 < D**2*69**2
        return 1
    return 2


@cache
def short_axis(m, D, cap, gated):
    fm = factors(m)
    assert m > D and len(set(fm)) == len(fm) and min(fm) >= 11
    if gated and len(fm)%2 == 0:
        return 0, 0
    assert len(fm)%2 == 1 and len(fm) <= 5
    lower = fee = neg_count = 0
    for d, sign in subset_terms(fm, True):
        if d*d >= m:
            continue
        if d > D:
            neg_count += sign < 0
            continue
        a, b = log_interval(m,d)
        lower += SCALE-2*b if sign > 0 else -(SCALE-2*a)
    if (D+1)**2 < m:
        lower_log, _ = log_interval(m,D+1)
        fee = cap*max(0, SCALE-2*lower_log)
    assert neg_count <= cap
    assert lower-fee <= SCALE*(len(fm) == 1)
    return lower, fee


@cache
def short_cross(u, w, D):
    num = 0
    for r in factors(u):
        for s in factors(w):
            if r < u and s < w and r*s <= D:
                # Both endpoints are lower endpoints of nonnegative intervals.
                num += log_interval(u,r)[0]*log_interval(w,s)[0]
    return num


@cache
def parity_returns(u, w, D):
    """Lower rational endpoints for fixed rectangular splits of the long draws."""
    uf, wf = factors(u), factors(w)
    e_u, e_w = int(len(uf)%2 == 0), int(len(wf)%2 == 0)
    cu = [(r, *log_interval(u,r)) for r in uf if r <= D]
    cw = [(s, *log_interval(w,s)) for s in wf if s <= D]
    small = [(r,s,a*c,b*d) for r,a,b in cu for s,c,d in cw if r*s <= D]
    cross = sum(v for _,_,v,_ in small)
    assert cross == short_cross(u,w,D)
    out = []
    # The same grid is used for all n. Every rectangle edge lies inside rs <= D.
    for R in (1, 11, 31, isqrt(D), D//31, D//11, D):
        S = D//R
        a = max(0, SCALE*sum(lo for r,lo,_ in cu if r <= R) -
                sum(hi for r,_,_,hi in small if r <= R))
        b = max(0, SCALE*sum(lo for s,lo,_ in cw if s <= S) -
                sum(hi for _,s,_,hi in small if s <= S))
        assert cross+a+b <= DEN
        for l in (0, e_u+e_w-1):
            value = l*DEN+(1-l)*cross+(e_w-l)*a+(e_u-l)*b
            assert value <= DEN*int(len(uf)>1 and len(wf)>1)
            out.append(value)
    return tuple(out)


def all_rights(kind, residue):
    lo, hi = 5*X//6, 7*X//8
    right = []
    for q in range(lo+1+(residue-lo-1)%1050, hi+1, 1050):
        w = q+6 if kind == "A" else q
        u = (w+2)//5
        b = q if kind == "A" else q+6
        if not (lo < w-6 and w <= hi):
            continue
        if len(factors(b)) != 1 or len(factors(b+2)) > 2:
            continue
        raw = tuple(p for v in (q,q+2,q+6,q+8) for p in factors(v))
        if len(set(raw)) == len(raw):
            right.append((q,u,w,set(raw)))
    return right


def candidate_rows(full, targets):
    generator = all_rights if full else lambda k,r: marked_rights(X,k,r)
    rows = {(k,r):generator(k,r) for k,r in (("A",347),("A",647),("B",353),("B",653))}
    for n in targets:
        found = []
        for q,u,w,labels in rows[wheel(n)]:
            p = n-q
            fp, fy = factors(p), factors(p+2)
            if len(fp) == 1 and len(fy) <= 2 and len(set(fp+fy)) == len(fp)+len(fy):
                if labels.isdisjoint(fp+fy):
                    found.append((q,u,w))
        yield n,found


@cache
def check_character(labels):
    """Verify (4) separately at the integer coefficient of each log(p)."""
    m = prod(labels)
    assert len(set(labels)) == len(labels) and m%3 == 2
    divisors = [d for d,_ in subset_terms(labels,True)]
    inert = [p for p in labels if p%3 == 2]
    split = [p for p in labels if p%3 == 1]
    for p in labels:
        half = sum((1 if d%3 == 1 else -1) * (1-2*int(d%p == 0))
                   for d in divisors if d*d < m)
        full = sum(1 if d%3 == 1 else -1 for d in divisors if d%p)
        expected = 2**len(split) if inert == [p] else 0
        assert half == full == expected
        inverse = 0
        for k in range(len(split)+1):
            for removed in combinations(split,k):
                if p in removed:
                    continue
                cofactor = m//prod(removed)
                contribution = sum((1 if d%3 == 1 else -1)*(1-2*int(d%p == 0))
                                   for d in divisors if d*d<cofactor and cofactor%d==0)
                inverse += (-2)**k * contribution
        assert inverse == int(len(labels) == 1)


@cache
def short_pair_return(m,D):
    """A lower numerator on the SCALE^2 grid for returned prime debits in J."""
    fm = factors(m)
    short = [p for p in fm if p*p < m and p<=D]
    log_terms = {p:log_interval(m,p) for p in short}
    debit = {p:log_terms[p][0] if p%3==2 else SCALE-log_terms[p][1] for p in short}
    return sum(debit[p]*log_terms[s][0]+debit[s]*log_terms[p][0]
               for p,s in combinations(short,2) if p*s<=D)


@cache
def ordinary_axes(m,D):
    """Parity-free lower bounds and the two independently charged boundary losses."""
    fm = factors(m)
    assert m%3 == 2 and m>D and len(fm)==len(set(fm))
    check_character(fm)
    small = [p for p in fm if p<=D]
    forest = SCALE*(1-len(small))
    for r,s in combinations(small,2):
        if r*s<=D:
            forest += log_interval(m,r*s)[0]
    balanced = not small and len(fm)>1
    assert not balanced or len(fm)==2 and fm[0]**2<m

    chi_score = 0
    long_count = 0
    for d,_ in subset_terms(fm,True):
        if d*d>=m:
            continue
        if d>D:
            long_count += 1
            continue
        if d == 1:
            chi_score += SCALE
            continue
        fd = factors(d)
        inert = [p for p in fd if p%3==2]
        lo,hi = log_interval(m,d)
        if len(fd)==1:
            chi_score -= SCALE
        elif len(inert)==0:
            chi_score -= hi
        elif len(inert)==1:
            chi_score += -SCALE+2*lo-log_interval(m,inert[0])[1]
        elif len(inert)%2:
            chi_score += -(SCALE-2*lo)
        else:
            chi_score += SCALE-2*hi
    assert forest-SCALE*balanced <= SCALE*(len(fm)==1)
    assert chi_score-SCALE*long_count <= SCALE*(len(fm)==1)
    return forest, int(balanced), chi_score, long_count


@cache
def colored_marks(u,w,D):
    """Positive labels for u and negative labels for w keep the two axes distinct."""
    assert min(u,w)>D
    uf,wf=factors(u),factors(w)
    left=[p for p in uf if p<=D]
    right=[-p for p in wf if p<=D]
    vertices=tuple(left+right)
    edges=tuple((a,b) for a,b in combinations(sorted(vertices),2) if abs(a*b)<=D)
    fee=int(len(uf)>1 and not left)+int(len(wf)>1 and not right)
    return 1-len(vertices)-fee,edges


def maximum_forest(edges):
    """Kruskal's algorithm for nonnegative edge counts."""
    parent={}
    def root(v):
        while v!=parent.setdefault(v,v):
            parent[v]=parent[parent[v]]
            v=parent[v]
        return v
    total=0
    for (a,b),weight in sorted(edges.items(),key=lambda it:(-it[1],it[0])):
        u,v=root(a),root(b)
        if u!=v:
            parent[u]=v
            total+=weight
    return total


@cache
def dense_endpoints(u,w,D):
    """Two dense pair scores, concentrating the logarithmic budget on either axis."""
    uf,wf=factors(u),factors(w)
    vertices=[(p,log_interval(u,p)[0],0) for p in uf if p<=D]
    vertices += [(p,0,log_interval(w,p)[0]) for p in wf if p<=D]
    base,_=colored_marks(u,w,D)
    first=second=base*SCALE
    for (p,a,b),(s,x,y) in combinations(vertices,2):
        if p*s<=D:
            first+=a+x
            second+=b+y
    return first*SCALE,second*SCALE


@cache
def first_hit_probability(m, d, needed, D):
    """Draw new prime factors without replacement until the second inert label appears."""
    if needed == 0:
        return Fraction(1)
    rest = m//d
    probability = Fraction(0)
    for p in factors(rest):
        if d*p <= D:
            chance = Fraction(log_interval(rest, p)[0], SCALE)
            probability += chance*first_hit_probability(m, d*p, needed-int(p % 3 == 2), D)
    assert 0 <= probability <= 1
    return probability


@cache
def split_selector_return(m, D):
    """Return lower numerators for the remaining extra prime debits with split donors."""
    labels = factors(m)
    total = 0
    for p in labels:
        if p*p >= m or p > D:
            continue
        small = min(p, isqrt(D//p))
        large = D//(p*small)
        earlier = sum(s < p and s <= small for s in labels)
        pairs = earlier*(earlier-1)//2
        lo, hi = log_interval(m,p)
        if p % 3 == 1:
            debit = (SCALE-hi, SCALE-lo)
            donors = [log_interval(m,t) for t in labels if t%3==1 and p<t<=large]
        else:
            debit = (lo,hi)
            donors = []
        mass = (sum(v[0] for v in donors), sum(v[1] for v in donors))
        for weight, interval in ((earlier-pairs,debit),(1-earlier,mass)):
            total += weight*interval[int(weight<0)]
    return total*SCALE


def first_split_success(m, d, D):
    rest = m//d
    probability = Fraction(0)
    for s in factors(rest):
        if d*s <= D:
            continuation = 1 if s%3==1 else first_hit_probability(m,d*s,1,D)
            probability += Fraction(log_interval(rest,s)[0],SCALE)*continuation
    assert 0 <= probability <= 1
    return probability


@cache
def inert_returns(m, D):
    """Lower numerators for two ways to recover debits after detecting two inert primes."""
    labels = factors(m)
    inert = [p for p in labels if p % 3 == 2]
    alpha = {p: log_interval(m, p)[0] for p in inert}
    prime_return = 2*sum(alpha[r]*alpha[s] for r in inert if r*r < m for s in inert
                         if r != s and r*s <= D)
    debit_return = 0
    self_return = 0
    split_return = 0
    split_self = 0
    for d, _ in subset_terms(labels, True):
        if d == 1 or d*d >= m or d > D:
            continue
        divisors = [p for p in inert if d % p == 0]
        if len(divisors) == 1:
            debit = alpha[divisors[0]]
        elif not divisors:
            debit = SCALE - log_interval(m, d)[1]
        else:
            continue
        probability = first_hit_probability(m, d, 2-len(divisors), D)
        extended = probability if divisors else first_split_success(m,d,D)
        assert extended >= probability
        debit_return += int(debit*SCALE*probability)
        split_return += int(debit*SCALE*extended)
        if d in labels:
            self_return += int(debit*log_interval(m,d)[0]*probability)
            split_self += int(debit*log_interval(m,d)[0]*extended)
    return prime_return, debit_return, self_return, split_return, split_self


def direct_debit_upper(m, D):
    """Upper bound for the immediate one- or two-draw formula used by the reviewer."""
    fm = factors(m)
    total = Fraction(0)
    for d, _ in subset_terms(fm, True):
        if d == 1 or d*d >= m or d > D:
            continue
        marked = [p for p in fm if p % 3 == 2 and d % p == 0]
        rest = m//d
        inert = [p for p in factors(rest) if p % 3 == 2]
        if len(marked) == 1:
            debit = log_interval(m, marked[0])[1]
            chance = sum(Fraction(log_interval(rest, p)[1], SCALE) for p in inert if d*p <= D)
        elif not marked:
            debit = SCALE - log_interval(m, d)[0]
            chance = sum(Fraction(2*log_interval(rest, r)[1]*log_interval(rest, s)[1], DEN)
                         for r,s in combinations(inert,2) if d*r*s <= D)
        else:
            continue
        total += Fraction(debit, SCALE)*chance
    return total


def check_first_hit_example(n, row, literals):
    D = 8317
    assert n == 150_000_004 and len(row) == 129 and sum((n,q) in literals for q,_,_ in row) == 12
    assert any(q == 84_594_647 and w == 84_594_653 and w % (11*13*29) == 0 for q,_,w in row)
    centers = [m for _,u,w in row for m in (u,w)]
    upper = sum(direct_debit_upper(m, D) for m in centers)
    lower = Fraction(sum(inert_returns(m, D)[1] for m in centers), DEN)
    assert upper == Fraction(5_403_552_501, 2_147_483_648)
    assert lower == Fraction(42_530_929, DEN) and lower > upper
    print("first-hit example", n, "immediate upper", upper, "continued lower", lower, flush=True)


def check_colored_short_support(labels, D):
    inert = tuple(p for p in labels if p % 3 == 2)
    split = tuple(p for p in labels if p % 3 == 1)
    m = prod(labels)
    half = len(inert)//2
    cutoff = prod(split)*prod(sorted(inert)[-half:])
    assert len(inert) == 2*half+1 and half >= 2
    assert cutoff <= D and cutoff**2 < m
    for d, _ in subset_terms(labels, True):
        marked = sum(d%p==0 for p in inert)
        assert (d*d < m) == (marked <= half)
        if marked <= half:
            assert d <= D
        if marked <= 1:
            assert all(d*p <= D for p in labels if d%p)
    check_character(labels)


def check_mixed_inert_row():
    scale, D = 10_295_388_404, 80_574
    n, p, q = 15_443_082_982, 6_434_618_129, 9_008_464_853
    b, u = q+6, (q+2)//5
    labels = (13,23,41,47,53,59)
    pf = (p,15803,407177,q,5,*labels,b,11,818951351)
    trial = primes_to(isqrt(max(pf)))
    assert len(set(pf)) == len(pf)
    assert all(v>1 and all(v%r for r in trial if r*r<=v) for v in pf)
    assert p+2 == 15803*407177 and b+2 == 11*818951351
    assert prod(labels) == u and q+2 == 5*u
    assert p+q == n and n%6 == 4 and scale+scale//2 < n <= 2*scale
    assert wheel(n) == ("B",q%1050) and 5*scale//6 < q-6 < q <= 7*scale//8
    assert D**100 <= scale**49 < (D+1)**100
    check_colored_short_support(labels, D)
    print("five inert, one split", scale, n, "u",u,"w",q,"cut",D,flush=True)


def check_unique_inert_row():
    n, q, D = 150_000_496, 84_781_847, 8317
    p, w, b = n-q, q+6, q
    u = (w+2)//5
    a, s, inert = (13,43,151667)
    assert factors(w) == (a,s,inert) and (a%3,s%3,inert%3) == (1,1,2)
    assert a*a*s <= D and a*s < inert and s**3 > D
    assert wheel(n) == ("A",q%1050) and X + X//2 < n <= 2*X and n%6 == 4
    assert 5*X//6 < w-6 < w <= 7*X//8 and len(factors(u)) == 1
    assert len(factors(b)) == len(factors(p)) == 1 and max(len(factors(p+2)),len(factors(b+2))) <= 2
    original = tuple(r for m in (p,p+2,q,q+2,q+6,q+8) for r in factors(m))
    assert len(set(original)) == len(original)
    short = {d for d,_ in subset_terms(factors(w),True) if d*d<w}
    assert short == {1,a,s,a*s} and max(short) <= D
    limits = {t:min(t,isqrt(D//t)) for t in (a,s)}
    assert s <= D//(a*limits[a]) and a <= limits[s]
    print("single inert and two split", n,q,u,w, (a,s,inert), "cut", D, flush=True)


def check_five_inert_rows():
    examples = (
        (126_756_747,190_135_138,79_222_991,110_912_147,"A",(11,29,59,71,83),9342),
        (142_673_204,214_009_900,89_170_847,124_839_053,"B",(11,23,29,41,83),9899),
    )
    for scale,n,p,q,branch,labels,D in examples:
        w,b = (q+6,q) if branch=="A" else (q,q+6)
        u = (w+2)//5
        m,other = (w,u) if branch=="A" else (u,w)
        assert p+q == n and n%6 == 4 and scale+scale//2 < n <= 2*scale
        assert wheel(n) == (branch,q%1050) and 5*scale//6 < w-6 < w <= 7*scale//8
        assert D**100 <= scale**49 < (D+1)**100 and len(factors(other)) == 1
        assert factors(m) == labels and all(r%3==2 for r in labels)
        check_colored_short_support(labels,D)
        assert len(factors(p))==len(factors(b))==1 and max(len(factors(p+2)),len(factors(b+2)))<=2
        all_factors = tuple(r for v in (p,p+2,q,q+2,q+6,q+8) for r in factors(v))
        assert len(all_factors)==len(set(all_factors))
        largest_pair = labels[-1]*labels[-2]
        assert largest_pair<=D and largest_pair**2<m
        short = {d for d,_ in subset_terms(labels,True) if d*d<m}
        expected = {1,*labels,*(a*b for a,b in combinations(labels,2))}
        assert short == expected and max(short)<=D
        # Every possible first draw from m/r discovers a second inert prime.
        assert all(s%3==2 and r*s<=D for r in labels for s in factors(m//r))
        print("five inert", branch, scale, n, m, labels, "other prime",other,"cut",D,flush=True)


@dataclass
class ShortGroup:
    factor_score: int = 0
    character_score: int = 0
    returned_score: int = 0
    inert_prime_score: int = 0
    stopped_score: int = 0
    inert_debit_score: int = 0
    split_selector_score: int = 0
    dense_u: int = 0
    dense_w: int = 0
    forest_base: int = 0
    edges: Counter = field(default_factory=Counter)
    true_scaled: int = 0

    def lower_numerators(self):
        original = max(0, self.factor_score, self.character_score)
        returned = max(original, self.returned_score)
        dense = max(returned, self.dense_u, self.dense_w)
        forest = max(0, self.forest_base + maximum_forest(self.edges)) * DEN
        stopped = max(returned, self.inert_prime_score, self.stopped_score)
        inert = max(stopped, self.inert_debit_score, self.split_selector_score)
        graph = max(dense, forest)
        combined = max(graph, inert)
        assert combined <= self.true_scaled
        return {"initial": original, "family": returned, "dense": dense,
                "tree": forest, "graph": graph, "stopped": stopped, "inert": inert, "combined": combined}


def ordinary_audit(D, rows, literals):
    stats = Counter()
    for n, row in rows:
        by_mod = {m: defaultdict(ShortGroup) for m in (1, 11, 143, 187, 221)}
        for q, u, w in row:
            ku, bu, ju, nu = ordinary_axes(u, D)
            kw, bw, jw, nw = ordinary_axes(w, D)
            cross = short_cross(u, w, D)
            factor = SCALE * (ku + kw - SCALE*(1 + bu + bw)) + cross
            character = SCALE * (ju + jw - SCALE*(1 + nu + nw)) + cross
            returned = character + short_pair_return(u, D) + short_pair_return(w, D)
            prime_u, debit_u, _, split_u, self_u = inert_returns(u, D)
            prime_w, debit_w, _, split_w, self_w = inert_returns(w, D)
            inert_prime = character + prime_u + prime_w
            stopped = returned + debit_u + debit_w
            inert_debit = returned + split_u + split_w + self_u + self_w
            split_selector = character + split_u + split_w + split_selector_return(u,D) + split_selector_return(w,D)
            dense_u, dense_w = dense_endpoints(u, w, D)
            base, edges = colored_marks(u, w, D)
            true_scaled = DEN * int((n,q) in literals)
            assert max(factor, inert_prime, inert_debit, split_selector, dense_u, dense_w) <= true_scaled
            stats["balanced_axes"] += bu + bw
            stats["near_divisors"] += nu + nw
            stats["inert_return_numerator"] += debit_u + debit_w
            stats["inert_return_rows"] += debit_u + debit_w > 0
            for mod, classes in by_mod.items():
                group = classes[q % mod]
                group.factor_score += factor
                group.character_score += character
                group.returned_score += returned
                group.inert_prime_score += inert_prime
                group.stopped_score += stopped
                group.inert_debit_score += inert_debit
                group.split_selector_score += split_selector
                group.dense_u += dense_u
                group.dense_w += dense_w
                group.forest_base += base
                group.edges.update(edges)
                group.true_scaled += true_scaled

        best = Counter()
        for mod, classes in by_mod.items():
            totals = Counter()
            for group in classes.values():
                for method, lower in group.lower_numerators().items():
                    totals[method] += (lower + DEN - 1)//DEN
            for method in totals:
                best[method] = max(best[method], totals[method])
            for method, prefix in (("family", ""), ("combined", "combined_")):
                stats[f"{prefix}target{mod}"] += totals[method] > 0
                stats[f"{prefix}witness{mod}"] += totals[method]

        assert best["combined"] <= sum((n,q) in literals for q,_,_ in row)
        for method, number in best.items():
            suffix = "targets" if method in ("family", "initial") else "target"
            stats[f"{method}_{suffix}"] += number > 0
            stats[f"{method}_witness"] += number

    print("unmasked", rows[0][0], D, dict(stats), flush=True)
    return stats


def audit(D, rows, literals, full=False):
    cap = check_tail_geometry(D)
    stats = Counter()
    recovered = set()
    sample = None
    for n,row in rows:
        moduli = (1,11,143,187,221) if full else (1,11,143)
        bins = {b:Counter() for b in moduli}
        enhanced = {b:{} for b in bins} if full else {}
        true_bins = {b:Counter() for b in bins}
        plain = 0
        for q,u,w in row:
            au, eu = short_axis(u,D,cap,full)
            aw, ew = short_axis(w,D,cap,full)
            cross = short_cross(u,w,D)
            base = SCALE*(au+aw-eu-ew-SCALE)
            score = base+cross
            plain += base
            real = (n,q) in literals
            assert real == (len(factors(u)) == len(factors(w)) == 1)
            assert score <= DEN*real
            if real:
                recovered.add((n,q))
            stats["points"] += 1
            stats["base"] += base
            stats["fee"] += SCALE*(eu+ew)
            stats["cross"] += cross
            for b, counts in bins.items():
                counts[q%b] += score
                true_bins[b][q%b] += real
            if full:
                returns = parity_returns(u,w,D)
                for b, classes in enhanced.items():
                    choices = classes.setdefault(q%b, [0]*len(returns))
                    for i,value in enumerate(returns):
                        choices[i] += base+value
        stats["targets"] += 1
        stats["plain_positive"] += plain > 0
        best = 0
        for b,counts in bins.items():
            assert all(v <= DEN*true_bins[b][a] for a,v in counts.items())
            certified = sum((max(0,v)+DEN-1)//DEN for v in counts.values())
            assert certified <= sum(true_bins[b].values())
            stats[f"witness{b}"] += certified
            stats[f"target{b}"] += certified > 0
            if full:
                selected = {a:max(scores) for a,scores in enhanced[b].items()}
                assert all(counts[a] <= v <= DEN*true_bins[b][a] for a,v in selected.items())
                count = sum((max(0,v)+DEN-1)//DEN for v in selected.values())
                stats[f"enhanced_witness{b}"] += count
                stats[f"enhanced_target{b}"] += count > 0
                if b in (143,187,221):
                    best = max(best,count)
        if full:
            stats["family_witness"] += best
            stats["family_targets"] += best > 0
        if sample is None and plain <= 0 < bins[1][0]:
            sample = n,plain,bins[1][0],true_bins[1][0]
    assert recovered == literals
    print("first n",rows[0][0],"actual",len(literals),len({n for n,q in literals}),
          "pool", "full" if full else "odd", "D", D, "denominator", DEN,
          dict(stats), "first cross rescue", sample, flush=True)
    return stats


if __name__ == "__main__":
    check_five_inert_rows()
    check_mixed_inert_row()
    check_unique_inert_row()
    for sample in ((11,), (11,13), (11,13,19,31,37,43,61), (11,17,23,13,19,31,37),
                   (11,17,23,29,41,13,19,31,37)):
        check_character(sample)
    targets = range(150_000_004, 150_006_004, 6)
    literals = literal_witnesses(X, targets)
    assert len(literals) == 5562 and len({n for n,q in literals}) == 995
    for full in (False,True):
        rows = list(candidate_rows(full,targets))
        if full:
            check_first_hit_example(*rows[0], literals)
        for exponent, D in ((490,8317), (495,9120), (499,9817)):
            assert D**1000 <= X**exponent < (D+1)**1000
            audit(D,rows,literals,full)
            if full and D in (8317,9817):
                ordinary_audit(D,rows,literals)
    second = range(160_000_000,160_006_000,6)
    assert second[0]%6 == 4 and not set(targets).intersection(second)
    other = literal_witnesses(X,second)
    holdout=list(candidate_rows(True,second))
    audit(8317,holdout,other,True)
    ordinary_audit(8317,holdout,other)
    ordinary_audit(9817,holdout,other)
