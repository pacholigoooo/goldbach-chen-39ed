"""Check five representations with one companion and the finite CRT in the fiber estimate."""

from fractions import Fraction
from functools import cache
from itertools import combinations
from math import gcd, isqrt, prod

from CheckChen39LeastComposite import POS_PRIME, R2, R3, RHO, TARGET, X, certified_arithmetic


TAG = 661
COLLISION_TARGET = 15300000000026460082320397083333339176604962416609313340760563843961006
ROWS = (
    ("original", 8380000000000000000000000100680484752665224756498747363013530379555503,
     (), ()),
    ("positive, prime left", POS_PRIME, (70833333333553834019321, R2, R3), ()),
    ("positive, semiprime left", 8349783155304213948838309045324381293685187820139444011343233440295203,
     (70833333333333464501771, R2, 392930972014315222907989), (10000019,)),
    ("negative, prime left", 8380000000000000000000000056924984627720305646373573248518147943673253,
     (13,), ()),
    ("negative, semiprime left", 8380000050469748978764614600025551115728350993269003147879490695774253,
     (13,), (RHO,)),
)


def check_rows():
    arb, fmpz = certified_arithmetic()

    @cache
    def prime(value):
        assert fmpz(value).is_prime() == 1, f"Unproved primality: {value}"
        return value

    def factorisation(value, factors):
        assert tuple(sorted(factors)) == factors
        assert prod(prime(factor) for factor in factors) == value

    log_x = arb(X).log()
    assert 160 < log_x < 170 and (log_x / (1 + log_x.log())**4).exp() < 2
    d_lower = isqrt(X) // 170**5
    d_upper = isqrt(X) // 160**5
    assert X + X // 2 < TARGET <= 2 * X and TARGET % 30 == 16
    assert len({row[1] for row in ROWS}) == len(ROWS) == 5
    counts = {}
    for name, v, center, left in ROWS:
        p = prime(TARGET - v)
        assert 5 * X < 6 * v and 8 * v <= 7 * X and X < 2 * p <= 2 * X
        w, a = divmod(p + 2, 5)
        u, b = divmod(v + 2, 5)
        assert a == b == 0 and u % 210 == w % 210 == 11
        prime(v + 6)
        factorisation(v + 2, (5, u))
        factorisation(v + 8, (TAG, (v + 8) // TAG))
        if left:
            factorisation(w, (left[0], w // left[0]))
            assert left[0]**10 >= X
        else:
            factorisation(p + 2, (5, w))
        if len(center) == 3:
            factorisation(v, center)
            assert 2 < center[0] < center[1] < center[2] <= d_lower
            if left:
                assert left[0]**500 < X**151
        elif center:
            q = center[0]
            factorisation(v, (q, v // q))
            assert 2 < q and 2*q <= d_lower and v // q > d_upper
            if left:
                assert left[0]**500 >= X**239
        else:
            prime(v)
            assert not left
        counts[name] = 1 + bool(left)
    return counts, prime.cache_info().currsize


def prime_sum(p, value):
    return p - 1 if value % p == 0 else -1


def check_crt():
    # For r=t*l squarefree, inclusion-exclusion over primitive residues.
    def ramanujan_r(t, other, x):
        r = t*other
        return 1 - t*(x % t == 0) - other*(x % other == 0) + r*(x % r == 0)

    crt_cases = 0
    for t, other in ((11, 13), (13, 17), (17, 19)):
        r = t * other
        companion = -61 * pow(1050, -1, t) % t
        roots_w = {p: -11 * pow(210, -1, p) % p for p in (t, other)}
        roots_p = {p: -53 * pow(1050, -1, p) % p for p in (t, other)}
        for natural, screened in ((roots_p, roots_w), (roots_w, roots_p)):
            for divisor in (1, t, other, r):
                classes = [c for c in range(r) if all(
                    (c % p == screened[p]) if divisor % p == 0 else (c % p != natural[p])
                    for p in (t, other))]
                for i in range(r):
                    direct = sum(ramanujan_r(t, other, i-c) for c in classes)
                    collapsed = prod(prime_sum(p, i-screened[p]) if divisor % p == 0
                                     else -prime_sum(p, i-natural[p]) for p in (t, other))
                    assert direct == collapsed
                    crt_cases += 1
        for k in range(r):
            n = 106 + 1050*k
            for h in range(3):
                i = k - (companion + t*h)
                assert (53 + 1050*i) % t == (n + 8) % t
                assert 5*(11 + 210*i) % t == (n + 10) % t
                for root in (roots_w[t], roots_p[t]):
                    amount = abs(Fraction(prime_sum(t, i-root), t-1))
                    assert amount <= Fraction(2, t) + ((n+8)*(n+10) % t == 0)
        for q in range(2, 41):
            if q % t:
                units = {a for a in range(q) if gcd(a, q) == 1}
                assert {t*a % q for a in units} == units
        for a in range(1, other):
            frequencies = [Fraction(t*b, r) % 1 for b in range(r)
                           if gcd(b, r) == 1 and b % other == a]
            assert len(frequencies) == t-1 and set(frequencies) == {Fraction(a, other)}
    return crt_cases


def check_shared_left_factor():
    _, fmpz = certified_arithmetic()
    assert X + X//2 < COLLISION_TARGET <= 2*X and COLLISION_TARGET % 30 == 16
    assert (COLLISION_TARGET+10) % TAG == 0 and TAG**20 < X
    # Reuse the positive and negative centers certified in check_rows().
    for _, v, center, _ in (ROWS[1], ROWS[3]):
        p = COLLISION_TARGET - v
        w, rem = divmod(p+2, 5)
        s, rem_tag = divmod(w, TAG)
        assert rem == rem_tag == 0 and (v+8) % TAG == 0
        assert TAG < s and w % 210 == 11 and X < 2*p <= 2*X
        assert len(center) in (1,3) and gcd(w,v) == 1
        assert fmpz(s).is_prime() == 1 and fmpz(p).is_prime() == 1
    return 2


def check_quadratic_mobius():
    # Replace each prime logarithm by a positive integer, extended additively.
    # The divisor identity is a polynomial identity in those logarithms.
    @cache
    def factors(n):
        result = []
        d = 2
        while d*d <= n:
            while n % d == 0:
                result.append(d)
                n //= d
            d += 1
        if n > 1:
            result.append(n)
        return tuple(result)

    def mu(ff):
        return (-1)**len(ff) if len(set(ff)) == len(ff) else 0

    def raw(ff):
        total = sum(p.bit_length() for p in ff)
        distinct = tuple(sorted(set(ff)))
        value = sum((-1)**k * (total-sum(p.bit_length() for p in subset))**2
                    for k in range(len(distinct)+1) for subset in combinations(distinct, k))
        return Fraction(value, total*total)

    cases = overlaps = excluded = 0
    for w in range(2, 2049):
        fw = factors(w)
        g = raw(fw)
        assert 0 <= g <= 1
        assert g * (mu(fw)**2 - mu(fw)) == 2*(len(fw) == 1)
        total = sum(p.bit_length() for p in fw)
        prime_derivative = -total**2 if len(fw) == 1 else 0
        convolution = sum(p.bit_length() * (w//p).bit_length() for p in set(fw)
                          if len(factors(w//p)) == 1)
        diagonal = fw[0].bit_length()**2 if len(fw) == 2 and fw[0] == fw[1] else 0
        assert mu(fw)*g*total**2 == prime_derivative + convolution - diagonal
        for v in (30, 77, 105, 143):
            mv = mu(factors(v))
            mwv = mu(factors(w*v))
            moment = g * (mwv - mv*mwv**2)
            actual = -2*mv*(len(fw) == 1)
            if len(fw) == 1 and v % w == 0:
                assert moment == 0 and moment != actual
                excluded += 1
            else:
                assert moment == actual
                cases += 1
                overlaps += gcd(w, v) > 1

    arb, _ = certified_arithmetic()
    physical = 0
    for name, v, center, left in ROWS:
        if not center:
            continue
        w = (TARGET-v+2)//5
        fv = center if len(center) == 3 else (center[0], v//center[0])
        fw = (left[0], w//left[0]) if left else (w,)
        assert prod(fv) == v and prod(fw) == w and max(fv) < w
        assert set(fw).isdisjoint(fv)
        total = arb(w).log()
        # Direct logarithmic divisor sum from the certified left factorization.
        value = arb(0)
        for k in range(len(fw)+1):
            for subset in combinations(fw, k):
                value += (-1)**k * arb(w//prod(subset)).log()**2
        g = value / total**2
        mv, mwv = mu(fv), mu(fw+fv)
        expected = -2*mv if len(fw) == 1 else 0
        assert (g*(mwv-mv*mwv**2)).overlaps(arb(expected)), name
        if left:
            assert 50*g > 9
        physical += 1
    assert Fraction(18, 100)*Fraction(327, 1000) > Fraction(588, 10000)
    assert (Fraction(1, 21)-Fraction(1, 25))/2 == Fraction(2, 525)
    plus_ref, minus_ref = arb.pi()**2 / 12, arb(2).log()
    ratio = (plus_ref-minus_ref)/(plus_ref+minus_ref)
    assert 8532504 < 10**8*ratio < 8532505
    small = (11, 13, 17, 19, 23, 29)
    euler = prod(1-Fraction(1, p-1) for p in small)
    derivative = sum((-1)**k * prod(Fraction(1,p-1) for p in sub)
                     * sum(Fraction(p.bit_length(),p) for p in sub)
                     for k in range(len(small)+1) for sub in combinations(small,k))
    assert derivative == -euler * sum(Fraction(p.bit_length(),p*(p-2)) for p in small)
    return cases, overlaps, excluded, physical


def check_weighted_supply():
    f = Fraction
    rows = ((f(".096"), f(".302"), f(".36800415"), f(".328184")),
            (f(".100"), f(1,3)-f(".0001"), f(".327"), f(".031816")),
            (f(".125"), f(".292"), f(".19841882"), f(".077500")))
    cuts = sorted({x for a, d, _, _ in rows for x in (a, d, f(1,2))})
    for x in cuts:
        lower = sum(weight * (1 if x >= d else f(1,2) if x >= a else 0)
                    for a, d, _, weight in rows)
        assert lower <= 2*x*(1-x)
    assert sum(row[3] for row in rows) <= 1
    result = sum(c*weight for _, _, c, weight in rows)
    assert result == f(".1465543645136")
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the certificates execute")
    rows, count = check_rows()
    print(f"X=10^70, same target and tag {TAG}: {len(rows)} rows, {count} distinct certified primes")
    for name, factors in rows.items():
        print(f"  {name}, Omega(w)={factors}")
    print(f"CRT: {check_crt()} exact primitive-frequency sums in both root orders")
    print(f"Collision target: {check_shared_left_factor()} signed rows with the same left/right factor {TAG}")
    cases, overlaps, excluded, physical = check_quadratic_mobius()
    print(f"Quadratic Mobius: {cases} exact rows with {overlaps} common-factor rows; "
          f"{excluded} excluded prime-left collisions; {physical} certified physical rows")
    print(f"Three Chen weights: exact lower coefficient {check_weighted_supply()} > .14655")

