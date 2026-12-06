"""Certify the five rows at X=10^70 and the finite bounds used for 39ed."""

from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, factorial, isqrt, prod
from pathlib import Path
import sys


def certified_arithmetic():
    local = Path(__file__).resolve().parent / "audit39public" / "certified-primes-lib"
    if local.is_dir():
        sys.path.insert(0, str(local))
    from flint import arb, ctx, fmpz
    ctx.threads = 1
    ctx.prec = 128
    return arb, fmpz


X = 10**70
TARGET = 15345000000000015740214397146624706016809297033712500000000358623192906
ORIGINAL = 8500000000000015740214397083333333336809297033712500000000189947128403
POS_CENTRAL = 8500000000000015740214397083333333336809297033712500000000189276055553
POS_PRIME = 8500000000026460082320397083333339176601512108712500000318182489880203
NEG_COARSE = 8500000000000015740214397083333333336809297033712500000002328402081653
NEG_PRIME = 8500000000000015740214397083333333336809297033712500000013000798056803
R2 = 300000000000000000000037
R3 = 400000000000000000000039
RHO = 37000000000000000000000000000000099
SIGMA = 37000000000000000000000000342115429


def check_five_rows():
    arb, fmpz = certified_arithmetic()

    @cache
    def prime(n):
        assert fmpz(n).is_prime() == 1, f"composite or unproved: {n}"
        return n

    def factorisation(n, factors):
        assert prod(prime(factor) for factor in factors) == n
        assert tuple(factors) == tuple(sorted(factors))

    log_x = arb(X).log()
    loglog = 1 + log_x.log()
    assert 160 < log_x < 170 and loglog > 6 and (log_x / loglog**4).exp() < 2
    d_lower = isqrt(X) // 170**5
    d_upper = isqrt(X) // 160**5
    assert X + X // 2 < TARGET <= 2 * X and TARGET % 6 == 4
    assert len({ORIGINAL, POS_CENTRAL, POS_PRIME, NEG_COARSE, NEG_PRIME}) == 5

    def row(v, companion):
        p = TARGET - v
        assert 5 * X < 6 * v and 8 * v <= 7 * X and X < 2 * p <= 2 * X
        w, wp = divmod(p + 2, 5)
        u, up = divmod(v + 2, 5)
        assert wp == up == 0 and w % 210 == u % 210 == 11
        prime(p)
        prime(u)
        prime(v + 6)
        if companion == 1:
            prime(v + 8)
        else:
            factorisation(v + 8, (companion, (v + 8) // companion))
        return w, u

    w, u = row(ORIGINAL, 1439)
    prime(ORIGINAL)
    factorisation(TARGET - ORIGINAL + 2, (5, w))
    factorisation(ORIGINAL + 2, (5, u))
    # The decomposition of ORIGINAL + 6 + 2 is checked by row().

    for v, r1, companion in ((POS_CENTRAL, 70833333333333464501771, 1),
                              (POS_PRIME, 70833333333553834019321, 661)):
        w, _ = row(v, companion)
        factorisation(v, (r1, R2, R3))
        assert 2 < r1 < R2 < R3 <= d_lower
        if v == POS_CENTRAL:
            factorisation(w, (RHO, SIGMA))
            assert RHO**3 >= X and SIGMA - RHO == 342115330
        else:
            prime(w)

    for v in (NEG_COARSE, NEG_PRIME):
        w, _ = row(v, 1)
        q = 13
        factorisation(v, (q, v // q))
        assert 2 < q and 2 * q <= d_lower and v // q > d_upper
        if v == NEG_COARSE:
            assert w % prime(409) == 0 and w > 409**2
            assert all(w % k for k in range(2, 409))
            assert 409**30 > X and 409**3 < X
        else:
            prime(w)
    return prime.cache_info().currsize


def check_brun_blocks():
    ranks = (2, 4, 2)
    cases = 0
    for counts in product(range(11), repeat=3):
        upper = [sum((-1)**i * comb(n, i) for i in range(k + 1))
                 for n, k in zip(counts, ranks)]
        gaps = [comb(n, k + 1) for n, k in zip(counts, ranks)]
        total = prod(upper)
        lower = total - sum(gap * prod(upper[:i] + upper[i + 1:])
                            for i, gap in enumerate(gaps))
        assert lower <= int(not any(counts)) <= total
        cases += 1
    m = Fraction(347, 500)
    d = 3 * m**7 / (Fraction(499, 1000) * factorial(7) * (1 - m**2 / 72))
    assert d == Fraction(1817303982250624089, 19516691050937500000000)
    assert d / (1 - d) < Fraction(1, 10500)
    assert 30 * Fraction(607, 1000) / 10500 < Fraction(1, 550)
    assert 66 * Fraction(607, 1000) / 10500 < Fraction(1, 260)
    return cases


def check_rosser_support():
    unit, theta, margin = 600, 294, 1
    exponents = (163, 141, 129, 111, 97, 78, 64, 47, 32, 18, 10)
    support = {0: {}, 1: {}}
    for length in range(len(exponents) + 1):
        for factors in combinations(exponents, length):
            total = sum(factors)
            for parity in (0, 1):
                prefix = 0
                for i, a in enumerate(factors, 1):
                    if i % 2 == parity and prefix + 3 * a >= theta:
                        break
                    prefix += a
                else:
                    assert total <= theta
                    assert all(sum(factors[:i]) + factors[i-1] <= theta
                               for i in range(2, length + 1))
                    for m in range(300, 401):
                        upper = unit - m - margin
                        selected = 0
                        for a in factors:
                            if selected + a <= upper:
                                selected += a
                        assert 2 * total - m + margin <= selected <= upper
                    support[parity][factors] = (-1)**length
    # On each possible set of small prime divisors, recompute both sieve weights.
    for length in range(len(exponents) + 1):
        for factors in combinations(exponents, length):
            values = [sum(weights.get(subset, 0) for k in range(length + 1)
                          for subset in combinations(factors, k))
                      for weights in support.values()]
            assert values[0] <= int(not factors) <= values[1]
    return sum(map(len, support.values())) * 101


def check_marked_upper():
    level, start, end = 294, 90, 165
    primes = (163, 141, 129, 111, 97, 78, 64, 47, 32, 18, 10)
    weights = {}
    for tag in (p for p in primes if start <= p < end):
        small = [p for p in primes if p < min(start, level-tag)]
        for n in range(len(small) + 1):
            for sub in combinations(small, n):
                if any(sum(sub[:i])+3*p >= level-tag
                       for i, p in enumerate(sub) if i % 2 == 0):
                    continue
                factors = (tag, *sub)
                assert all(sum(factors[:i])+factors[i-1] <= level
                           for i in range(2, len(factors) + 1))
                assert factors not in weights
                weights[factors] = (-1)**n
    checked = 0
    for n in range(len(primes) + 1):
        for divisors in combinations(primes, n):
            real = sum(start <= p < end for p in divisors) if all(p >= start for p in divisors) else 0
            upper = sum(weights.get(s, 0) for i in range(n + 1) for s in combinations(divisors, i))
            assert real <= upper
            checked += 1
    ratio = Fraction(level-start, start) / Fraction(end*(level-start), start*(level-end))
    assert ratio == Fraction(level-end, end) < 1
    return checked


def dickman_upper(num, den, mesh=100000):
    """Enclose rho on a uniform grid via monotone rectangle sums; integer arithmetic."""
    assert mesh % den == 0
    scale = 10**18
    lo = [scale] * (mesh + 1)
    hi = list(lo)
    for i in range(mesh, mesh * num // den):
        lo.append(lo[-1] - (hi[i-mesh] + i-1) // i)
        hi.append(hi[-1] - lo[i+1-mesh] // (i+1))
    return Fraction(hi[-1], scale)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so all certificate checks execute")
    count = check_five_rows()
    print(f"X=10^70: five distinct rows at one target; {count} certified primes")
    print(f"Brun brackets: {check_brun_blocks()} configurations; constants certified")
    print(f"Rosser support: {check_rosser_support()} divisor/long-variable checks")
    print(f"Marked Rosser upper: {check_marked_upper()} physical divisor sets")
    for num, den, theta, limit in ((249, 50, Fraction(23, 50), Fraction(1, 1000)),
                                  (79, 20, Fraction(9, 20), Fraction(13, 1000))):
        error = dickman_upper(num, den) / theta
        assert error < limit
        print(f"rho({num}/{den}) / ({theta}) <= {error} < {limit}")
