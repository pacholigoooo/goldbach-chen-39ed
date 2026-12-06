"""Check complementary divisors, both forced CRT roots, and four physical rows."""

from fractions import Fraction
from functools import cache
from itertools import product
from math import factorial, gcd, isqrt, lcm, prod

from CheckChen39SiftedParity import factors, mark


@cache
def divisors(n):
    small = [d for d in range(1, isqrt(n)+1) if n % d == 0]
    return sorted(set(small) | {n//d for d in small})


def mu(n):
    fs = factors(n)
    return 0 if any(exponent > 1 for _, exponent in fs) else (-1)**len(fs)


def log_mark(n):
    return sum(exponent*mark(p) for p, exponent in factors(n))


def check_identities():
    cases = 0
    for w in range(2, 901):
        left = sum(mu(d)*log_mark(w//d)**2 for d in divisors(w))*mu(w)
        terms_w = {d: mu(w)**2*mu(d)*log_mark(d)**2 for d in divisors(w)}
        assert left == sum(terms_w.values())
        for s in (w, 5*w+1, 5*w-2):
            terms_s = {e: -mu(e)*log_mark(e) for e in divisors(s)}
            fs = factors(s)
            right = mark(fs[0][0]) if len(fs) == 1 else 0
            assert sum(terms_s.values()) == right
            for d, e in product(terms_w, terms_s):
                assert (mu(w)**2*mu(s)**2*mu(d)*mu(e)
                        == mu(w)*mu(s)*mu(w//d)*mu(s//e))
            for cut_w, cut_s in ((1, 2), (7, 13), (43, 61)):
                head_w = sum(v for d, v in terms_w.items() if d <= cut_w)
                head_s = sum(v for e, v in terms_s.items() if e <= cut_s)
                joint = sum(v*u for d, v in terms_w.items() if d > cut_w
                            for e, u in terms_s.items() if e > cut_s)
                assert left*right-joint == head_w*right+left*head_s-head_w*head_s
                cases += 1
    return cases


def check_projection():
    wheel = 11*13
    cases = 0
    # Generate the density by counting the actual progression points first.
    for r, e, d in product((17, 19), (1, 11, 13, 23, 11*23), (1, 11, 13, 29, 13*29)):
        if gcd(r*e, d) != 1:
            continue
        modulus = r*e*d
        cut = lcm(wheel, modulus)
        classes = [0]*wheel
        residue_re = (-53*pow(1050, -1, r*e)) % (r*e)
        for i in range(residue_re, cut, r*e):
            if (11+210*i) % d == 0:
                classes[i % wheel] += 1
        h, ell = gcd(e, wheel), gcd(d, wheel)
        for i, count in enumerate(classes):
            p, w = 53+1050*i, 11+210*i
            predicted = Fraction(int(p % h == 0 and w % ell == 0), r*(e//h)*(d//ell))
            assert Fraction(count, cut//wheel) == predicted
            cases += 1
    return cases


def check_single_divisor():
    cases = 0
    for w in range(3, 702, 2):
        p = 5*w-2
        if mu(w*p) == 0:
            continue
        assert gcd(w, p) == 1
        markers = [r for r, _ in factors(p) if r < p]
        if not markers:
            continue
        direct = {}
        for r in markers:
            s = p//r
            for d, e in product(divisors(w), divisors(s)):
                if d <= 3 or e <= 2 or r*e*d <= p:
                    continue
                m = (w//d)*(s//e)
                direct[m] = direct.get(m, 0) - mu(d)*mu(e)*log_mark(d)**2*log_mark(e)
        reversal = {}
        for m in divisors(w*p):
            h, k = gcd(m, w), m//gcd(m, w)
            assert p % k == 0
            d = w//h
            for r in markers:
                if m % r == 0:
                    continue
                e = p//(r*k)
                if d > 3 and e > 2 and w*p > m*p:
                    weight = mu(w*p)*mu(m)*log_mark(d)**2*log_mark(e)
                    reversal[m] = reversal.get(m, 0) + weight
        assert direct == reversal
        cases += 1
    return cases


def check_exact_frontier():
    cases = equalities = multi_marker = 0
    for w in range(3, 1100, 2):
        p = 5*w-2
        if mu(w*p) == 0:
            continue
        markers = [r for r, _ in factors(p) if r < p]
        if not markers:
            continue
        for cap in (1, 7, 29, w, p//min(markers), p+1):
            direct = {}
            for r in markers:
                s = p//r
                for d, e in product(divisors(w), divisors(s)):
                    if d <= 3 or e <= 2 or cap*r*e*d < w*p:
                        continue
                    m = (w//d)*(s//e)
                    weight = Fraction(log_mark(d)**2, log_mark(w)**2)
                    weight *= Fraction(log_mark(e), log_mark(s))
                    direct[m, r] = -mu(d)*mu(e)*weight
                    equalities += m == cap
            complement = {}
            for m in divisors(w*p):
                h = gcd(m, w)
                k = m//h
                if m > cap or 3*h >= w:
                    continue
                rows_at_m = 0
                for r in markers:
                    if (p//k) % r or 2*r*k >= p:
                        continue
                    weight = Fraction(log_mark(w//h)**2, log_mark(w)**2)
                    weight *= 1-Fraction(log_mark(k), log_mark(p//r))
                    complement[m, r] = mu(w*p)*mu(m)*weight
                    rows_at_m += 1
                multi_marker += rows_at_m > 1
            assert direct == complement
            cases += 1
    assert equalities > 0 and multi_marker > 0
    return cases, equalities, multi_marker


def check_moving_boundary():
    # These are finite tests of the CRT rows and the moving endpoint.
    # The r band here is chosen for this short interval.
    start, width, cells = 3_200_000, 64_000, 50
    stop = start+width*cells
    caps = (stop//4, stop, 2*stop, 4*stop, 16*stop, 80*stop, 400*stop)
    affected_cells = {}
    rows = {}
    for p in range(53+1050*((start-53)//1050+1), stop+1, 1050):
        w = (p+2)//5
        if not mu(p) or not mu(w):
            continue
        cell = (p-start-1)//width
        left = start+width*cell
        for r, _ in factors(p):
            if not 7 < r <= 60:
                continue
            for d, e in product(divisors(w), divisors(p//r)):
                if d <= 3 or e <= 2:
                    continue
                z = r*e*d
                for cap in caps:
                    exact = 5*cap*z < p*(p+2)
                    approx = 5*cap*z < left*(left+2)
                    if exact != approx:
                        assert exact
                        assert affected_cells.setdefault((cap, z), cell) == cell
                        key = cap, r, e, d
                        rows[key] = rows.get(key, 0)+1
                        assert rows[key] <= width//(1050*z)+1
    assert rows
    return len(affected_cells), sum(rows.values())


def check_original():
    from CheckChen39CompanionFibers import ROWS, TAG, X, certified_arithmetic, check_rows

    check_rows()
    _, integer = certified_arithmetic()
    targets = [
        (15800000000000000000000000000000000000000001041604838672404158055377656, (3000017, 1)),
        (15800000000000000000000000000000000000000001611698289214152652938463556, (1, 3000017)),
    ]
    seen = set()
    for n, left in targets:
        assert X+X//2 < n <= 2*X and n % 30 == 16
        for r, (name, v, _, _), small in zip((1000003, 2000003), (ROWS[1], ROWS[3]), left):
            p = n-v
            s, rem = divmod(p, r)
            assert rem == 0 and X < 2*p <= 2*X and r**100 > X**8 and r**10 <= X
            w, rem = divmod(p+2, 5)
            assert rem == 0 and w % 210 == 11 and gcd(w, v) == 1 and (v+8) % TAG == 0
            big, rem = divmod(w, small)
            assert rem == 0 and small < big and small**100 < X**12
            assert all(integer(z).is_prime() == 1 for z in {r, s, big, small}-{1})
            assert big**100 > X**12 and s**5 > X
            assert r*big*s > X and (w//big)*(p//(r*s)) == small
            seen.add(('positive' in name, small == 1))
    assert len(seen) == 4
    print('4 physical rows at 2 original targets: both signs, both left prime-factor patterns')


def check_composite_cofactor_signs():
    from CheckChen39CompanionFibers import ROWS, TAG, X, certified_arithmetic

    _, integer = certified_arithmetic()
    positive_factors = (1000000007,)
    negative_factors = (100003, 100019, 100043)
    targets = (
        15700000000000000000000004463734863950869898160344416842966369152170956,
        15700000000000000000000001156574398098703900113059635724940644034881106,
    )
    r_band = (1000003, 2000003)
    assert all(integer(q).is_prime() == 1 for q in positive_factors+negative_factors+r_band)
    for swap, n in enumerate(targets):
        assert X+X//2 < n <= 2*X and n % 30 == 16
        center_times_left = []
        for arm, (row, r) in enumerate(zip((ROWS[1], ROWS[3]), r_band)):
            v = row[1]
            p = n-v
            w, rem = divmod(p+2, 5)
            assert rem == 0 and w % 210 == 11 and gcd(w, v) == 1
            assert X < 2*p <= 2*X and 5*X < 6*v and 8*v <= 7*X and (v+8) % TAG == 0
            assert X**8 < r**100 and r**10 <= X
            sign = 1 if arm == swap else -1
            small = positive_factors if sign > 0 else negative_factors
            s, rem = divmod(p, r)
            assert rem == 0
            q, rem = divmod(s, prod(small))
            assert rem == 0 and q**5 > X
            assert integer(q).is_prime() == 1 and integer(w).is_prime() == 1
            primes = small+(q,)
            assert len(set(primes+(r,))) == len(primes)+1
            # Verify the coefficient of each separate prime logarithm in
            # the whole signed sum. Both endpoints yield the same divisor set.
            coefficients = [0]*len(primes)
            for bits in product((0, 1), repeat=len(primes)):
                e = prod(a for a, bit in zip(primes, bits) if bit)
                assert (e**100 > X**18) == (e**5 > X)
                if e**5 > X:
                    for i, bit in enumerate(bits):
                        coefficients[i] += bit*(-1)**sum(bits)
            assert coefficients == [sign]*len(small)+[0]
            center_times_left.append((-1 if arm == 0 else 1)*sign)
        assert center_times_left == [2*swap-1]*2
    return len(targets)


def check_positive_rough_part():
    from CheckChen39CompanionFibers import ROWS, TAG, X, certified_arithmetic

    def lower_log(x):
        t = (x-1)/(x+1)
        return 2*sum(t**(2*i+1)/(2*i+1) for i in range(16))

    bound = lower_log(Fraction(3))*lower_log(Fraction(23, 18))/2
    assert bound > Fraction(13464, 100000)
    assert Fraction(1, 24*factorial(11)) < Fraction(105, 10**11)
    arb, integer = certified_arithmetic()
    center = (-arb.const_euler()).exp()*(arb(23)/18).log()
    assert arb('.13762632869') < center < arb('.13762632870')
    center_six = (-arb.const_euler()).exp()*(arb(61)/51).log()
    assert arb('.10052832756') < center_six < arb('.10052832757')
    for lower, ratio, cost, rest in (
        ('.13762', '1.10', '.004446', '.0299'),
        ('.10052', '1.15', '.009263', '.0302'),
    ):
        ratio = Fraction(ratio)
        net = (ratio-1)/(ratio+1)-Fraction(rest)
        net -= (Fraction(cost)+Fraction(11, 10**10))/(Fraction('.14655')+Fraction(lower))
        assert net > Fraction('.002')
    n = 15700000000000000000000000000000002138238214125381277745615617156675806
    arms = ((ROWS[1], (1000003, 3000017), (1009, 1013)),
            (ROWS[3], (2000003,), (1019,)))
    assert X+X//2 < n <= 2*X and n % 30 == 16
    pairs = 0
    for row, markers, short in arms:
        v = row[1]
        p = n-v
        w, rem = divmod(p+2, 5)
        assert rem == 0 and w % 210 == 11 and integer(w).is_prime() == 1
        assert X < 2*p <= 2*X and 5*X < 6*v and 8*v <= 7*X
        assert gcd(w, v) == 1 and (v+8) % TAG == 0
        q, rem = divmod(p, prod(markers+short))
        assert rem == 0
        primes = markers+short+(q,)
        assert len(set(primes)) == len(primes)
        assert all(integer(k).is_prime() == 1 and k**100 > X**3 for k in primes)
        assert set(markers) == {k for k in primes if X**8 < k**100 and k**10 <= X}
        for r in markers:
            others = tuple(k for k in primes if k != r)
            coefficients = dict.fromkeys(others, 0)
            for bits in product((0, 1), repeat=len(others)):
                e = prod(k for k, bit in zip(others, bits) if bit)
                if e**100 > X**6:
                    for k, bit in zip(others, bits):
                        coefficients[k] += bit*(-1)**sum(bits)
            assert coefficients == {k: int(k in short) for k in others}
            pairs += len(short)
    assert pairs == 5
    return int(bound*10**10), pairs


def check_rough_projection():
    wheel = 11*13
    residue_cases = 0
    for r, e, d in product((17, 19), (1, 11, 13, 23), (1, 11, 13, 29)):
        if gcd(r*e, d) != 1:
            continue
        for a, b in product(divisors(wheel), repeat=2):
            d_new, e_new = lcm(d, a), lcm(e, b)
            period = lcm(wheel, d_new, r*e_new)
            counts = [0]*wheel
            first = (-53*pow(1050, -1, r*e_new)) % (r*e_new)
            for i in range(first, period, r*e_new):
                if (11+210*i) % d_new == 0:
                    counts[i % wheel] += 1
            high = r*(d//gcd(d, wheel))*(e//gcd(e, wheel))
            for i, count in enumerate(counts):
                w, p = 11+210*i, 53+1050*i
                keep = w % a == 0 and p % b == 0
                original = w % gcd(d, wheel) == 0 and p % gcd(e, wheel) == 0
                assert Fraction(count, period//wheel) == Fraction(int(keep and original), high)
                residue_cases += 1
    return residue_cases


def check_genuine_and_composite_fibers():
    prime_rows = zero_rows = boundary_rows = nonzero_rows = 0
    for w in range(5, 4001, 2):
        p = 5*w-2
        if gcd(w*p, 6) != 1 or mu(w*p) == 0:
            continue
        for r, _ in factors(p):
            s = p//r
            if s <= r:
                continue
            primes = [q for q, _ in factors(s)]
            least = min(primes)
            for d in divisors(w):
                if d <= 3:
                    continue
                h = w//d
                boundary = Fraction(h*s, least)
                for cap in {Fraction(w+1), max(Fraction(w+1), boundary)}:
                    # Each entry is the coefficient of a distinct log(q).
                    kept = [sum(mu(e) for e in divisors(s)
                                if e % q == 0 and h*s <= cap*e) for q in primes]
                    lost = [sum(mu(e) for e in divisors(s)
                                if e % q == 0 and h*s > cap*e) for q in primes]
                    if len(primes) == 1:
                        assert kept == [-1] and lost == [0]
                        prime_rows += 1
                    else:
                        assert kept == [-v for v in lost]
                        if h*s <= cap*least:
                            assert not any(kept)
                            zero_rows += 1
                            boundary_rows += h*s == cap*least
                        elif any(kept):
                            nonzero_rows += 1
    assert min(prime_rows, zero_rows, boundary_rows, nonzero_rows) > 0
    return prime_rows, zero_rows, boundary_rows, nonzero_rows


if __name__ == '__main__':
    print('signed complementary-divisor cutoffs:', check_identities())
    print('exact low-wheel class densities:', check_projection())
    print('single-divisor regroupings on the two affine forms:', check_single_divisor())
    print('exact normalized frontiers, included equalities, multi-marker cells:',
          check_exact_frontier())
    print('moving-boundary moduli and CRT rows:', check_moving_boundary())
    check_original()
    print('original targets with opposite signs of the paired composite-cofactor rows:',
          check_composite_cofactor_signs())
    print('rough-row lower constant times 10^10 (rounded down), marked pairs at one target:',
          check_positive_rough_part())
    print('two low divisibility conditions on the completed physical classes:',
          check_rough_projection())
    print('genuine prime fibers, zero composite fibers, equalities, nonzero far fibers:',
          check_genuine_and_composite_fibers())
