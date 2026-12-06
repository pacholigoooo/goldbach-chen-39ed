"""Check the local factors, finite lower weight and a physical A/B window."""

from fractions import Fraction
from math import gcd, isqrt, prod


def primes_to(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            first = p * p
            sieve[first::p] = b"\x00" * ((limit - first) // p + 1)
    return [n for n in range(2, limit + 1) if sieve[n]]


def right_forms(branch, u):
    q = 5 * u - (8 if branch == "A" else 2)
    t = q + (2 if branch == "A" else 8)
    return u, q, q + 6, t


def local_checks():
    for wheel in (71, 131):
        for branch in ("A", "B"):
            assert all(gcd(value, 210) == 1 for value in right_forms(branch, wheel))
            _, q, g, t = right_forms(branch, wheel)
            assert (q + 8 if branch == "A" else q + 2) == 5 * wheel
            assert all(gcd(value, 1050) == 1 for value in (q, g, t))
    for n7 in range(7):
        q_class = 647 if n7 in (2, 4) else 347
        assert (q_class + 8) // 5 in (71, 131)
        assert q_class % 7 not in (n7, (n7 + 2) % 7)

    tested = 0
    for ell in primes_to(199):
        if ell <= 7:
            continue
        roots = {}
        for branch, expected in (("A", {-6, -4, 0, 2}), ("B", {0, 2, 6, 8})):
            forbidden_u = {u for u in range(ell)
                           if 0 in {v % ell for v in right_forms(branch, u)}}
            roots[branch] = forbidden_u
            t_roots = {right_forms(branch, u)[3] % ell for u in forbidden_u}
            assert t_roots == {r % ell for r in expected}
            assert len(forbidden_u) == 4
            assert Fraction(1, ell - 1) / Fraction(ell - 4, ell - 1) == Fraction(1, ell - 4)
        assert len(roots["A"] | roots["B"]) == 6
        # Both true-left roots can coincide with existing roots. Every mother
        # still removes exactly one member of the same forbidden union.
        for n in range(ell):
            rejected = {u for u in range(ell)
                        if prod((*right_forms("A", u), n - (5*u-8), n + 2 - (5*u-8))) % ell == 0}
            for coordinate in range(4):
                mapped = {right_forms("A", u)[coordinate] % ell for u in rejected}
                assert 0 in mapped and len(mapped - {0}) == len(rejected) - 1
            tested += 1
    for divisors in ((), (11,), (13,), (11, 13), (13, 17, 19)):
        d = prod(divisors)
        for branch in ("A", "B"):
            count = sum(gcd(prod(right_forms(branch, u)), d) == 1 for u in range(d))
            assert count == prod(p - 4 for p in divisors)
    print("local prime/target checks", tested, "CRT and both wheels passed")


def lower_weight(j):
    z = Fraction(1, 4)
    y = z**j
    expected = y * prod(y - z**h for h in range(1, 4)) / prod(1 - z**h for h in range(1, 4))
    combined = (4096*y**4 - 1344*y**3 + 84*y**2 - y) / 2835
    assert expected == combined
    return combined


def moment_checks():
    weights = [lower_weight(j) for j in range(20)]
    errors = [int(j == 0) - weight for j, weight in enumerate(weights)]
    assert errors[:4] == [0, 0, 0, 0]
    assert all(x >= 0 for x in errors) and max(errors) == errors[4] == Fraction(1, 4**10)
    assert Fraction(9, 10000) / Fraction(1379056, 10**6) > Fraction(6526, 10**7)
    theta, xlo, xhi = Fraction(499, 1000), Fraction(8, 100), Fraction(1, 10)
    assert 2*(theta-xlo)/(1-xlo) == Fraction(419, 460)
    assert 2*theta/(1-xhi) == Fraction(499, 450) < 2
    print("20 orders; largest false debit", max(errors), "at total order", 4 + 2)
    return weights


def factors(n, primes):
    result = []
    for p in primes:
        if p*p > n:
            break
        while n % p == 0:
            result.append(p)
            n //= p
    if n > 1:
        result.append(n)
    return result


def strict_upper_root(X):
    # The largest integer r with r < X^(.49998).
    target = X**24999
    lo, hi = 1, isqrt(X) + 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**50000 < target:
            lo = mid
        else:
            hi = mid
    return lo


def prime_flags(first, step, count, primes):
    """Independent sieve on the actual arithmetic progression."""
    if count == 0:
        return bytearray()
    last = first + (count-1)*step
    assert min(first, last) > primes[-1]
    flags = bytearray(b"\x01") * count
    for ell in primes:
        if ell*ell > max(first, last):
            break
        if step % ell == 0:
            if first % ell == 0:
                return bytearray(count)
            continue
        start = -first * pow(step, -1, ell) % ell
        if start < count:
            flags[start::ell] = b"\x00" * ((count - start - 1)//ell + 1)
    return flags


def check_counts(counts, weights):
    total = sum(counts)
    direct = sum(n*weight for n, weight in zip(counts, weights))
    moments = [sum(n * Fraction(1, z)**j for j, n in enumerate(counts))
               for z in (256, 64, 16, 4)]
    combined = sum(c*m for c, m in zip((4096, -1344, 84, -1), moments)) / 2835
    assert direct == combined
    assert 0 <= counts[0] - direct <= Fraction(total, 4**10)
    return f"M={total} true={counts[0]} K={float(direct):.10f}"


def check_window(weights):
    X, n = 10**8, 170000026
    assert X + X//2 < n <= 2*X and n % 30 == 16
    A, B = 5*X//6, 7*X//8
    left_wheel = 131 if n % 7 in (2, 4) else 71
    primes = primes_to(isqrt(2*X + 8))
    upper_r = strict_upper_root(X)
    assert 2**2000 > X**9  # The finite X^.0045 cutoff is below two.
    print("finite common window", X, "target", n, "A wheel for this target", left_wheel)
    for wheel in (71, 131):
        right = {branch: [0]*20 for branch in ("A", "B")}
        independent_pairs = dict.fromkeys(right, 0)
        with_left = [0]*20
        lo, hi = (A + 8)//5 + 1, (B + 2)//5
        grid = range(lo + (wheel-lo) % 210, hi + 1, 210)
        is_prime_u = prime_flags(grid.start, 210, len(grid), primes)
        is_prime_outer = {shift: prime_flags(5*grid.start + shift, 1050, len(grid), primes)
                          for shift in (-8, -2, 4)}
        is_prime_left = prime_flags(n + 8 - 5*grid.start, -1050, len(grid), primes)
        for index, u in enumerate(grid):
            assert bool(is_prime_u[index]) == (len(factors(u, primes)) == 1)
            if not is_prime_u[index]:
                continue
            for branch in ("A", "B"):
                _, q, g, t = right_forms(branch, u)
                assert A < q <= B
                ft = factors(t, primes)
                if len(ft) > 2:
                    continue
                if len(ft) == 2 and not (ft[0]**250 > X**23 and ft[0] <= upper_r):
                    continue
                fq, fg = factors(q, primes), factors(g, primes)
                all_right = fq + fg + ft + [5, u]
                j = len(fq) + len(fg) - 2
                if len(set(all_right)) != len(all_right) or max(len(fq), len(fg)) > 12 or j > 19:
                    continue
                right[branch][j] += 1
                pair = is_prime_outer[q-5*u][index] and is_prime_outer[g-5*u][index]
                independent_pairs[branch] += pair
                assert bool(pair) == (j == 0)
                if branch == "A" and wheel == left_wheel:
                    p = n-q
                    fp, fp2 = factors(p, primes), factors(p+2, primes)
                    assert bool(is_prime_left[index]) == (len(fp) == 1)
                    full = all_right + fp + fp2
                    if len(fp) == 1 and len(fp2) <= 2 and len(set(full)) == len(full):
                        with_left[j] += 1
        for branch in ("A", "B"):
            assert independent_pairs[branch] == right[branch][0]
            print(wheel, branch, check_counts(right[branch], weights))
        if wheel == left_wheel:
            print(wheel, "A true-left shape", check_counts(with_left, weights))


if __name__ == "__main__":
    local_checks()
    check_window(moment_checks())
