"""Independent integer and score checks for the original .49 cross cutoff."""

from functools import cache
from itertools import combinations
from math import isqrt, log, prod


CASES = (
    ("cross and both axes", 1_000_000_000, 1_500_000_016, 854_518_997, 103,
     (True, True, True)),
    ("w axis only", 3_815_195_547, 5_722_793_560, 3_338_296_103, 193,
     (False, True, False)),
    ("coverage in the count envelope", 4_000_000_000, 6_000_000_100,
     3_338_296_103, 193, (False, False, False)),
    ("u axis only", 6_493_407_147, 9_740_110_822, 5_681_731_253, 73,
     (True, False, False)),
)


def prime_table(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            first = p * p
            sieve[first::p] = b"\x00" * ((limit - first) // p + 1)
    return tuple(p for p in range(2, limit + 1) if sieve[p])


PRIMES = prime_table(isqrt(2 * max(row[1] for row in CASES) + 8))


@cache
def factors(m):
    labels = []
    for p in PRIMES:
        if p * p > m:
            break
        while m % p == 0:
            labels.append(p)
            m //= p
    if m > 1:
        labels.append(m)
    return tuple(labels)


def cutoff(x):
    lo, hi = 1, x
    power = x ** 49
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** 100 <= power:
            lo = mid
        else:
            hi = mid - 1
    assert lo ** 100 <= power < (lo + 1) ** 100
    return lo


def home_wheel(n):
    if n % 30 in (4, 16, 28):
        return "A", (647 if n % 7 in (2, 4) else 347)
    assert n % 30 in (10, 22)
    return "B", (653 if n % 7 in (1, 3) else 353)


def axis_scores(m, D):
    """Floating score display. All threshold and zero tests use integers."""
    ps = factors(m)
    inert = tuple(p for p in ps if p % 3 == 2)
    split = tuple(p for p in ps if p % 3 == 1)
    alpha = {p: log(p) / log(m) for p in ps}
    all_ds = [1]
    for p in ps:
        all_ds += [p * d for d in all_ds]
    short = tuple(d for d in all_ds if 1 < d and d * d < m)
    short_ps = tuple(p for p in ps if p * p < m)
    active = tuple(p for p in ps if p <= D)
    G0 = G1 = U = V = W = selector = tail = 0.0

    def g(d):
        r = tuple(p for p in inert if d % p == 0)
        if not r:
            return 1 - log(d) / log(m)
        if len(r) == 1:
            return alpha[r[0]]
        return 0.0

    @cache
    def hit(d, need):
        if need == 0:
            return 1.0
        return sum(
            log(p) / log(m // d) * hit(d * p, need - int(p % 3 == 2))
            for p in ps if d % p and d * p <= D
        )

    def extended(d):
        j = sum(d % r == 0 for r in inert)
        if j:
            return hit(d, max(0, 2 - j))
        return sum(
            log(p) / log(m // d) * (1 if p % 3 == 1 else hit(d * p, 1))
            for p in ps if d % p and d * p <= D
        )

    for d in short:
        is_prime_d = d in ps
        g_d = g(d)
        t = log(d) / log(m)
        base_term = (1 if d % 3 == 1 else -1) * (1 - 2 * t)
        G0 += g_d
        if is_prime_d:
            G1 += g_d
        if d <= D:
            if g_d:
                U += g_d * extended(d)
                if is_prime_d:
                    V += g_d * alpha[d] * extended(d)
        else:
            tail += 1 + base_term - (1 + int(is_prime_d)) * g_d

    for p in short_ps:
        W += g(p) * sum(alpha[q] for q in short_ps if q != p and p * q <= D)
        if p <= D:
            low = min(p, isqrt(D // p))
            upper = D // (p * low)
            earlier = sum(q < p and q <= low for q in ps)
            refund = sum(alpha[q] for q in split if p < q <= upper) if p in split else 0
            selector += ((earlier - earlier * (earlier - 1) // 2) * g(p)
                         + (1 - earlier) * refund)

    T = (2 ** len(split)) * alpha[inert[0]] if len(inert) == 1 else 0
    character = T - (G0 - U) - (G1 - W - V) - tail
    alternative = T - (G0 - U) - (G1 - selector) - tail
    count_score = (1 - len(active)
                   + sum(alpha[r] + alpha[s] for r, s in combinations(active, 2) if r*s<=D)
                   - int(not active and len(ps)>1))
    if len(inert) >= 3:
        saturation = prod(split) * inert[-1] * inert[-2] <= D
        no_tail = all(d <= D for d in short)
        assert (abs(character) < 1e-9) == (saturation and no_tail)
    return ps, len(inert), (count_score, character, alternative)


def check_case(case):
    name, X, n, q, finite_bound, expected = case
    D = cutoff(X)
    arm, residue = home_wheel(n)
    assert q % 1050 == residue
    w = q + 6 if arm == "A" else q
    b = q if arm == "A" else q + 6
    assert (w + 2) % 5 == 0
    u = (w + 2) // 5
    p = n - q
    assert n % 6 == 4 and X + X // 2 < n <= 2 * X
    assert 5 * X // 6 < w - 6 < w <= 7 * X // 8
    assert factors(p) == (p,) and factors(b) == (b,)
    assert len(factors(p + 2)) <= 2 and len(factors(b + 2)) <= 2
    six = [r for v in (p, p + 2, q, q + 2, q + 6, q + 8) for r in factors(v)]
    assert len(six) == len(set(six))
    (up, ju, su), (wp, jw, sw) = axis_scores(u, D), axis_scores(w, D)
    for ps in (up, wp):
        marks = tuple(r for r in ps if r % 3 == 1 and r <= finite_bound)
        assert len(marks) == 2 and min(marks) > 7 and max(marks) ** 2 < min(u, w)
    own_u, own_w, cross = up[-1] * up[-2], wp[-1] * wp[-2], up[-1] * wp[-1]
    signature = own_u > D, own_w > D, cross > D
    assert signature == expected
    assert max(own_u, own_w, cross) == prod(sorted(up + wp)[-2:])
    assert not (signature[0] and signature[1] and not signature[2])
    cross_loss = sum(log(r) * log(s) / (log(u) * log(w))
                     for r in up for s in wp if r * s > D)
    envelope_gap = -max(su) - max(sw) + cross_loss
    assert (abs(envelope_gap) < 1e-9) == (not any(signature))
    print(f"{name}: {arm} X={X} n={n} p={p} q={q} b={b} D={D}")
    print(f"  p+2={factors(p+2)} b+2={factors(b+2)} u={up} w={wp} j={(ju,jw)}")
    print(f"  products={(own_u,own_w,cross)} axis u={su} axis w={sw}")
    print(f"  cross loss={cross_loss:.9f} envelope gap={envelope_gap:.9f}")


if __name__ == "__main__":
    for certificate in CASES:
        check_case(certificate)
