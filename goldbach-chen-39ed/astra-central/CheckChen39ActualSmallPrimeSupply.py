"""Exact CRT covariances and physical right inventories; Python standard library."""

from fractions import Fraction
from math import gcd, isqrt, prod


WHEEL = 1050
LOCAL = (11, 13, 17, 19)
PERIOD = prod(LOCAL)


def primes_through(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            start = p * p
            sieve[start::p] = bytes((limit - start) // p + 1)
    return [p for p, flag in enumerate(sieve) if flag]


def squarefree_factors(n, primes):
    factors = []
    for p in primes:
        if p * p > n:
            break
        if n % p == 0:
            n //= p
            if n % p == 0:
                return None
            factors.append(p)
    if n > 1:
        factors.append(n)
    return factors


def wheel_prime_flags(first, count, shift, primes):
    flags = bytearray(b"\x01") * count
    for p in primes:
        if WHEEL % p == 0:
            assert (first + shift) % p
            continue
        k = -(first + shift) * pow(WHEEL, -1, p) % p
        if k < count:
            flags[k::p] = bytes((count - 1 - k) // p + 1)
    return flags


def physical_rows(x, b, primes):
    lo, hi = 5 * x // 6, 7 * x // 8
    start = lo + 1 + (b - lo - 1) % WHEEL
    count = (hi - start) // WHEEL + 1
    q_prime = wheel_prime_flags(start, count, 0, primes)
    t_prime = wheel_prime_flags(start, count, 6, primes)
    hard = b % 150 == 47
    entries = []
    for i, valid in enumerate(q_prime):
        if not valid:
            continue
        q = start + i * WHEEL
        t = q + 6
        if not t_prime[i]:
            tags = squarefree_factors(t, primes)
            if tags is None or len(tags) != 2 or tags[0] ** 250 <= x ** 23:
                continue
            # t <= .9*x and (.9*x)**.5 < x**.49998, as checked in main.
        vf = squarefree_factors(q + 2, primes)
        tf = squarefree_factors(q + 8, primes)
        if vf is None or tf is None or gcd(q + 2, q + 8) != 1:
            continue
        if gcd(q * t, (q + 2) * (q + 8)) != 1 or gcd(q, t) != 1:
            continue
        u_count = len(tf) - int(hard)
        if hard:
            assert 5 in tf and (q + 8) % 25 != 0
        if max(len(vf), u_count) > 12 or len(vf) + u_count > 21:
            continue
        terminal = bool(t_prime[i] and len(vf) <= 2 and u_count <= (1 if hard else 2))
        entries.append((q, bool(t_prime[i]), terminal))
    return entries


def segmented_factor_rows(x, b, primes):
    """Factor all four progressions, independently of the prime-flag test."""
    lo, hi = 5 * x // 6, 7 * x // 8
    first = lo + 1 + (b - lo - 1) % WHEEL
    values = list(range(first, hi + 1, WHEEL))
    tables = []
    for shift in (0, 2, 6, 8):
        rest = [q + shift for q in values]
        order = bytearray(len(values))
        squarefree = bytearray(b"\x01") * len(values)
        least = [0] * len(values)
        for p in primes:
            if WHEEL % p == 0:
                if (first + shift) % p:
                    continue
                start, step = 0, 1
            else:
                start = -(first + shift) * pow(WHEEL, -1, p) % p
                step = p
            for i in range(start, len(values), step):
                if least[i] == 0:
                    least[i] = p
                rest[i] //= p
                order[i] += 1
                while rest[i] % p == 0:
                    squarefree[i] = 0
                    rest[i] //= p
                    order[i] += 1
        for i, last in enumerate(rest):
            if last > 1:
                order[i] += 1
                if least[i] == 0:
                    least[i] = last
        tables.append((order, squarefree, least))
    entries = []
    hard = b % 150 == 47
    for i, q in enumerate(values):
        if not all(row[1][i] for row in tables):
            continue
        qcount, vcount, tcount, full_ucount = (row[0][i] for row in tables)
        if qcount != 1 or tcount > 2 or tables[2][2][i] ** 250 <= x ** 23:
            continue
        ucount = full_ucount - int(hard)
        if max(vcount, ucount) > 12 or vcount + ucount > 21:
            continue
        full = [q, q + 2, q + 6, q + 8]
        if any(gcd(value, prev) > 1 for j, value in enumerate(full) for prev in full[:j]):
            continue
        entries.append((q, tcount == 1, tcount == 1 and vcount <= 2 and ucount <= (1 if hard else 2)))
    return entries


def crt_projection(entries, which):
    counts = [0] * PERIOD
    for item in entries:
        if which == 0 or item[which]:
            counts[item[0] % PERIOD] += 1
    for p in LOCAL:
        stride = PERIOD // p
        totals = [0] * stride
        for a, mass in enumerate(counts):
            totals[a % stride] += mass
        shift = (2 * pow(stride, -1, p) % p) * stride
        counts = [totals[a % stride] - mass - counts[(a + shift) % PERIOD]
                  for a, mass in enumerate(counts)]
    return counts


def low_counts(entries):
    blocked = {p: [0] * p for p in LOCAL}
    prime_mask = terminal_mask = 0
    for i, (q, prime_t, terminal) in enumerate(entries):
        bit = 1 << i
        if prime_t:
            prime_mask |= bit
        if terminal:
            terminal_mask |= bit
        for p in LOCAL:
            blocked[p][q % p] |= bit
            blocked[p][(q - 2) % p] |= bit
    total_mask = (1 << len(entries)) - 1
    masks = (total_mask, prime_mask, terminal_mask)
    minimum = [len(entries) + 1] * 3
    totals = [0] * 3
    best_num, best_den, worst_a = -2, 1, None
    projections = [crt_projection(entries, j) for j in range(3)]
    for a in range(PERIOD):
        forbidden = 0
        for p in LOCAL:
            forbidden |= blocked[p][a % p]
        retained = total_mask ^ forbidden
        counts = [(retained & mask).bit_count() for mask in masks]
        assert counts == [projection[a] for projection in projections]
        assert counts[0] > 0
        num, den = counts[0] - 2 * counts[1], counts[0]
        if num * best_den > best_num * den:
            best_num, best_den, worst_a = num, den, a
        for j, value in enumerate(counts):
            minimum[j] = min(minimum[j], value)
            totals[j] += value
    for j, mask in enumerate(masks):
        assert totals[j] == mask.bit_count() * prod(p - 2 for p in LOCAL)
    direct = [item for item in entries
              if gcd((worst_a - item[0]) * (worst_a - item[0] + 2), PERIOD) == 1]
    assert len(direct) == best_den
    assert sum(1 - 2 * int(prime_t) for _, prime_t, _ in direct) == best_num
    return [mask.bit_count() for mask in masks], minimum, Fraction(best_num, best_den)


def covariance_check():
    roots = (0, -2, -6, -8)
    n = 754
    ambient = [q for q in range(PERIOD)
               if all((q - r) % p for p in LOCAL for r in roots)
               and (n - q) * (n - q + 2) % LOCAL[0] != 0]
    high = LOCAL[1:]

    def model(targets):
        mass = Fraction(1)
        for p in high:
            allowed = set(range(p)) - {r % p for r in roots}
            excluded = {r % p for target in targets for r in (target, target + 2)}
            mass *= Fraction(len(allowed - excluded), len(allowed))
        return mass

    def clean(q, target):
        return all((target - q) * (target - q + 2) % p for p in high)

    for multiplier in (0, 1, 13, 17, 19):
        m = n + multiplier * WHEEL * LOCAL[0]
        hn, hm = model((n,)), model((m,))
        groups = [[0, 0], [0, 0]]
        for q in ambient:
            groups[bool(clean(q, n))][bool(clean(q, m))] += 1
        covariance = sum((i - hn) * (j - hm) * groups[i][j]
                         for i in (0, 1) for j in (0, 1)) / len(ambient)
        assert covariance == model((n, m)) - hn * hm
    print("finite covariance identities", 5, "period", PERIOD)


if __name__ == "__main__":
    covariance_check()
    x = 10 ** 9
    assert x ** 9 < 2 ** 2000
    assert 10 * (7 * x // 8 + 6) <= 9 * x and 9 ** 25000 * x < 10 ** 25000
    table = primes_through(isqrt(7 * x // 8 + 8))
    for b in (11, 311, 347, 647):
        entries = physical_rows(x, b, table)
        assert entries == segmented_factor_rows(x, b, table)
        stock, minima, signed = low_counts(entries)
        print("X", x, "wheel", b, "stock", stock, "low minima", minima, "max signed ratio", signed)
