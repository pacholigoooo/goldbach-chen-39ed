"""Exact small checks in Z[T]/(T^m-1) for the two-frequency Chen gate."""

from collections import Counter


def factors(n):
    out = []
    p = 2
    while p * p <= n:
        while n % p == 0:
            out.append(p)
            n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out


def prime(n):
    return n > 1 and len(factors(n)) == 1


def chen(n):
    return prime(n) and len(factors(n + 2)) <= 2


def roots(m):
    return [a for a in range(2, m - 1) if a * a % m == 1]


def product(a, b, m):
    c = Counter()
    for i, x in a.items():
        for j, y in b.items():
            c[(i + j) % m] += x * y
    return c


def newton(m, k):
    vals = roots(m)
    powers = [Counter((j * v) % m for v in vals) for j in range(2**k - 1)]
    es = [Counter({0: 1})]
    for j in range(1, 2**k - 1):
        row = Counter()
        for h in range(1, j + 1):
            piece = product(es[j - h], powers[h], m)
            if h % 2:
                row.update(piece)
            else:
                row.subtract(piece)
        assert all(value % j == 0 for value in row.values())
        es.append(Counter({r: v // j for r, v in row.items() if v}))
    for s in (1, 2):
        gate = Counter({0: 1})
        for i in range(s + 1, k + 1):
            factor = Counter({0: 1})
            factor.subtract(es[2**i - 2])
            gate = product(gate, factor, m)
        assert gate == Counter({0: int(len(factors(m)) <= s)})


def joint_roots():
    count = 0
    for q in range(17, 1000, 6):
        for shift in (2, 8):
            if (q + shift) % 5 != 0:
                continue
            t, u = q + 6, (q + shift) // 5
            modulus = t * u
            combined = Counter((5 * u * x - t * y) % modulus
                for x in [1, t - 1, *roots(t)] for y in [1, u - 1, *roots(u)])
            direct = Counter(((shift - 6) * z) % modulus for z in [1, modulus - 1, *roots(modulus)])
            assert combined == direct
            count += 1
    print('joint physical root-sum identities in both wheels:', count)


def main():
    hist = Counter()
    for m in range(3, 4001, 2):
        ps = factors(m)
        if len(ps) > 2 or len(ps) != len(set(ps)):
            continue
        xs = roots(m)
        z1 = Counter(xs)
        diff = product(z1, z1, m)
        diff.subtract((2 * x) % m for x in xs)
        assert diff == Counter({0: 2 * (len(ps) - 1)})
        hist[len(ps)] += 1
    print('two-frequency group-ring identities by rank:', sorted(hist.items()))
    for m in (3, 15, 105, 1155):
        newton(m, 4)
    print('Newton rank gates for s=1,2 verified at 3,15,105,1155')
    joint_roots()

    for n in range(1066, 105001, 1050):
        chosen = {}
        for q in range(17, min(n - 3, 501), 6):
            if not chen(n - q) or not prime(q) or (q + 8) % 5 or not prime((q + 8) // 5):
                continue
            if len(factors(q + 2)) > 2:
                continue
            t = q + 6
            pf = factors(t)
            if len(pf) <= 2 and len(set(pf)) == len(pf):
                chosen.setdefault(len(pf), (n, n - q, q, t, pf))
        if 1 in chosen and 2 in chosen:
            print('same hard-row target, true p, q and both companions:', chosen)
            break
    else:
        raise AssertionError('no hard-row sample found')


if __name__ == '__main__':
    main()
