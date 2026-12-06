"""Finite, independent checks of shifted Chen rows and the short-gap count."""

from bisect import bisect_right
from math import gcd
from functools import cache


def chen_table(limit):
    omega = bytearray(limit + 3)
    prime = bytearray(limit + 3)
    for p in range(2, limit + 3):
        if omega[p]:
            continue
        prime[p] = 1
        power = p
        while power <= limit + 2:
            for k in range(power, limit + 3, power):
                omega[k] += 1
            power *= p
    return [bool(prime[k] and omega[k+2] <= 2) for k in range(limit + 1)]


def check_moduli():
    count = 0
    for n in range(4, 6*150+4, 6):
        for d in range(1, 151):
            rows = [(a, (n-a) % d, (n+6-a) % d) for a in range(d)]
            possible = any(gcd(a*(a+2)*b*(b+2)*c*(c+2), d) == 1 for a, b, c in rows)
            assert possible == (d % 5 != 0 or n % 5 not in (1, 4))
            count += 1
    return count


def main():
    X = 200_000
    N = 3*X//5
    chen = chen_table(2*X+6)
    assert chen[17] and chen[23] and not chen[79]  # 81 has four prime factors.
    left = [p for p in range(N+1, 2*N+1) if chen[p] and p % 6 == 5]

    @cache
    def row(n, d, a):
        return tuple(p for p in left if p % d == a and N < n-p <= 2*N and chen[n-p])

    example = None
    for n in range(300_004, 301_205, 6):
        for d, a in ((18, 5), (49, 3), (49, 4), (77, 5), (90, 17)):
            b, c = (n-a) % d, (n+6-a) % d
            if gcd(a*(a+2)*b*(b+2)*c*(c+2), d) != 1:
                continue
            u, v = row(n, d, a), row(n+6, d, a)
            if min(len(u), len(v)) >= 5 and set(u).isdisjoint(v):
                example = (n, d, a, len(u), len(v), u[0], v[0])
                break
        if example:
            break
    assert example is not None
    n, d, a, n0, n6, p0, p6 = example
    print(f"X={X}, n={n}, d={d}, left residue={a}: {n0} and {n6} genuine lefts; "
          f"zero common lefts in this admissible row. Sample lefts {p0}, {p6}.")
    unrestricted = next(p for p in row(n, 6, 5) if chen[n-p+6])
    print(f"The same target has a full witness outside that row: "
          f"{n}={unrestricted}+{n-unrestricted}, shifted right {n-unrestricted+6}.")

    wheel = 2*3*5*7
    H = 50
    def rough_chen(t):
        return chen[t] and gcd(t*(t+2), wheel) == 1

    stock = [r for r in range(5, 2*X+1, 6) if rough_chen(r)]
    isolated = [r for i, r in enumerate(stock)
                if i+1 == len(stock) or stock[i+1]-r > 6*H]
    assert all(v-u > 6*H for u, v in zip(isolated, isolated[1:]))
    assert len(isolated) <= 1+2*X//(6*H)
    stock_set = set(stock)
    starting = [q for q in row(n, 6, 5) if q in stock_set and rough_chen(n-q)]
    by_gap = [0]*(H+1)
    kept = 0
    for q in starting:
        count = 0
        for h in range(1, H+1):
            if q+6*h not in stock_set:
                continue
            roots = (0,-2,-6*h,-6*h-2,n,n+2)
            assert len(set(roots)) == 6
            assert all(gcd(q-t, wheel) == 1 for t in roots)
            by_gap[h] += 1
            count += 1
        k = bisect_right(stock, q)
        assert bool(count) == (k < len(stock) and stock[k]-q <= 6*H)
        kept += bool(count)
    assert kept == len(starting)-len(set(starting).intersection(isolated))
    print(f"At n={n}, {kept} of {len(starting)} rough starting representations have a successor. "
          f"All six forms pass the cutoff 7 at {sum(c>0 for c in by_gap)} distinct shifts h<=50.")

    tests = 0
    for n in range(300_004, 300_605, 6):
        points = row(n, 6, 5)
        for H in (6, 30, 120, 600, 2400):
            adjacent = {q for q, r in zip(points, points[1:]) if r-q <= H}
            direct = {q for q in points if any(q < r <= q+H for r in points)}
            assert adjacent == direct
            assert len(points) - len(adjacent) <= 2*N//H + 1
            for q, r in zip(points, points[1:]):
                if r-q <= H:
                    h, rem = divmod(r-q, 6)
                    assert rem == 0 and h >= 1
                    assert all(chen[t] for t in (q, n-q, q+6*h, n-q-6*h))
            tests += 1
    print(f"{check_moduli()} target/modulus pairs checked, {tests} physical short-gap counts checked.")


if __name__ == "__main__":
    main()
