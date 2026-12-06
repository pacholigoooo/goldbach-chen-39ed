"""Replay the four-prime cover and the separate larger five-prime certificate."""

from collections import Counter
from itertools import product
from math import isqrt


def smallest_factors_and_omega(limit):
    smallest = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if smallest[p] != p:
            continue
        for value in range(p*p, limit+1, p):
            if smallest[value] == value:
                smallest[value] = p
    omega = [0]*(limit+1)
    for value in range(2, limit+1):
        omega[value] = omega[value//smallest[value]]+1
    return smallest, omega


def genuine_endpoints(limit):
    factors, omega = smallest_factors_and_omega(limit+8)
    return [q for q in range(5, limit+1, 6) if factors[q] == q
            and factors[q+6] == q+6 and omega[q+2] <= 2 and omega[q+8] <= 2]


def hit_maximum(row, p):
    counts = Counter(r for q in row for r in (q % p, (q-2) % p))
    return max(counts.values(), default=0)


def safe(q, p, target):
    return target is None or q % p not in (target, (target+2) % p)


def verify(points, slots, exceptions):
    # If p exceeds the diameter divided by six, q modulo p is injective.
    # Such a prime can kill at most two points of any row.
    cut = (max(points)-min(points))//6
    smallest, _ = smallest_factors_and_omega(cut)
    primes = [p for p in range(11, cut+1) if smallest[p] == p]
    bounds = {}
    for r5, r7 in product([None, *range(5)], [None, *range(7)]):
        available = slots - int(r5 is not None) - int(r7 is not None)
        row = [q for q in points if safe(q,5,r5) and safe(q,7,r7)]
        capacities = {p: hit_maximum(row,p) for p in primes}
        regular = max([2, *(c for p,c in capacities.items() if p not in exceptions)])
        costs = [regular]*available + [capacities.get(p,2) for p in exceptions]
        worst = sum(sorted(costs,reverse=True)[:available])
        slack = len(row)-worst
        assert slack > 0, (r5,r7,available,len(row),costs)
        key = (r5 is not None, r7 is not None)
        bounds[key] = min(bounds.get(key,slack), slack)
    return bounds


def main():
    four = [q for q in genuine_endpoints(1187) if q != 347]
    five = genuine_endpoints(8087)
    assert (len(four),max(four)) == (37,1187)
    assert (len(five),max(five)) == (99,8087)
    print("four-prime stock and minimum row reserves:", four, verify(four,4,()))
    print("five-prime stock and minimum row reserves:", five, verify(five,5,(11,13,17,19)))
    n = 347896
    assert n % 6 == 4
    assert all(any(not safe(q,p,n % p) for p in (5,7,11,13,19)) for q in four)
    print("five-prime obstruction for the smaller stock:", n, (5,7,11,13,19))


if __name__ == "__main__":
    main()
