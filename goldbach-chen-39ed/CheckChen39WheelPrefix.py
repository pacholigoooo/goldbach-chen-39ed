"""Certify a lower compatible count on a large wheel using one-prime losses above a prefix."""

from itertools import product
from math import gcd, prod

from CheckChen39RightStockWheel import LOCAL, crt_projection, physical_stock, primes_through


def hit_tables(rights, primes):
    tables = {}
    for p in primes:
        one = [0]*p
        for i, q in enumerate(rights):
            one[q % p] |= 1 << i
        tables[p] = [one[b] | one[(b+2) % p] for b in range(p)]
    return tables


def prefix_bounds(rights, primes, fixed_count):
    base, tail = primes[:fixed_count], primes[fixed_count:]
    hits = hit_tables(rights, primes)
    full = (1 << len(rights))-1
    low_bound = {p: len(rights)+1 for p in primes[fixed_count-1:]}
    minimizing = {}
    for prefix in product(*(range(p) for p in base)):
        kept = full
        for p,b in zip(base, prefix):
            kept &= ~hits[p][b]
        lower = kept.bit_count()
        sketch = list(prefix)
        if lower < low_bound[base[-1]]:
            low_bound[base[-1]], minimizing[base[-1]] = lower, tuple(sketch)
        for p in tail:
            losses = [(kept & hit).bit_count() for hit in hits[p]]
            cost = max(losses)
            sketch.append(losses.index(cost))
            lower -= cost
            if lower < low_bound[p]:
                low_bound[p], minimizing[p] = lower, tuple(sketch)
    report = {}
    for p, lower in low_bound.items():
        digits = minimizing[p]
        period = prod(primes[:len(digits)])
        b = sum(a*(period//s)*pow(period//s,-1,s) for s,a in zip(primes,digits)) % period
        realized = sum(gcd((b-q)*(b+2-q),period)==1 for q in rights)
        assert realized >= lower
        report[p] = (max(0,lower),realized,period,b)
    if base == list(LOCAL):
        assert report[base[-1]][0] == min(crt_projection([(q,) for q in rights],0))
    return report


if __name__ == "__main__":
    primes = [p for p in primes_through(113) if p>7]
    for x in (10**8,10**9,10**10,10**11):
        rights = physical_stock(x)
        result = prefix_bounds(rights,primes,3)
        print(x,len(rights), "three-prime prefix",
              [(p,vals[0],vals[1]) for p,vals in result.items() if vals[0]>0],flush=True)
    result = prefix_bounds(rights,primes,4)
    print(x, len(rights), "four-prime prefix",
          [(p,vals[0],vals[1]) for p,vals in result.items() if vals[0]>0],flush=True)
    print("Last positive certificate (lower, attained test count, modulus, test target):",
          max((p,vals) for p,vals in result.items() if vals[0]>0),flush=True)
