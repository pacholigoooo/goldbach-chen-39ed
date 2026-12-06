"""Verify four supplied points in one physical fibre. No witness search."""
from math import isqrt, prod


X = 10**10
N = 17_005_137_466
# s, q, factor lists of t,u,v and p+2.
ROWS = (
    (541, 8_407_215_197, ((8_407_215_203,), (1_681_443_041,), (15_540_139,)),
     (787, 10_924_933)),
    (541, 8_400_966_647, ((17, 3347, 147647), (73, 461, 49927), (103, 107, 1409)),
     (8_604_170_821,)),
    (557, 8_512_969_097, ((8_512_969_103,), (1_702_593_821,), (15_283_607,)),
     (8_492_168_371,)),
    (557, 8_360_908_097, ((31, 12487, 21599), (11, 19, 8000869), (53, 71, 3989)),
     (103, 83_924_557)),
)


def prime(n):
    return n >= 2 and (n == 2 or n % 2 == 1 and
                       all(n % d for d in range(3, isqrt(n)+1, 2)))


def main():
    assert X+X//2 < N <= 2*X and N%1050 == 16
    for s,q,factors,left in ROWS:
        p = N-q
        assert 5*X//6 < q <= 7*X//8 and q%1050 == 647
        assert (q+8)%5 == 0 and (q+2)%s == 0 and (q+2)%(s*s)
        values = (q+6, (q+8)//5, (q+2)//s)
        assert tuple(map(prod,factors)) == values and prod(left) == p+2
        all_primes = (q,s,5,p) + left + sum(factors, ())
        assert all(map(prime,all_primes)) and len(set(all_primes))==len(all_primes)
        assert all(min(fs)**250 > X**19 for fs in factors)
        assert tuple(v%3 for v in values) == (2,2,s%3)
        assert len(left)<=2
        # log(10)<2.303 gives log(X)<23.03, and log(10)>2.
        assert 2303**2 < s*100**2 and 20**3>s
        assert s**10000>X
        print(N,s,q,p,tuple(map(len,factors)),values,left)


if __name__ == "__main__":
    main()
