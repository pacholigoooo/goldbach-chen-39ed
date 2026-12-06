"""Measure the two sides of the local parity criterion on genuine Chen representations."""

from hashlib import sha256
from math import isqrt, prod

from CheckChen39RightStockWheel import TARGET_CLASS, WHEEL, physical_stock, prime_or_semiprime, primes_through
from CheckChen39WheelParity import vertex


def genuine_prime(n, primes):
    if n < 2 or (n > 2 and pow(2, n-1, n) != 1):
        return False
    for p in primes:
        if p*p > n:
            return True
        if n % p == 0:
            return False
    # If every prime through isqrt(2X) was tried, no divisor remains.
    return True


def factor_count(n, primes):
    count = 0
    for p in primes:
        if p*p > n:
            break
        while n % p == 0:
            count += 1
            n //= p
    return count + int(n > 1)


def check(x=10**11, wanted=5):
    ps = (13,17,19,23)
    qwheel = prod(ps)
    period = WHEEL*qwheel
    residue = (TARGET_CLASS + WHEEL*((1-TARGET_CLASS)*pow(WHEEL,-1,qwheel) % qwheel)) % period
    lo, hi = x + x//2, 2*x
    first = lo+1+(residue-lo-1) % period
    targets = list(range(first, hi+1, period))
    assert targets and all(n % WHEEL == TARGET_CLASS and n % qwheel == 1 for n in targets)
    rights = physical_stock(x)
    minus, plus = [], []
    zero = 0
    for q in rights:
        c = sum(q % p == 1 for p in ps)
        mask = sum(1 << i for i,p in enumerate(ps) if q % p == 3)
        h = (-1)**c*vertex(mask)
        assert h in (-1, 0, 1)
        if h == 0:
            zero += 1
        (minus if h == -1 or (h == 0 and zero % 2) else plus).append(q)
    assert all(any(q % p == 1 for p in ps) or sum(q % p == 3 for p in ps) >= 2 for q in minus)
    assert min(targets)-max(rights) > max(ps)**2
    primes = primes_through(isqrt(2*x+8))
    distinct = set()
    digest = sha256()
    least = wanted
    for n in targets:
        found = []
        for q in plus:
            left = n-q
            if pow(2, left-1, left) != 1 or not prime_or_semiprime(left+2, primes):
                continue
            if genuine_prime(left, primes):
                assert factor_count(left, primes) == 1 and factor_count(left+2, primes) <= 2
                found.append(q)
                distinct.add(q)
                digest.update(f"{n},{q}\n".encode())
                if len(found) == wanted:
                    break
        least = min(least, len(found))
    for q in distinct:
        assert all(genuine_prime(t, primes) for t in (q, q+6, (q+8)//5))
        assert prime_or_semiprime(q+2, primes)
        assert [factor_count(t, primes) for t in (q,q+6)] == [1,1]
        assert max(factor_count(q+2, primes),factor_count(q+8, primes)) <= 2
    assert least == wanted
    return period, residue, first, targets[-1], len(targets), len(minus), len(plus), least, len(distinct), digest.hexdigest()


if __name__ == "__main__":
    print("period, row, first/last n, target count, minus/plus, witnesses per n, distinct q, digest")
    print(check(), flush=True)
