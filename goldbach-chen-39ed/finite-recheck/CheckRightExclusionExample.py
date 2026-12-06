"""Verify a whole target progression and all eight attained small-right patterns."""

from math import gcd

from CheckLocalBanks import factors, prove_prime
from ShortRightClusters import build_bank


FIRST = 308_112_282_466
MODULUS = 370_763_188_950
ANCHORS = (17, 227, 647)
RESIDUES = ((17, 13), (29, 10), (11, 10), (19, 5), (149, 83), (23, 4))
K_BY_MASK = (40459, 40495, 40458, 40738, 40462, 40925, 41847, 48394)
X = 10**16


def certified_order(n):
    f = factors(n)
    for p in f:
        prove_prime(p)
    return sum(f.values())


def main():
    a, modulus = 16, 1050
    for p, r in RESIDUES:
        prove_prime(p)
        a += modulus * ((r-a) * pow(modulus, -1, p) % p)
        modulus *= p
    assert (a, modulus) == (FIRST, MODULUS)
    assert FIRST-1500 > max(factors(MODULUS))**2
    rights = build_bank(1500, 5, [0])
    independent = [q for q in range(5,1501,6) if certified_order(q) == 1 and
                   certified_order(q+6) == 1 and certified_order(q+2) <= 2 and certified_order(q+8) <= 2]
    assert independent == rights
    locally_live = []
    for q in rights:
        if gcd(FIRST-q, MODULUS) == 1 and certified_order(gcd(FIRST-q+2, MODULUS)) <= 1:
            locally_live.append(q)
    assert tuple(locally_live) == ANCHORS
    assert all(gcd((FIRST-x)*(FIRST-x+2), MODULUS) == 1 for x in ANCHORS)
    print("true_rights_through_1500", len(rights), "locally_live", locally_live)
    for mask, k in enumerate(K_BY_MASK):
        n = FIRST + MODULUS * k
        assert X+X//2 < n <= 2*X and n % 1050 == 16
        actual = []
        for x in ANCHORS:
            if certified_order(n-x) == 1 and certified_order(n-x+2) <= 2:
                actual.append(x)
        assert actual == [x for i, x in enumerate(ANCHORS) if mask & (1 << i)]
        print(mask, n, actual)
    print("certified_distinct_primes", prove_prime.cache_info().currsize)


if __name__ == "__main__":
    main()
