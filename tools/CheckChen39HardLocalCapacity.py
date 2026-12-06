"""Check the exact residue classification against actual frozen representations."""

from collections import Counter
from math import gcd

from Chen39HigherPrimeCoverSearch import smallest_factors_and_omega


def check(scale=24_000):
    moduli = (30, 150, 210, 330, 1470, 2310, 10_830)
    smallest, omega = smallest_factors_and_omega(max(2*scale+8, max(moduli)))

    def prime(v):
        return v >= 2 and smallest[v] == v

    def chen(v):
        return prime(v) and omega[v+2] <= 2

    rights = [q for q in range(2, 2*scale+1) if chen(q) and chen(q+6)]
    first = scale + scale//2 + 1
    lo = first + (16-first) % 30
    counts = Counter()
    for modulus in moduli:
        factors = [v for v in range(2, modulus+1) if modulus % v == 0 and prime(v)]
        exceptional = set(factors)
        exceptional.update(a*b-2 for a in factors for b in factors if modulus % (a*b) == 0)
        assert len(exceptional) <= len(factors) + len(factors)**2
        for n in range(lo, 2*scale+1, 30):
            row = n % modulus
            for q in rights:
                if q > n:
                    break
                p = n - q
                if not chen(p):
                    continue
                if min(p, q) <= 5:
                    assert p == 5 or q == 5
                    counts["small"] += 1
                    continue
                assert q % 30 in (17, 23)
                branch = "A" if q % 30 == 17 else "B"
                companion = q + (8 if branch == "A" else 2)
                assert companion % 5 == 0 and prime(companion//5)
                c = (row - q) % modulus
                assert p % modulus == c
                g = gcd(c+2, modulus)
                if gcd(c, modulus) > 1 or omega[g] >= 2:
                    assert p in exceptional and p <= modulus
                    if omega[g] >= 2:
                        assert p+2 == g and modulus % (p+2) == 0
                        if g == smallest[g]**2:
                            counts["square"] += 1
                    counts["exceptional"] += 1
                elif g == 1:
                    assert branch == "A"
                    counts["A0"] += 1
                else:
                    assert prime(g) and (p+2 == g or prime((p+2)//g))
                    assert branch == "A" or g == 5
                    counts[branch+"1"] += 1
    assert all(counts[key] > 0 for key in ("small", "exceptional", "square", "A0", "A1", "B1"))
    return counts


if __name__ == "__main__":
    print(dict(sorted(check().items())))
