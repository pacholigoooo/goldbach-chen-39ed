"""Four small libraries for the admissible 38-position theorem on each row modulo 210."""
from math import gcd, prod
from check_38_shifts import factors


def first_rights(residue, count=38):
    primes = [p for p in range(11, 2 * count + 1) if factors(p) == [p]]
    wheel = prod(primes)
    rights = []
    for q in range(residue, 12_000_001, 1050):
        if gcd(q - 2, wheel) > 1:
            continue
        if factors(q) == [q] and factors(q + 6) == [q + 6]:
            if len(factors(q + 2)) <= 2 and len(factors(q + 8)) <= 2:
                rights.append(q)
                if len(rights) == count:
                    break
    assert len(rights) == count
    assert all(all(q % p and (q - 2) % p for q in rights) for p in primes)
    return rights


if __name__ == "__main__":
    families = {c: first_rights(c) for c in (347, 353, 647, 653)}
    for c, pool in families.items():
        print(c, len(pool), pool[0], pool[-1])
    rows = {b: [c for c in families if gcd((b-c)*(b-c+2), 210) == 1]
            for b in range(4, 210, 6)}
    assert len(rows) == 35 and all(rows.values())
    print("covered rows modulo 210", len(rows))
    print("multiplicity", [sum(len(g) == m for g in rows.values()) for m in range(1, 5)])

