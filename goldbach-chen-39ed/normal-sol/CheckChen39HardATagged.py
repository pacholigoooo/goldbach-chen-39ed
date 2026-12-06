"""Find and certify an actual A-row with both switched companion tags."""

import json
from heapq import merge
from itertools import product
from math import gcd, isqrt, prod

from VerifyChen39FullPrefix import factors, prime_table


X = 100_000_000
PRIMES = prime_table(isqrt(2 * X + 10))


def marked_semiprime(fs):
    if len(fs) != 2 or fs[0] == fs[1]:
        return False
    r = fs[0]
    return r > 7 and X**47 < r**500 < X**151


def find_witness():
    lo, hi = 5 * X // 6 + 1, 7 * X // 8 - 8
    rows = [range(lo + (a - lo) % 1050, hi + 1, 1050) for a in (347, 647)]
    for q in merge(*rows):
        u, w = (q + 8) // 5, q + 6
        fq, fv = factors(q, PRIMES), factors(q + 2, PRIMES)
        fu, fw = factors(u, PRIMES), factors(w, PRIMES)
        if len(fq) != 1 or not marked_semiprime(fv) or len(fu) != 3 or len(fw) != 3:
            continue
        right_fs = [*fq, *fv, *fu, *fw, 5]
        if len(set(right_fs)) != len(right_fs) or min(fu + fw) <= 7:
            continue
        r = fv[0]
        negative_divisor = fu[-1]
        if negative_divisor**25 >= u**12 or r * negative_divisor**2 <= X:
            continue
        labels = [(d, e) for d, e in product(fu, fw)
                  if d**3 < u and e**3 < w and (d * e)**2 < X < r * (d * e)**2]
        if not labels:
            continue
        first_p = (3 * X) // 2 + 1 - q
        first_p += (29 - first_p) % 30
        for p in range(first_p, 2 * X - q + 1, 30):
            n = p + q
            if q % 1050 != (647 if n % 7 in (2, 4) else 347):
                continue
            fp, fs = factors(p, PRIMES), factors(p + 2, PRIMES)
            if len(fp) != 1 or not marked_semiprime(fs):
                continue
            all_fs = right_fs + fp + fs
            if len(set(all_fs)) != len(all_fs):
                continue
            ell = fs[0]
            if ell * negative_divisor**2 <= X:
                continue
            for d, e in labels:
                if X < ell * (d * e)**2:
                    return dict(X=X, n=n, p=p, q=q, u=u, w=w, r=r, ell=ell, d=d, e=e)
    raise RuntimeError("No witness found in the checked window")


def audit(row):
    x, n, p, q, u, w, r, ell, d, e = (
        row[key] for key in ("X", "n", "p", "q", "u", "w", "r", "ell", "d", "e")
    )
    assert x == X and 3 * X // 2 < n <= 2 * X and n % 30 == 16 and p + q == n
    assert 5 * x < 6 * q and 8 * (q + 8) <= 7 * x
    assert q % 1050 == (647 if n % 7 in (2, 4) else 347)
    assert 5 * u == q + 8 and w == q + 6 == 5 * u - 2
    fp, fq, fv, fs, fu, fw = [factors(m, PRIMES) for m in (p, q, q + 2, p + 2, u, w)]
    assert len(fp) == len(fq) == 1 and marked_semiprime(fv) and marked_semiprime(fs)
    assert r == fv[0] and ell == fs[0]
    assert len(fu) == len(fw) == 3 and d in fu and e in fw
    assert len(set(fp + fq + fv + fs + fu + fw + [5])) == 13
    assert prod(fp + fq + fv + fs + fu + fw + [5]) == p * (p + 2) * q * (q + 2) * w * (q + 8)
    assert gcd(r * ell, 1050 * u * w) == 1
    z = d * e
    assert d**3 < u and e**3 < w and z**2 < x < min(r, ell) * z**2
    assert r * (ell * z)**2 > x and ell * (r * z)**2 > x
    negative_divisor = fu[-1]
    assert negative_divisor**25 < u**12
    assert x < min(r, ell) * negative_divisor**2
    assert max(z, negative_divisor)**4 * x < (u * w)**2
    return dict(row, factorizations={"p_plus_2": fs, "q_plus_2": fv, "u": fu, "w": fw},
                untagged_modulus=z, right_cofactor_modulus=ell * z, left_cofactor_modulus=r * z,
                right_single_tag_barrier=r * z**2, left_single_tag_barrier=ell * z**2,
                full_tagged_modulus=r * ell * z, negative_half_divisor=negative_divisor,
                negative_right_single_tag_barrier=r * negative_divisor**2,
                negative_left_single_tag_barrier=ell * negative_divisor**2)


if __name__ == "__main__":
    print(json.dumps(audit(find_witness()), ensure_ascii=False))
