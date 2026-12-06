"""Compare direct norm enumeration with residue-first enumeration for the fourth moment."""
from collections import Counter
from math import gcd, isqrt, prod

from CheckChen39SharedCurveOrder import factors, is_chen


def direct_rows(start, stop, r, s):
    b = (r * s) ** 2
    answer = set()
    for q in range(start, stop + 1):
        if q % r or (q + 6) % s or q % 6 != 5 or gcd(q * (q + 6), 5) != 1:
            continue
        ymax = isqrt(4 * b * b // (4 * q - 1))
        for y in range(1, ymax + 1):
            if gcd(y, r * s) != 1:
                continue
            square = 4 * b * b - (4 * q - 1) * y * y
            v = isqrt(square)
            if v * v == square and (v - y) % 2 == 0:
                answer.add((q, y, v))
    return answer


def residue_rows(start, stop, r, s):
    b = (r * s) ** 2
    ymax = isqrt(4 * b * b // (4 * start - 1))
    answer = set()
    for y in range(1, ymax + 1):
        if gcd(y, r * s) != 1:
            continue
        low_square = max(0, 4 * b * b - (4 * stop - 1) * y * y)
        high_square = 4 * b * b - (4 * start - 1) * y * y
        low = 0 if low_square == 0 else isqrt(low_square - 1) + 1
        high = isqrt(high_square)
        for vr in (y % r, (-y) % r):
            for vs in ((5 * y) % s, (-5 * y) % s):
                residue = vr + r * ((vs - vr) * pow(r, -1, s) % s)
                first = low + (residue - low) % (r * s)
                for v in range(first, high + 1, r * s):
                    if (v - y) % 2:
                        continue
                    numerator = 4 * b * b - v * v + y * y
                    q, rem = divmod(numerator, 4 * y * y)
                    if rem == 0 and q % 6 == 5 and gcd(q * (q + 6), 5) == 1:
                        answer.add((q, y, v))
    return answer


def squarefree_part(n):
    return prod(p for p, m in Counter(factors(n)).items() if m % 2)


def verify_descent(q, y, v, r, s):
    t = r * s
    d = 4 * q - 1
    core = squarefree_part(d)
    conductor = isqrt(d // core)
    assert core * conductor**2 == d and core > 1
    large_prime = max(factors(core))
    minus, plus = 2 * t**2 - v, 2 * t**2 + v
    assert gcd(minus, plus) in (1, 2, 4)
    selected = minus if minus % large_prime else plus
    assert selected % large_prime
    e = squarefree_part(selected)
    u = isqrt(selected // e)
    assert e * u**2 == selected and e * conductor**2 * large_prime <= 2 * d
    z, rem = divmod(conductor * y, u)
    assert rem == 0 and gcd(z, t) == 1
    assert e**2 * u**2 + core * z**2 == 4 * e * t**2
    assert gcd(e, z) in (1, 2)
    assert (e * conductor * u) % r in (z % r, -z % r)
    assert (e * conductor * u) % s in (5 * z % s, -5 * z % s)
    return conductor, e, z


def main():
    start, stop = 30000, 60000
    total = 0
    q_values = set()
    nonfundamental = 0
    for r in (7, 11, 13, 17, 19):
        for s in (7, 11, 13, 17, 19):
            if r == s:
                continue
            direct = direct_rows(start, stop, r, s)
            assert direct == residue_rows(start, stop, r, s)
            for q, y, v in direct:
                conductor, _, _ = verify_descent(q, y, v, r, s)
                nonfundamental += conductor > 1
            total += len(direct)
            q_values.update(q for q, _, _ in direct)
    assert total > 0
    print("two enumerations agree:", (start, stop), "solutions", total, "distinct q", len(q_values))
    print("first q:", sorted(q_values)[:12])
    print("descent verified, nonfundamental cases:", nonfundamental)
    q_nf, r_nf, s_nf = 27167, 7, 29
    local_nf = direct_rows(q_nf, q_nf, r_nf, s_nf)
    assert local_nf == residue_rows(q_nf, q_nf, r_nf, s_nf)
    assert (q_nf, 237, 26249) in local_nf
    assert verify_descent(q_nf, 237, 26249, r_nf, s_nf) == (13, 1, 13)
    print("nonfundamental q=27167, conductor=13, e=1, z=13")

    q, p, r, s = 189344753, 189368213, 13, 17
    direct = direct_rows(q, q, r, s)
    assert direct == residue_rows(q, q, r, s)
    assert (q, 3, 52205) in direct
    print("actual descent (conductor, e, z):", verify_descent(q, 3, 52205, r, s))
    assert (p + q) % 1050 == 16 and is_chen(p)
    assert factors(q) == [13, 14564981] and factors(q + 6) == [17, 11137927]
    assert factors(q + 2) == [5, 37868951] and factors(q + 8) == [q + 8]
    print("actual hard target", p + q, "primitive norm solutions", sorted(direct))


if __name__ == "__main__":
    main()
