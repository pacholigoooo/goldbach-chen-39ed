"""Directly check the two genuine four-center patterns and every target class."""

from math import gcd


def factors(n):
    out = []
    d = 2
    while d * d <= n:
        while not n % d:
            out.append(d)
            n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def main():
    starts = (122021, 278801)
    for y in starts:
        for i in range(4):
            q = y + 6 * i
            center, buddy = factors(q), factors(q + 2)
            assert center == [q] and 1 <= len(buddy) <= 2
            print(q, "prime;", q + 2, "=", "*".join(map(str, buddy)))
    candidates = [y + 6 * j for y in starts for j in (0, 1)]
    hits = {q: 0 for q in candidates}
    dual = 0
    for b in range(4, 1050, 6):
        found = [x for x in candidates if gcd((b - x) * (b - x + 2), 1050) == 1]
        assert found
        for x in found:
            hits[x] += 1
        dual += bool(set(found) & set(starts)) and bool(set(found) - set(starts))
    print("compatible_rows", hits)
    print("rows_supporting_both_directions", dual)


if __name__ == "__main__":
    main()
