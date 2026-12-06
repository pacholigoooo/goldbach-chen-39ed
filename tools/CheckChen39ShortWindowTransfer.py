"""Finite checks for moving right intervals, progression indices, and true witnesses."""

from collections import Counter
from math import gcd, lcm

from Chen39HigherPrimeCoverSearch import smallest_factors_and_omega


def check_cells():
    tested = 0
    for d in range(1, 33):
        for h in range(1, 12):
            for r in range(d):
                points = list(range(r, 701, d))
                for left in range(0, 43, 4):
                    for right in range(left+1, min(len(points), left+37), 3):
                        cells = {j//h for j in range(left, right)}
                        partial = {k for k in cells if k*h < left or (k+1)*h > right}
                        assert partial <= {left//h, (right-1)//h}
                        edge = sum(j//h in partial for j in range(left, right))
                        assert edge <= 2*h
                        assert all((points[j] % d, points[j]//d) == (r, j)
                                   for j in range(left, right))
                        tested += 1
    return tested


def check_reduced_frequencies():
    tested = 0
    for k in (5, 7, 11, 13, 15, 21, 33, 35):
        units = [a for a in range(k) if gcd(a, k) == 1]
        roots = [x for x in range(k) if x*(x+2) % k == 0]
        for d in (6, 30, 42, 55, 77, 110, 143, 210):
            if gcd(d, k) != 1:
                continue
            inverse = pow(d, -1, k)
            assert sorted(a*d % k for a in units) == units
            for delta in range(k):
                original = Counter(a*(delta+x-y) % k for a in units
                                   for x in roots for y in roots)
                compressed = Counter(b*inverse*(delta+x-y) % k for b in units
                                     for x in roots for y in roots)
                assert original == compressed
                tested += 1
    return tested


def check_weight_in_progressions():
    x, cut, z = 4096, 2, 11
    sp, om = smallest_factors_and_omega(2*x+8)
    denom = lcm(*(s for s in range(2, z+1) if sp[s] == s))

    def weight(m):
        return denom//sp[m] if sp[m] <= z else denom

    def true(m):
        return m >= 2 and sp[m] == m and om[m+2] <= 2

    def prime_test(m):
        return m >= 2 and m < (cut*sp[m])**2

    def passes(m):
        return prime_test(m) and (m+2 < (cut*sp[m+2])**3 or prime_test((m+2)//sp[m+2]))

    checks = nonzero = can_extract = 0
    lo, hi = 5*x//6+1, 7*x//8+1
    for n in range(x+x//2+1, 2*x+1):
        if n % 6 != 4:
            continue
        for d in (30, 42, 66, 210):
            right = range(lo+(n % 17), hi-(n % 19))
            by_row = {}
            for q in right:
                r, p = q % d, n-q
                if gcd(p*(p+2), d) != 1:
                    continue
                if not (passes(q) and passes(q+6)):
                    continue
                values = by_row.setdefault(r, [0, 0, 0])
                all_true = true(p) and true(q) and true(q+6)
                w = weight(p+2)*weight(q+2)*weight(q+8)
                if true(p) and min(sp[p], sp[p+2]) > z:
                    assert weight(p+2) == denom
                    values[0] += denom*weight(q+2)*weight(q+8)
                if all_true:
                    values[1] += w
                elif passes(p):
                    values[2] += w
            for left_mass, genuine, false in by_row.values():
                assert left_mass-false <= genuine
                nonzero += int(genuine > 0)
                can_extract += int(left_mass > false)
                checks += 1
    assert 0 < can_extract <= nonzero <= checks
    return checks, nonzero, can_extract


def check_actual_local_windows():
    x, length, cutoff = 65_536, 4096, 100
    sp, om = smallest_factors_and_omega(2*x+8)

    def chen(m):
        return m >= 2 and sp[m] == m and om[m+2] <= 2

    right = [q for q in range(2, cutoff+1) if chen(q) and chen(q+6)]
    first, stop = x+x//2+1, 2*x+1
    rows = []
    for b, chosen in ((4,17), (10,23), (16,17), (22,23), (28,17)):
        assert chosen in right
        prefix = [0]
        for n in range(first, stop):
            unique = n % 30 == b and chen(n-chosen) and all(
                q == chosen or not chen(n-q) for q in right)
            prefix.append(prefix[-1]+unique)
        worst = min(prefix[j+length]-prefix[j] for j in range(len(prefix)-length))
        assert worst > 0
        rows.append((b, chosen, worst))
    return rows


def check_marked_periods():
    checks = forced = 0
    for modulus in (30, 210, 330, 390, 2310):
        for tag in (2, 3, 5, 7, 11, 13, 17):
            period = lcm(modulus, tag)
            for n in range(150, 490, 7):
                residue, offset = n % modulus, n % tag
                first = next(x for x in range(period)
                             if x % modulus == residue and x % tag == offset)
                actual = [x for x in range(n - 75, n + 590)
                          if x % modulus == residue and x % tag == offset]
                predicted = list(range(n - 75 + (first - n + 75) % period, n + 590, period))
                assert actual == predicted
                if modulus % tag == 0:
                    assert period == modulus
                    forced += 1
                checks += 1
    # The competing endpoint 23 forces s | n - 23 + 2 in the following row.
    for tag in (11, 13, 17, 19, 23):
        modulus = 30 * tag
        row = next(r for r in range(4, modulus, 30) if r % tag == 21 % tag)
        assert gcd((row - 17) * (row - 15), modulus) == 1
        assert (row - 21) % tag == 0
        assert sum((n - 21) % tag == 0 for n in range(row, row + modulus * tag, modulus)) == tag
    return checks, forced


def check_translated_windows():
    checks = 0
    for x in range(10, 141):
        low = x + x//2
        for begin in (low, low + (2*x - low)//3):
            for length in {1, (2*x - begin)//2, 2*x - begin}:
                end = begin + length
                for right in range(5, end, 6):
                    room = end - right
                    usable = min(length, room//2)
                    assert begin <= room - usable + right <= room + right == end
                    assert room - usable >= (room + 1)//2
                    checks += 1
    return checks


def check_same_target_triples():
    scale = 16_384
    least, order = smallest_factors_and_omega(2*scale+8)

    def survives(t):
        return least[t] == t and least[t+2] > 5 and order[t+2] <= 2

    configurations = selected = 0
    best = None
    for n in range(24_586, 25_168, 6):
        stock = {q for q in range(11, (n+1)//2, 6) if survives(q) and survives(n-q)}
        for d in (1, 2, 5, 7, 11):
            for width in (73, 203):
                cells = {}
                for q in stock:
                    j, r = divmod((q-5)//6, d)
                    cells.setdefault((r, j//width), set()).add(j)
                digits = set()
                used = set()
                for (r, _), remaining in cells.items():
                    for j in sorted(remaining):
                        if j not in remaining:
                            continue
                        for h in range(1, (width-1)//2+1):
                            triple = (j, j+h, j+2*h)
                            if not all(entry in remaining for entry in triple):
                                continue
                            remaining.difference_update(triple)
                            rights = [6*(r+d*entry)+5 for entry in triple]
                            lefts = [n-q for q in rights]
                            step = 6*d*h
                            assert all(q in stock for q in rights)
                            assert rights[1]-rights[0] == rights[2]-rights[1] == step
                            assert lefts[0]-lefts[1] == lefts[1]-lefts[2] == step
                            six = set(rights + lefts)
                            assert len(six) == 6 and used.isdisjoint(six)
                            assert step % 5 == 0 or (n % 5 == 3 and step % 5 in (2, 3))
                            used.update(six)
                            digits.add(h)
                            selected += 1
                            break
                    assert all(2*b-a not in remaining for a in remaining for b in remaining if a < b)
                if d == 1 and (best is None or len(digits) > len(best[1])):
                    best = (n, sorted(digits))
                configurations += 1
    assert selected and best and best[1]
    return configurations, selected, best


def check_shifts_congruent_to_six():
    x = 8192
    least, order = smallest_factors_and_omega(2*x + 250)

    def chen(value):
        return value > 1 and least[value] == value and order[value+2] <= 2

    hard_pairs = easy_pairs = tested = 0
    for n in range(12_292, 13_000, 6):
        for step in range(6, 241, 30):
            roots = (0, -2, n, n+2, -step, -step-2)
            assert len(set(roots)) == 6
            count = 0
            for q in range(5*x//6 + (5 - 5*x//6) % 6, 7*x//8+1, 6):
                p, v = n - q, q + step
                if not (chen(p) and chen(q) and chen(v)):
                    continue
                if n % 30 == 16:
                    forced = [t for t in (q, v) if t % 5 == 3]
                    assert forced and all(least[(t+2)//5] == (t+2)//5 for t in forced)
                    hard_pairs += 1
                if n % 30 in (10, 22, 28) and q % 30 == 11 and least[v+2] > 5:
                    assert (p+q, p+v, v % 30) == (n, n+step, 17)
                    count += 1
            easy_pairs += count
            tested += 1
    assert min(easy_pairs, hard_pairs) > 0
    return tested, easy_pairs, hard_pairs


if __name__ == "__main__":
    print("physical cells and moving intervals:", check_cells())
    print("reduced denominators and target differences:", check_reduced_frequencies())
    print("weighted rows, true rows, strict extraction:", check_weight_in_progressions())
    print("target class, chosen right, minimum unique hits per length-4096 window:",
          check_actual_local_windows())
    print("tag progressions and forced-tag rows:", check_marked_periods())
    print("translated windows including right endpoints inside the target segment:",
          check_translated_windows())
    print("true six-point packings: configurations, selected triples, example shifts / 6:",
          check_same_target_triples())
    print("offsets congruent to six: target/offset checks, easy-row pairs, hard affine pairs:",
          check_shifts_congruent_to_six())
