"""Exact mod-1050 spectra of true right runs, using a finite necessary wheel."""

from math import gcd
from pathlib import Path

from FourClusterAnchors import factors
from ShortRightClusters import build_bank, primes_to


WHEEL = 1050
RIGHT_ROWS = range(5, WHEEL, 6)
TARGET_ROWS = tuple(range(4, WHEEL, 6))


def generic_row(residue, run):
    for i in range(run + 1):
        center = residue + 6 * i
        companion = center + 2
        if gcd(center, 35) > 1 or companion % 25 == 0 or companion % 35 == 0:
            return False
    return True


def trial_run(q, run):
    for i in range(run + 1):
        center = q + 6 * i
        if factors(center) != [center] or len(factors(center + 2)) not in (1, 2):
            return False
    return True


def minimum_cover(masks, all_rows, pinned=None):
    """Exact fixed-depth search; every completion covers the chosen uncovered row."""
    by_row = [[i for i, (_, mask) in enumerate(masks) if (mask >> j) & 1]
              for j in range(len(TARGET_ROWS))]

    def search(uncovered, slots, indices):
        if not uncovered:
            return []
        if not slots:
            return None
        possible = {i: (masks[i][1] & uncovered).bit_count() for i in indices}
        highest = sorted(possible.values(), reverse=True)[:slots]
        if sum(highest) < uncovered.bit_count():
            return None
        row = min((j for j in range(len(TARGET_ROWS)) if (uncovered >> j) & 1),
                  key=lambda j: sum(i in possible for i in by_row[j]))
        choices = sorted((i for i in by_row[row] if i in possible),
                         key=lambda i: -possible[i])
        remaining = set(indices)
        for i in choices:
            remaining.remove(i)
            result = search(uncovered & ~masks[i][1], slots - 1, remaining)
            if result is not None:
                return [masks[i][0], *result]
        return None

    available = set(range(len(masks)))
    needed = all_rows
    fixed = []
    if pinned is not None:
        i = next(i for i, (a, _) in enumerate(masks) if a == pinned)
        available.remove(i)
        needed &= ~masks[i][1]
        fixed = [pinned]
    for count in range(len(available) + 1):
        result = search(needed, count, available)
        if result is not None:
            return fixed + result
    raise AssertionError("these left translations do not cover all rows")


def main():
    top = 300_000
    rough_left = [a for a in RIGHT_ROWS if gcd(a * (a + 2), WHEEL) == 1]
    large_left = {a for a in RIGHT_ROWS if generic_row(a, 0)}
    finite_left = {q for q in range(5, 36, 6) if trial_run(q, 0)}
    true_left = large_left | finite_left
    checked_left = {p % WHEEL for p in range(5, top + 1, 6) if trial_run(p, 0)}
    assert checked_left == true_left
    assert {p % WHEEL for p in range(41, top + 1, 6) if trial_run(p, 0)} == large_left
    small_left = {a for a in TARGET_ROWS if a % 5 == 4 and a % 7 in (0, 5, 6)} | {10, 16}
    reached_by_three = {}
    bound = 8_000_000
    primes = primes_to(bound + 5)
    for n in range(10, bound + 1, 6):
        r = (n - 1) // 3
        if all(primes[x // 2] for x in (n - 3, n + 3, r, r + 2)):
            reached_by_three.setdefault(n % WHEEL, n)
    assert set(reached_by_three) == small_left
    assert all(trial_run(n - 3, 1) for n in reached_by_three.values())
    assert all(n in (10, 16) or n % 90 == 34 for n in reached_by_three.values())
    print("three_left_rows", len(small_left), "first", sorted(reached_by_three.items()))
    for run in range(1, 6):
        generic = {a for a in RIGHT_ROWS if generic_row(a, run)}
        exceptional = {q for q in range(5, 36, 6) if trial_run(q, run)}
        predicted = generic | {q % WHEEL for q in exceptional}
        bank = build_bank(top, 5, [6 * j for j in range(run)])
        if run in (2, 3):
            name = "pair-starts.txt" if run == 2 else "triple-starts-200m.txt"
            extra = Path(__file__).with_name(name).read_text(encoding="ascii")
            bank = sorted(set(bank) | {int(q) for q in extra.split()})
        first = {}
        for q in bank:
            first.setdefault(q % WHEEL, q)
        missing = sorted(predicted - first.keys())
        assert not set(first) - predicted
        if missing:
            raise AssertionError(f"increase search for run {run}: {missing}")
        assert all(trial_run(q, run) for q in first.values())
        members = {((a + 6 * j) % WHEEL) for a in predicted for j in range(run)}
        max_first = max(first.values(), default=0)
        print("run", run, "generic", len(generic), "extra", sorted(predicted - generic),
              "starts", len(predicted), "members", len(members), "max_first", max_first)
        print("first_by_residue", sorted(first.items()))
        asymptotic_rows = {(a + q) % WHEEL for a in rough_left for q in predicted}
        any_rows = {(a + q) % WHEEL for a in true_left for q in predicted}
        small_pairs = {(a + q) % WHEEL for a in finite_left for q in exceptional}
        both_bounded = small_pairs - {(a + q) % WHEEL for a in large_left for q in predicted}
        both_bounded -= {(a + q) % WHEEL for a in true_left for q in generic}
        print("rough_left_lower_rows", len(asymptotic_rows), "finite_possible_rows", len(any_rows),
              "both_bounded_rows", sorted(both_bounded))
        if run in (3, 4):
            print("rows_outside_rough_left_lower", sorted(set(TARGET_ROWS) - asymptotic_rows))
            print("structurally_impossible_rows", sorted(set(TARGET_ROWS) - any_rows))
        if run == 1:
            assert {q % WHEEL for q in bank if q > 35} == generic
            masks = [(a, sum(1 << (((a + q) % WHEEL - 4) // 6) for q in predicted))
                     for a in rough_left]
            cover = minimum_cover(masks, (1 << len(TARGET_ROWS)) - 1)
            covered = {((a + q) % WHEEL) for a in cover for q in predicted}
            assert covered == set(TARGET_ROWS)
            print("least_rough_left_rows_to_cover_all", len(cover), sorted(cover))
            unrestricted = [(a, sum(1 << (((a + q) % WHEEL - 4) // 6) for q in predicted))
                            for a in RIGHT_ROWS]
            cover_any = minimum_cover(unrestricted, (1 << len(TARGET_ROWS)) - 1, pinned=5)
            print("least_arbitrary_translations_to_cover_all", len(cover_any), sorted(cover_any))
            valid = [(a, mask) for a, mask in unrestricted if a in large_left]
            cover_valid = minimum_cover(valid, (1 << len(TARGET_ROWS)) - 1)
            print("least_large_local_left_rows_to_cover_all", len(cover_valid), sorted(cover_valid))
            exact = [(a, mask) for a, mask in unrestricted if a in true_left]
            exact.append((3, sum(1 << ((n - 4) // 6) for n in small_left)))
            cover_true = minimum_cover(exact, (1 << len(TARGET_ROWS)) - 1)
            print("least_true_left_classes_including_three", len(cover_true), sorted(cover_true))
            for label, choices in (("large_left", large_left), ("rough_left", rough_left)):
                large_right_masks = [(a, sum(1 << (((a + q) % WHEEL - 4) // 6) for q in generic))
                                     for a in sorted(choices)]
                cover_large = minimum_cover(large_right_masks, (1 << len(TARGET_ROWS)) - 1)
                print("large_right_cover", label, len(cover_large), sorted(cover_large))
                masks_right = [(q, sum(1 << (((a + q) % WHEEL - 4) // 6) for a in choices))
                               for q in sorted(generic)]
                right_cover = minimum_cover(masks_right, (1 << len(TARGET_ROWS)) - 1)
                print("fewest_right_rows", label, len(right_cover), sorted(right_cover))


if __name__ == "__main__":
    main()
