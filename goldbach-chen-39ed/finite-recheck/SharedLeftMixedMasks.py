"""Count surviving target rows after prescribed left and right classes are removed."""

from itertools import combinations

from SharedLeftRowSpectrum import RIGHT_ROWS, TARGET_ROWS, WHEEL, generic_row


def mask(c, other):
    return sum(1 << (((c + r) % WHEEL - 4) // 6) for r in other)


def masks_for(groups, width):
    if not width:
        return [(0, ())]
    all_masks = []
    for choices in combinations(groups, width):
        union = 0
        for _, group in choices:
            union |= group
        all_masks.append((union, tuple(c for c, _ in choices)))
    return all_masks


def main():
    left = [a for a in RIGHT_ROWS if generic_row(a, 0)]
    right = [a for a in RIGHT_ROWS if generic_row(a, 1)]
    left_groups = [(a, mask(a, right)) for a in left]
    right_groups = [(a, mask(a, left)) for a in right]
    budgets = [(a, b) for a in range(4) for b in range(4) if a + b <= 4]
    for a, b in budgets:
        left_masks = masks_for(left_groups, a)
        right_masks = masks_for(right_groups, b)
        largest = -1
        witness = None
        for m, first in left_masks:
            for n, second in right_masks:
                size = (m | n).bit_count()
                if size > largest:
                    largest = size
                    witness = (first, second)
        print("left", a, "right", b, "remaining_at_least", len(TARGET_ROWS) - largest,
              "sharp_at", witness)


if __name__ == "__main__":
    main()
