"""Build disjoint translates by true Chen primes in the original window at X=10^8."""

from bisect import bisect_left

import numpy as np

from check_chen_window import chen_table
from check_segmented_39 import trial_chen


def common_left_example():
    scale = 100_000_000
    cutoff = 2_000_000
    low, high = scale + scale // 2, 2 * scale
    chen = chen_table(cutoff + 6)
    right = [q for q in range(17, cutoff + 1, 30) if chen[q] and chen[q + 6]]
    if not all(trial_chen(q) and trial_chen(q + 6) for q in right):
        raise ArithmeticError("right endpoint failed trial division")

    # Every positive difference is a multiple of the row step.
    gaps = sorted({(q - t) // 30 for i, q in enumerate(right) for t in right[:i]})
    offsets = np.array(gaps, dtype=np.int32)
    first_allowed = low + 1 - min(right)
    first = first_allowed + (29 - first_allowed) % 30
    length = (high - max(right) - first) // 30 + 1
    forbidden = np.zeros(length, dtype=np.bool_)
    left = []
    for index in range(length):
        if forbidden[index]:
            continue
        p = first + 30 * index
        if trial_chen(p):
            left.append(p)
            end = bisect_left(gaps, length - index)
            forbidden[index + offsets[:end]] = True

    targets = {p + q for p in left for q in right}
    if len(targets) != len(left) * len(right):
        raise ArithmeticError("two translates share a target")
    if any(n % 30 != 16 or not low < n <= high for n in targets):
        raise ArithmeticError("a target fell outside the original row or window")
    return dict(left=len(left), right=len(right), positive_differences=len(gaps),
                distinct_targets=len(targets), first_target=min(targets), last_target=max(targets))


if __name__ == "__main__":
    print(common_left_example())

