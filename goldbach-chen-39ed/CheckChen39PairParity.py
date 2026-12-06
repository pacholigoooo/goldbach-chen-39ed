"""Certify true gap-six witnesses using ordinary pair-count parities on a disjoint window."""

import numpy as np

from CheckChen39SharedLeft import chen_table


def bitset(bits):
    return int.from_bytes(np.packbits(bits, bitorder="little").tobytes(), "little")


def bit_indices(mask):
    while mask:
        lowest = mask & -mask
        yield lowest.bit_length() - 1
        mask ^= lowest


def insert(pivots, mask, parity):
    """Add a binary equation. Return False exactly for a contradiction."""
    while mask:
        pivot = mask.bit_length() - 1
        if pivot not in pivots:
            pivots[pivot] = (mask, parity)
            return True
        earlier, observed = pivots[pivot]
        mask ^= earlier
        parity ^= observed
    return parity == 0


def parameterize(pivots, dimension):
    """Express every coordinate as a constant bit and bits for its free variables."""
    coords = []
    free = 0
    for i in range(dimension):
        if i in pivots:
            mask, value = pivots[i]
            for j in bit_indices(mask ^ (1 << i)):
                value ^= coords[j]
        else:
            free += 1
            value = 1 << free
        coords.append(value)
    return coords


def certified(edge, expressions):
    """Check whether setting every real-edge coordinate to zero is inconsistent."""
    pivots = {}
    for i in bit_indices(edge):
        value = expressions[i]
        if not insert(pivots, value >> 1, value & 1):
            return True
    return False


def dual_certificate(rows, edge):
    """Return exact row indices whose XOR is supported on the edge and has odd data."""
    pivots = {}
    for j, (full_mask, observed) in enumerate(rows):
        mask = full_mask & ~edge
        selected = 1 << j
        parity = observed
        while mask:
            pivot = mask.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = mask, parity, selected
                break
            other, bit, used = pivots[pivot]
            mask ^= other
            parity ^= bit
            selected ^= used
        if mask == 0 and parity:
            return list(bit_indices(selected))
    return []


def check(scale, cutoff):
    prime, chen = chen_table(2 * scale + 10)
    left = np.arange(scale + (29 - scale) % 30, 9 * scale // 8 + 1, 30)
    for p in np.flatnonzero(prime[:cutoff + 1]):
        left = left[(left % p != 0) & ((left + 2) % p != 0)]
    left_truth = bitset(chen[left])
    size = len(left)
    ranks = {size - d for d in (32, 16, 8, 4, 1, 0) if size >= d}
    start = (5 * scale + 3) // 4
    calibrators = range(start + (16 - start) % 30, 11 * scale // 8 + 1, 30)
    pivots, rows, snapshots = {}, [], {}
    for m in calibrators:
        row = bitset(chen[m - left])
        observed = (row & left_truth).bit_count() % 2
        rows.append((row, observed))
        assert insert(pivots, row, observed)
        rank = len(pivots)
        if rank in ranks and rank not in snapshots:
            snapshots[rank] = len(rows), parameterize(pivots, size)
        if rank == size:
            break
    assert len(pivots) == size
    recovered = sum((value & 1) << i for i, value in enumerate(snapshots[size][1]))
    assert recovered == left_truth

    start = 3 * scale // 2 + 1
    targets = range(start + (16 - start) % 30, 2 * scale + 1, 30)
    counts = dict.fromkeys(ranks, 0)
    actual_total = 0
    example = None
    for n in targets:
        edge = bitset(chen[n - left] & chen[n - left + 6])
        actual = (edge & left_truth).bit_count()
        actual_total += actual > 0
        for rank, (_, expressions) in snapshots.items():
            result = certified(edge, expressions)
            assert not result or actual > 0
            counts[rank] += result
        if example is None and actual > 0 and actual % 2 == 0:
            selected = dual_certificate(rows, edge)
            support = parity = 0
            for j in selected:
                support ^= rows[j][0]
                parity ^= rows[j][1]
            assert support and support & ~edge == 0 and parity == 1
            example = n, actual, len(selected), support.bit_count()
    assert counts[size] == actual_total
    print("X, left candidates, targets, actual covered", scale, size, len(targets), actual_total)
    print("free variables, ordinary parities, certified targets")
    for rank in sorted(snapshots):
        print(size - rank, snapshots[rank][0], counts[rank])
    print("even-count example: target, actual, calibration rows used, subset size", example)


if __name__ == "__main__":
    check(500_000, 31)
    check(1_000_000, 61)
