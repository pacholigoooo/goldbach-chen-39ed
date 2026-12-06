"""Exact audit of the tagged v mixed terms on the existing physical fixtures."""

from argparse import ArgumentParser
from fractions import Fraction
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from CheckChen39PrimeCorrelations import stocks_and_masks


def count_events(cells, mask):
    return sum(count for sig, count in enumerate(cells) if sig & mask == mask)


def row_parts(stocks, base, residues, refine_prime=None):
    for tables, full, signatures in stocks:
        kept = full
        for prime, residue in zip(base, residues):
            kept &= ~tables[prime][residue]
        cells = tuple((kept & mask).bit_count() for mask in signatures)
        if refine_prime is None:
            yield cells, ()
            continue
        atoms = []
        for residue in range(refine_prime):
            atom = kept & tables[refine_prime][residue]
            atom &= tables[refine_prime][(residue - 2) % refine_prime]
            atoms.append(tuple((atom & mask).bit_count() for mask in signatures))
        assert tuple(sum(part[i] for part in atoms) for i in range(16)) == cells
        yield cells, atoms


def weakest_row(stocks, base):
    weakest = None
    for residues in product(*(range(prime) for prime in base)):
        reference = Fraction(0)
        genuine = 0
        for cells, _ in row_parts(stocks, base, residues):
            n = sum(cells)
            if not n:
                continue
            reference += Fraction(
                count_events(cells, 1)
                * count_events(cells, 2)
                * count_events(cells, 4)
                * count_events(cells, 8),
                n**3,
            )
            genuine += cells[15]
        if reference:
            candidate = (genuine / reference, residues)
            if weakest is None or candidate < weakest:
                weakest = candidate
    if weakest is None:
        raise ValueError("Every row has zero reference mass.")
    return weakest[1]


def measurements(stocks, base, residues):
    reference, anchored, rooted_anchored = Fraction(0), Fraction(0), Fraction(0)
    actual = 0
    covariances = [Fraction(0) for _ in range(3)]
    projected = [Fraction(0) for _ in range(3)]
    for cells, atoms in row_parts(stocks, base, residues, refine_prime=19):
        n = sum(cells)
        if not n:
            continue
        rates = [Fraction(count_events(cells, 1 << i), n) for i in range(4)]
        reference += n * rates[0] * rates[1] * rates[2] * rates[3]
        actual += cells[15]
        anchored += rates[3] * count_events(cells, 7)
        rooted_anchored += sum(
            Fraction(count_events(a, 8), sum(a)) * count_events(a, 7)
            for a in atoms
            if sum(a)
        )
        for i in range(3):
            weight = Fraction(1)
            for j in range(3):
                if j != i:
                    weight *= rates[j]
            global_product = n * rates[i] * rates[3]
            local_product = sum(
                Fraction(count_events(a, 1 << i) * count_events(a, 8), sum(a))
                for a in atoms
                if sum(a)
            )
            covariances[i] += weight * (count_events(cells, (1 << i) | 8) - global_product)
            projected[i] += weight * (local_product - global_product)
    return reference, actual, actual - anchored, rooted_anchored - anchored, covariances, projected


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("scale", type=int)
    args = parser.parse_args()
    base, stocks, *_ = stocks_and_masks(args.scale, (19,))
    row = weakest_row(stocks, base)
    reference, actual, v_group, v_projection, pair, pair_projection = measurements(
        stocks, base, row
    )
    print("scale / weakest row:", args.scale, row)
    print("reference / actual:", float(reference), actual)
    print("seven v terms / v projection on mod 19:", float(v_group), float(v_projection))
    print("paired v covariances:", *(float(value) for value in pair))
    print("paired projections on mod 19:", *(float(value) for value in pair_projection))


if __name__ == "__main__":
    main()
