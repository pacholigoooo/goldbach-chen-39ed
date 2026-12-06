"""Pay a prescribed order pair without charging the separate total-order cap."""

import argparse
import json
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
CORE = HERE.parent
sys.path.insert(0, str(CORE))
import CheckCompanionOrderFrontier as frontier
from TwoBinCover import angular_cells
from JointHighCompanions import log_up, pack, unpack, UNITS as HARMONIC_UNITS


BASE_SCORE = Q(14289565032, 10**12)
UNITS = 10**18


def refined_angles(ranks, mesh):
    c, lower, upper = map(Q, (".0045", ".0245", ".0815"))
    output = {}
    for rank in sorted(ranks):
        cells = angular_cells(c, lower, upper, rank, Q(1, mesh))
        output[rank] = [
            [(UNITS * cells[low, middle]).__ceil__()
             for middle in range(rank - low + 1)]
            for low in range(rank + 1)
        ]
        angular_cells.cache_clear()
    return output


def boundary_angles(rank, mesh):
    """Parts charged to both adjacent last-coordinate bins by angular_cells."""
    c, lower, upper, step = Q(".0045"), Q(".0245"), Q(".0815"), Q(1, mesh)
    j = rank - 1
    assert j * step < upper - lower
    stop = ((1 - rank * c) / step).__floor__()
    n, m = (int((x - c) / step) for x in (lower, upper))
    weights = [log_up(c + t * step, min(1, c + (t + 1) * step))
               for t in range(stop + 1)]
    width = ((sum(weights)**j).bit_length() + 8) // 8
    modulus = 1 << (8 * width * (stop + 1))
    powers = []
    for lo, hi in ((0, n), (n, m), (m, stop + 1)):
        base = pack([0] * lo + weights[lo:hi], width) % modulus
        row = [1]
        for _ in range(j):
            row.append(row[-1] * base % modulus)
        powers.append(row)
    cuts = []
    for low, high in ((c, lower), (lower, upper), (upper, Q(1))):
        cuts.append((max(0, ((1 - high - j * c) / step).__ceil__() - j),
                     min(stop, ((1 - low - j * c) / step).__floor__())))
    result = []
    for low in range(j + 1):
        for middle in range(j - low + 1):
            high = j - low - middle
            row = unpack(powers[0][low] * powers[1][middle] * powers[2][high]
                         % modulus, width, stop + 1)
            denominator = HARMONIC_UNITS**j * factorial(low) * factorial(middle) * factorial(high)
            labels = ((low + 1, middle), (low, middle + 1), (low, middle))
            for k in (0, 1):
                first = max(cuts[k][0], cuts[k + 1][0])
                last = min(cuts[k][1], cuts[k + 1][1])
                if first <= last:
                    mass = UNITS * sum(row[first:last + 1]) // denominator
                    if mass:
                        result.append((labels[k], labels[k + 1], mass))
    return result


def certify(first, second, symmetric=False, mesh=4000, exact_orders=None,
            coupled=False):
    pairs = {(first, second)}
    if symmetric:
        pairs.add((second, first))
    ranks = {number for pair in pairs for number in pair}
    angles = refined_angles(ranks, mesh) if mesh != 4000 else {}
    charges = {}
    former_layer, former_solve, former_prices = (
        frontier.layer, frontier.solve_cell, frontier.row_prices,
    )

    def layer(mode, r, s, low1, low2, middle1, middle2):
        return (r % 100, s % 100) in pairs

    def solve(masses, other_cost, orders, cap, low1, low2, forbidden,
              exact=None, conditional=(), certificate=None, extra_states=(),
              original_masses=None):
        recorded = [] if coupled else certificate
        result = former_solve({**masses, **angles}, other_cost, orders, cap,
                              low1, low2, forbidden, exact, conditional,
                              recorded, extra_states, original_masses)
        if coupled:
            for side, rank, middle, _, _, price in recorded:
                own, other = (low1, low2) if side == 0 else (low2, low1)
                charges[side, rank, own, middle, other] = price
        return result

    def prices(m, possible, base, exact, conditional, cap):
        permitted = {r for r in possible if r <= cap}
        if exact_orders and len(permitted) == 1:
            rank = str(next(iter(permitted)))
            if rank in exact_orders:
                conditional = [*conditional, {rank: exact_orders[rank]}]
        return former_prices(m, possible, base, exact, conditional, cap)

    try:
        frontier.layer, frontier.solve_cell, frontier.row_prices = layer, solve, prices
        # Coupling uses prices from adjacent *different* own-low cells.
        label = "symmetric_pair" if symmetric and not coupled else "ordered_pair"
        cost = frontier.run(
            label, extra=min(ranks) < 10,
            paths=[CORE / name for name in ("SharpCompanionCaps.json",
                   "ConditionalCaps.json", "BuchstabCaps.json")],
        )
    finally:
        frontier.layer, frontier.solve_cell, frontier.row_prices = (
            former_layer, former_solve, former_prices,
        )
    if coupled:
        debit = 0
        for rank in sorted(ranks):
            for (lo1, hi1), (lo2, hi2), mass in boundary_angles(rank, mesh):
                for side in (0, 1):
                    for other in range(13):
                        left = charges.get((side, rank, lo1, hi1, other), 0)
                        right = charges.get((side, rank, lo2, hi2, other), 0)
                        debit += mass * min(left, right)
        saving = Q(debit, UNITS**2)
        cost -= saving
        print("coupled last-coordinate saving", (saving * 10**12).__floor__(),
              "corrected net", ((BASE_SCORE - cost) * 10**12).__floor__(),
              "units 1e-12", flush=True)
    return BASE_SCORE - cost


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first", type=int)
    parser.add_argument("second", type=int)
    parser.add_argument("--symmetric", action="store_true")
    parser.add_argument("--mesh", type=int, default=4000)
    parser.add_argument("--exact-orders", type=Path)
    parser.add_argument("--coupled-angles", action="store_true")
    args = parser.parse_args()
    if not 6 <= min(args.first, args.second) <= max(args.first, args.second) <= 12:
        parser.error("orders must be between 6 and 12")
    exact = None
    if args.exact_orders:
        data = json.loads(args.exact_orders.read_text(encoding="utf-8"))
        assert data["exact_order_only"] and data["units"] == UNITS
        exact = data["orders"]
    certify(args.first, args.second, args.symmetric, args.mesh, exact,
            args.coupled_angles)
