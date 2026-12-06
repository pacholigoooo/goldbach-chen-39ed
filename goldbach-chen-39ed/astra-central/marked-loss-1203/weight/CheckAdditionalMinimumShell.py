"""Outward fees for simultaneous inward moves of the actual minimum cutoffs."""

from fractions import Fraction as Q
from math import ceil, floor

from CheckInteriorMinimumFees import BASE, MESH, SCALE, THETA_LOWER, lower_rank_curve, price


BALANCE = Q(".000297165822")
CUTOFFS = tuple(map(Q, (".498", ".315", ".215", ".150", ".110", ".090")))
SCALE_OUT = 10**12


def shell_fees(moves, type_two=True):
    fees = []
    for k, (upper, width) in enumerate(zip(CUTOFFS, moves, strict=True), 2):
        lower = upper-width
        x_index = ceil(MESH*(1-lower)/lower)
        angular_upper = Q(lower_rank_curve(k, x_index)[x_index], SCALE)
        angular_upper /= lower*(1-lower)
        if k == 2 and type_two:
            assert lower > Q(".489")
            rate = BASE["TYPE_TWO"]
        else:
            rate = price(lower)
        directions = 3 if k <= 4 else 1
        fees.append(directions*rate*width*angular_upper/THETA_LOWER)
    return fees


def main():
    plans = {
        "ordinary common": ((Q(".00005"),)*6, False),
        "enhanced common": ((Q(".00006"),)*6, True),
        "enhanced by rank": (
            tuple(map(Q, (".00001", ".00006", ".00010", ".00030", ".00045", ".00150"))),
            True,
        ),
    }
    for label, (moves, type_two) in plans.items():
        fees = shell_fees(moves, type_two)
        assert sum(fees) < BALANCE
        print(label, "fees up", [ceil(SCALE_OUT*fee) for fee in fees],
              "total up", ceil(SCALE_OUT*sum(fees)),
              "balance down", floor(SCALE_OUT*(BALANCE-sum(fees))))


if __name__ == "__main__":
    main()
