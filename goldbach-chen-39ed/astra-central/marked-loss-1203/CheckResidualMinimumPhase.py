"""Outward rational ledger for one physical minimum and one cosine per row."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE / "weight"))
from CheckInternalSiblingFees import triple_price
from CheckUniqueMinimumCompositeCells import display, rank_masses
from CheckAdditionalMinimumShell import shell_fees


def main():
    ell = 3200003
    assert all(ell % d for d in range(2, isqrt(ell) + 1))
    rough_s, rough_w = Q(".076"), Q(".0282")
    strong, weak = rank_masses(rough_s), rank_masses(rough_w)
    rate = triple_price(rough_s)
    before = Q(".004186982178")
    budget = Q(".004484148")
    shell = shell_fees((Q(".00006"),)*6)
    # At the leftmost of 64 physical q boxes, 1/(96*64*c) = 1/(80*64+2).
    kernel_upper = (Q(22, 7)/(80*64+2))**2
    flat_total = colour_total = soft_total = Q(0)
    for k in range(2,8):
        for axis in (("t","u","v") if k <= 4 else ("v",)):
            raw = rate*(weak if axis=="v" else strong)[k]
            hard = shell[k-2]/(3 if k <= 4 else 1)
            colour = raw/(ell-1)
            soft = raw*kernel_upper
            flat_total += raw
            colour_total += colour
            soft_total += soft
            print(axis,k,"shell / colour / cosine false up",
                  *(display(x,12) for x in (hard,colour,soft)))
    total_hard = sum(shell) + colour_total
    total = before + total_hard + soft_total
    remaining_stock = Q(".007149264921") - total_hard
    signal_tolerance = remaining_stock - 2*soft_total
    assert flat_total < Q("12.842798831")
    assert sum(shell) < Q(".000288173174")
    assert colour_total < Q(".000004013373")
    assert soft_total < Q(".000004835372")
    assert total < Q(".004484004095")
    assert budget-total > Q(".000000143905")
    assert remaining_stock > Q(".006857078374")
    assert signal_tolerance > Q(".006847407630")
    print("flat upper",display(flat_total,12),"total charge upper",display(total,12))
    print("unspent lower",display(budget-total,12,False),"hard stock lower",
          display(remaining_stock,12,False),"signed tolerance down",
          display(signal_tolerance,12,False))


if __name__ == "__main__":
    main()
