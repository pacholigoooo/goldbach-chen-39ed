"""Refine the exact high-end bills without changing the physical interior."""

from fractions import Fraction as Q
from math import ceil, floor
from pathlib import Path
from runpy import run_path


BASE = run_path(str(Path(__file__).resolve().parents[1] / "CheckUniqueMinimumCompositeCells.py"))
R = BASE["R"]
STRONG = BASE["STRONG"]
WEAK = BASE["WEAK"]
THETA_LOWER = Q(".9998")
MESH = 6000
SCALE = 10**16


def lower_rank_curve(rank, stop):
    """Upper angular factor for the rank-1 unmarked remaining coordinates."""
    previous = [SCALE * (i >= MESH) for i in range(stop + 1)]
    for _ in range(2, rank):
        current = [0] * (stop + 1)
        for i in range(2*MESH+1, stop+1):
            j = i-MESH-1
            current[i] = current[i-1] + (previous[j+1]+j-1)//j
        previous = current
    return previous


def price(relative_left):
    physical_cutoff = min(R, THETA_LOWER*relative_left)
    probability = BASE["selberg_cdf_lower"]((R, physical_cutoff, physical_cutoff), R)
    exact = Q("1.002")*STRONG**2*WEAK/(R*physical_cutoff**2*probability)
    return min(exact, BASE["three_root_upper"](physical_cutoff))


def refined_fee(rank, bottom, boxes=16, steps_per_box=256):
    top = Q(1, rank)
    width = (top-bottom)/boxes
    subwidth = width/steps_per_box
    curve = lower_rank_curve(rank, ceil(MESH*(1-bottom)/bottom))
    total = 0
    for i in range(boxes):
        left = bottom+i*width
        angle = 0
        for j in range(steps_per_box):
            x = left+j*subwidth
            index = ceil(MESH*(1-x)/x)
            angle += Q(curve[index], SCALE)/(x*(1-x))
        total += price(left)*subwidth*angle
    return (3 if rank <= 4 else 1)*total


def improved_low_fee(bottom, top, boxes=12):
    width = (top-bottom)/boxes
    return sum(BASE["weak_cusp_upper"](bottom+i*width, bottom+(i+1)*width)
               for i in range(boxes))


def main():
    high = 0
    for rank, bottom in enumerate(map(Q, (".498", ".315", ".215", ".150", ".110", ".090")), 2):
        old = BASE["fee"](rank, bottom, type_two=True)
        refined = min(old, refined_fee(rank, bottom)) if rank > 2 else old
        high += refined
        print(rank, ceil(10**12*old), ceil(10**12*refined), flush=True)
    low = improved_low_fee(Q(".028"), Q(".0282"))
    print("high up", ceil(10**12*high))
    print("low up", ceil(10**12*low))
    print("retained union down", floor(10**12*(Q(".032840860")-high-low)))


if __name__ == "__main__":
    main()
