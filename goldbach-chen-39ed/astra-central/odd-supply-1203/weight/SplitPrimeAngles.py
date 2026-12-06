"""Outward split/inert pure-prime-product angles for the true b mother."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import cache
from math import factorial, isqrt
from pathlib import Path
import sys

EVENING = Path(__file__).resolve().parents[2] / "evening-1202"
sys.path.insert(0, str(EVENING))
from JointHighCompanions import TIGHT_EULER_HI, UNITS, log_up, pack, unpack

A, C, C_SPLIT, D = map(Q, (".094", ".0033", ".008", ".49998"))
SCALE = 10**15


def coarse_rate(level=D):
    denominator = 10**12
    value = C * C_SPLIT * denominator**2
    square_root = Q(isqrt(value.numerator // value.denominator) + 1, denominator)
    mean = (C + C_SPLIT) / 2
    radius = level / 2
    assert radius > A + mean
    e = TIGHT_EULER_HI
    return (e * square_root / (radius - A - mean)
            + 2 * e**2 * A * square_root / (radius - mean)**2)


@cache
def split_tag_rate(minimum, cutoff=Q(".27"), mesh=4000, both=False,
                   split_lower=C_SPLIT):
    """Upper rate with one Richert-weighted actual split mark on the other colour."""
    step = Q(1, mesh)
    numerator = 0
    for lower in (split_lower, C) if both else (split_lower,):
        for j in range(((cutoff-lower)/step).__ceil__()):
            lo = lower + j*step
            hi = min(cutoff, lo+step)
            contribution = (1-lo/cutoff) * coarse_rate(D-hi) * Q(log_up(lo, hi), UNITS)
            numerator += (SCALE*contribution).__ceil__()
    total_exponent = 1 if both else 1-C
    divisor = 2 * (minimum-total_exponent/cutoff)
    assert divisor > 0
    return (numerator/divisor).__ceil__()


@cache
def double_tag_rate(minimum, cutoff=Q(".15"), mesh=2000):
    """Two distinct unordered true tags, chosen from either permitted colour."""
    step = Q(1, mesh)
    bins = (cutoff/step).__ceil__()
    marks = [0] * bins
    for lower in (C_SPLIT, C):
        for j in range((lower/step).__floor__(), bins):
            lo = max(lower, j*step)
            hi = min(cutoff, (j+1)*step)
            if lo < hi:
                mass = Q(log_up(lo, hi), 2*UNITS)*(1-lo/cutoff)
                marks[j] += (mass*SCALE).__ceil__()
    convolution = [0] * (2*bins-1)
    for j, weight in enumerate(marks):
        if weight:
            for k, other in enumerate(marks):
                convolution[j+k] += weight*other
    numerator = 0
    for i, count in enumerate(convolution):
        if count:
            level = D - min(2*cutoff, (i+2)*step)
            numerator += (count*coarse_rate(level)/SCALE).__ceil__()
    maximum = 1-C/cutoff
    total = minimum-1/cutoff
    saturated = (total/maximum).__floor__()
    partial = total/maximum-saturated
    elementary = maximum**2*(Q(saturated*(saturated-1),2)+partial*saturated)
    assert elementary>0
    return (numerator/(2*elementary)).__ceil__()


def weight_list(cut, step):
    return [log_up(cut + j * step, min(1, cut + (j + 1) * step))
            for j in range(((1-cut) / step).__ceil__())]


def angular_table(mesh, order, keep=None, split_cut=C_SPLIT):
    step = Q(1, mesh)
    marks_s, marks_i = (weight_list(cut, step) for cut in (split_cut, C))
    mass_s, mass_i = sum(marks_s), sum(marks_i)
    # Precompute both colour powers in a fixed radix with no possible carries.
    width = ((max(mass_s, mass_i)**(order-1)).bit_length() + 8) // 8
    size = ((1-C)/step).__floor__() + 1
    mask = (1 << (8*width*size)) - 1

    def powers(marks):
        base = pack(marks, width)
        values = [1]
        for _ in range(order-1):
            values.append(values[-1] * base & mask)
        return values

    split, inert = powers(marks_s), powers(marks_i)
    table = {}
    for rank in range(1, order+1):
        for j in range(1, rank+1, 2):
            h = rank-j
            if keep is not None and not keep(h, j):
                continue
            result = Q(0)
            for hs, ji, cut in ((h-1, j, split_cut), (h, j-1, C)):
                if min(hs, ji) < 0:
                    continue
                degree = ((1-cut-hs*split_cut-ji*C)/step).__floor__()
                if degree < 0:
                    continue
                span = 1 + degree
                modulus = 1 << (8*width*span)
                counts = unpack(split[hs] * inert[ji] % modulus, width, span)
                result += Q(sum(counts), (2*UNITS)**(rank-1)*factorial(hs)*factorial(ji))
            table[h,j] = (result*SCALE).__ceil__()
    # Drop the colour counts and the product cutoff for ranks above 'order'.
    # Two possible determined colours contribute to the same universal bound.
    mass = Q(mass_s+mass_i, 2*UNITS)
    assert order+1 > mass
    omitted = 2*mass**order/factorial(order)/(1-mass/(order+1))
    return table, (omitted*SCALE).__ceil__()


def compact(mesh, order):
    table, omitted = angular_table(mesh, order, lambda h,j: h>8 or h+j>13 or j>9)
    rate = coarse_rate()
    for max_h, rank, max_j in ((8,14,99),(8,14,11),(8,15,11),(8,15,9),(8,15,99),
                               (9,13,99),(9,14,11),(9,14,99)):
        mass = sum(value for (h,j),value in table.items()
                   if h > max_h or h+j > rank or j > max_j)
        fee = (rate*(mass+omitted)).__ceil__()
        print(max_h, rank, max_j, fee, flush=True)


def capped_joint(mesh, order):
    table, omitted = angular_table(mesh, order, lambda h,j: h>8 or h+j>=13 or j>11)
    rate = coarse_rate()
    common = sum(value for (h,j),value in table.items() if h>8 or h+j>15 or j>11)
    for rank in (12,13,14):
        tagged = min(split_tag_rate(rank+1, cutoff=Q(".20"), both=True),
                     double_tag_rate(rank+1))
        print("  tag rate", tagged, flush=True)
        for excluded in ((), ((4,11),), ((8,7),)):
            mass = sum(value for (h,j),value in table.items()
                       if h<=8 and j<=11 and rank<h+j<=15
                       and (h,j) not in excluded)
            extra = sum(table[point] for point in excluded)
            price = (rate*(common+omitted+extra)+Q(tagged*mass,2*SCALE)).__ceil__()
            print("min rank", rank, "excluded", excluded, "fee", price, flush=True)
            if rank == 13 and not excluded:
                tagged13 = double_tag_rate(13)
                additional = Q(tagged13*table[8,7],SCALE)
                combined = (rate*(common+omitted)+Q(tagged*mass,2*SCALE)+additional).__ceil__()
                print("also rank 15 with h=8 implies opposite rank <=12",
                      combined, flush=True)
    for h in (4,6,8):
        print("atom", h, 15-h, (rate*table[h,15-h]).__ceil__(), flush=True)
    for limit in (4,6,8):
        extra = sum(table[h,15-h] for h in range(4, 9, 2) if h>=limit)
        price = (rate*(common+omitted+extra)).__ceil__()
        print("rank 15 forbids h>=", limit, "fee", price, flush=True)


def forecast(mesh, order):
    for min_split in (Q(".02"), Q(".025"), Q(".03"), Q(".035"), Q(".04"),
                      Q(".045"), Q(".05"), Q(".055")):
        table, _ = angular_table(mesh, order, lambda h,j: h==8 and h+j<=15, min_split)
        mass = sum(table.values())
        paid = (coarse_rate()*mass).__ceil__()
        half = (Q(split_tag_rate(8, split_lower=min_split)*mass, 2*SCALE)).__ceil__()
        print(str(min_split), "mass", mass, "two single debits", paid,
              "one debit opposite h>=8", half, flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--mesh", type=int, default=250)
    parser.add_argument("--order", type=int, default=27)
    parser.add_argument("--compact", action="store_true")
    parser.add_argument("--forecast", action="store_true")
    parser.add_argument("--capped-joint", action="store_true")
    args = parser.parse_args()
    if args.compact:
        compact(args.mesh, args.order)
        return
    if args.capped_joint:
        capped_joint(args.mesh, args.order)
        return
    if args.forecast:
        forecast(args.mesh, args.order)
        return
    table, omitted = angular_table(args.mesh, args.order)
    rate = coarse_rate()
    print(f"K upper {float(rate):.12f}, omitted angle <= {omitted}/{SCALE}")
    print("h cap, total cap, two-colour fee (units 1e-15), net lower")
    for h_max in (7, 8, 9, 10, 11, 12, 1000):
        for rank_max in (12, 13, 14, 15, 16, 17, 1000):
            bad = sum(value for (h,j),value in table.items()
                      if h>h_max or h+j>rank_max)
            fee = (2*rate*(bad+omitted)).__ceil__()
            print(h_max, rank_max, fee, 2_364_690_562_000-fee)
    print("single-tag rate for h>=9 upper:", split_tag_rate(9), "units 1e-15")
    print("joint caps: h max, total max, inert max, h min cap, total fee, remaining")
    for h_max, rank_max, j_max, h_minmax in (
            (9, 14, 13, 8), (9, 15, 13, 8), (9, 14, 11, 8),
            (10, 14, 11, 8), (10, 14, 9, 8), (10, 14, 7, 8),
            (10, 13, 13, 8), (11, 14, 11, 8), (9, 14, 13, 7),
    ):
        def bad(h, j):
            return h > h_max or h+j > rank_max or j > j_max

        cap_debit = sum(value for (h,j),value in table.items() if bad(h,j))
        joint_mass = sum(value for (h,j),value in table.items()
                         if h > h_minmax and not bad(h,j))
        tagged = split_tag_rate(h_minmax+1)
        fee = (2*rate*(cap_debit+omitted) + Q(tagged*joint_mass, SCALE)).__ceil__()
        print(h_max, rank_max, j_max, h_minmax, fee, 2_364_690_562_000-fee)
    print("raw integer table (h, inert): angle upper in units 1e-15")
    for (h,j),value in table.items():
        if value:
            print(h,j,value)


if __name__ == "__main__":
    main()










