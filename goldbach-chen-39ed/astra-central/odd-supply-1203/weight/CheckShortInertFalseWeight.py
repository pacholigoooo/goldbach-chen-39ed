"""Certified inert-short contribution of the one-inert positive false points."""
from fractions import Fraction as Q
from math import factorial, isqrt

from SplitPrimeAngles import (
    A, C, C_SPLIT, D, SCALE, TIGHT_EULER_HI, UNITS, coarse_rate,
    pack, unpack, weight_list,
)


def boundary_density(mesh=500, order=24):
    step = Q(1, mesh)
    weights = weight_list(C_SPLIT, step)
    mass = sum(weights)
    width = ((mass**order).bit_length()+8)//8
    size = ((1-C-C_SPLIT)/step).__floor__()+1
    mask = (1 << (8*width*size))-1
    base = pack(weights[:size], width)
    poly = 1
    rows = []
    for k in range(order):
        end = ((1-C-(k+1)*C_SPLIT)/step).__floor__()
        cells = unpack(poly & ((1 << (8*width*(end+1)))-1), width, end+1)
        rows.append((SCALE*Q(sum(cells),UNITS**k*factorial(k))).__ceil__())
        poly = (poly*base) & mask
    harmonic = Q(mass,UNITS)
    assert harmonic < order+1
    rest = harmonic**order/factorial(order)/(1-harmonic/(order+1))
    return rows, (SCALE*rest).__ceil__()


def weak_rate():
    units = 10**12
    x = C*C_SPLIT*units**2
    sqrt_upper = Q(isqrt(x.numerator//x.denominator)+1,units)
    return TIGHT_EULER_HI*sqrt_upper/(D/2-A-(C+C_SPLIT)/2)


def main():
    rows, tail = boundary_density()
    density = sum(rows)+tail
    print("boundary density upper", density, "reduced h>=2", density-rows[0],
          "tail", tail, "units 1e-15")
    for delta in map(Q, (".0034",".0035",".0036",".0037",".004",".005")):
        ratio = (delta-C)/(1-delta)
        debit = (ratio*density*weak_rate()).__ceil__()
        half = (ratio*density*coarse_rate()/2).__ceil__()
        print(delta, "unweighted cover rate", debit, "with H_v", half, "units 1e-15")


if __name__ == "__main__":
    main()

