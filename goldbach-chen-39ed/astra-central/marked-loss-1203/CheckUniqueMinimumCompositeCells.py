"""Rational fees in the original low-left unit for the unique smallest right prime."""

from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, floor
from pathlib import Path
from runpy import run_path
import sys


PROJECT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent / "weight"))
from CheckFranzeMixed import convolution
from CheckFranzeResidualBase import DENSITY_SCALE, dickman_enclosure
from Chen39InteriorExcisionCertificate import TIGHT_EULER_HI

rank_masses = run_path(str(PROJECT / "CheckChen39ThreeCoordinateTails.py"))["upper_rank_masses"]
R = Q(".24965")
D = 2 * R
STRONG = Q(".076")
WEAK = Q(".024")
BASE = Q(".038213917")
SWITCH = 6 * Q("1.783")**3 * Q("1.002") * STRONG**2 * WEAK / R**3
TYPE_TWO = Q(".288857551")


def log_upper(y):
    assert y >= 1
    z = (y - 1) / (y + 1)
    return (2 * sum(z**(2*j+1) / (2*j+1) for j in range(42))
            + 2 * z**85 / (85 * (1-z*z)))


def three_root_upper(b):
    if b >= R:
        return SWITCH
    u = b / R
    lost = log_upper(1/u) - Q(11, 6) + 3*u - Q(3, 2)*u**2 + u**3/3
    assert 0 < 2 * lost < 1
    return SWITCH / (1 - 2 * lost)


@lru_cache(maxsize=None)
def mass(cutoff, rank):
    if rank == 2:
        return log_upper((1-cutoff)/cutoff)
    return rank_masses(cutoff).get(rank, Q(0))


def fee(rank, b, *, type_two):
    number_of_axes = 3 if rank <= 4 else 1
    if rank == 2 and type_two:
        assert b >= Q(".489")
        coefficient = TYPE_TWO
    else:
        coefficient = three_root_upper(b)
    return number_of_axes * coefficient * mass(b, rank)


@lru_cache(maxsize=None)
def rank_tail(cutoff, lowest_rank):
    return sum(v for k, v in rank_masses(cutoff).items() if k >= lowest_rank)


def raised_weak_base(c, franze):
    primary_tail = rank_tail(STRONG, 5)
    third_tail = rank_tail(c, 8)
    alpha = Q("1.783")*Q("1.002")
    strong_fee = 2 * alpha * STRONG * primary_tail/(R-STRONG-c)
    weak_fee = alpha * c * third_tail/(R-2*STRONG)
    return (franze-strong_fee-weak_fee)*WEAK/c


@lru_cache(maxsize=None)
def selberg_cdf_lower(cutoffs, radius, mesh=15000, rho_mesh=6000):
    """Count only complete three-dimensional cells below the radius."""
    count = floor(mesh * radius) - 2
    rows = []
    for c in cutoffs:
        stop = ceil(Q(count * rho_mesh, mesh) / c)
        rho, _ = dickman_enclosure(rho_mesh, stop)
        rows.append([rho[ceil(Q((i + 1) * rho_mesh, mesh) / c)]
                     for i in range(count)])
    boxes = sum(convolution(rows, count))
    c1, c2, c3 = cutoffs
    return Q(boxes, (DENSITY_SCALE * mesh)**3) / (c1*c2*c3*TIGHT_EULER_HI**3)


def exact_weak_base(c, franze):
    """Use the actual three-color Selberg denominators on both switched mothers."""
    strong_prob = selberg_cdf_lower((R, STRONG, c), R)
    weak_prob = selberg_cdf_lower((R, STRONG, STRONG), R)
    strong_cost = 2 * Q("1.002") * STRONG / (R * strong_prob)
    weak_cost = Q("1.002") * c / (R * weak_prob)
    strong_tail = rank_tail(STRONG, 5)
    weak_tail = rank_tail(c, 8)
    return (franze - strong_cost*strong_tail - weak_cost*weak_tail) * WEAK / c


def weak_cusp_upper(bottom, top):
    """Original low-left unit, even when the small interval starts above .024."""
    prob = selberg_cdf_lower((STRONG, STRONG, top), (D-top)/2)
    return WEAK * (1/bottom - 1/top) / prob


def display(cap, digits=9, upper=True):
    scale = 10**digits
    integer = (ceil if upper else floor)(scale*cap)
    magnitude = abs(integer)
    prefix = "-" if integer < 0 else ""
    return f"{prefix}{magnitude//scale}.{magnitude%scale:0{digits}d}"


def table(cutoffs, base):
    for enhanced in (False, True):
        charges = [fee(k, Q(b), type_two=enhanced) for k, b in enumerate(cutoffs, 2)]
        total = sum(charges)
        print("Type II" if enhanced else "ordinary BV", [display(x) for x in charges],
              "sum upper", display(total), "net lower", display(base-total, upper=False))
    return base - total


def main():
    deep = 3 * TYPE_TWO * mass(D, 2)
    print("noncertified semiprime tail upper", display(deep),
          "H+J lower", display(BASE-deep, upper=False))
    assert deep < Q(".002426406")
    old = table((".497", ".310", ".210", ".135", ".100", ".080"), BASE)
    assert old > Q(".00267477")
    higher_base = raised_weak_base(Q(".028"), Q(".770501476"))
    print("raised weak .028 lower", display(higher_base, upper=False))
    raised = table((".498", ".315", ".215", ".150", ".110", ".090"), higher_base)
    assert raised > Q(".00510358")
    high = raised_weak_base(Q(".032"), Q(".741238447"))
    print("raised weak .032 lower", display(high, upper=False),
          "after deep tail", display(high-deep, upper=False))
    assert high - deep > Q(".00175")
    tight_original = exact_weak_base(WEAK, Q(".800927391"))
    print("original tight H+J", display(tight_original-deep, upper=False))
    assert tight_original - deep > Q(".045669399")
    for c, franze, top, cutoffs in [
        (WEAK, Q(".800927391"), Q(".02420"),
         (".497", ".310", ".210", ".135", ".100", ".080")),
        (Q(".028"), Q(".773139674"), Q(".02820"),
         (".498", ".315", ".215", ".150", ".110", ".090")),
        (Q(".032"), Q(".741238447"), Q(".03210"), None),
    ]:
        tight_base = exact_weak_base(c, franze)
        cusp = weak_cusp_upper(c, top)
        high_cost = (sum(fee(k, Q(b), type_two=True) for k, b in enumerate(cutoffs, 2))
                     if cutoffs is not None else deep)
        lower = tight_base - high_cost - cusp
        print("same original unit", str(c), "exact-denominator base", display(tight_base, upper=False),
              "after high cells", display(tight_base-high_cost, upper=False),
              "low cusp upper", display(cusp), "both ends upper", display(high_cost+cusp),
              "net lower", display(lower, upper=False))
        if c == Q(".028"):
            ordinary = sum(fee(k, Q(b), type_two=False) for k, b in enumerate(cutoffs, 2))
            print("raised .028 ordinary BV after both ends", display(tight_base-ordinary-cusp, upper=False))
            assert tight_base > Q(".032840860")
            assert high_cost < Q(".020492395") and cusp < Q(".007864317")
            assert lower > Q(".004484148")
            assert tight_base - ordinary - cusp > Q(".00413")
        else:
            assert lower > (Q(".002147699") if c == WEAK else Q(".002662917"))
    for top in (Q(".0247"), Q(".02488"), Q(".0249")):
        upper = weak_cusp_upper(WEAK, top)
        print("whole small certified slice", str(top), "upper", display(upper),
              "net after cusp and deep tail", display(tight_original - upper - deep, upper=False))
        assert upper < tight_original
        if top == Q(".02488"):
            assert tight_original - upper - deep > Q(".000927715")
    for b in (Q(".489"), Q(".49")):
        charge = fee(2, b, type_two=True)
        print("all owners above", str(b), "charge", display(charge),
              "net", display(BASE - charge, upper=False))


if __name__ == "__main__":
    main()
