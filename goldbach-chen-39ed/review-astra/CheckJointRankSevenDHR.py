"""Two-dimensional DHR on the equal cutoffs, with outer rank at most eleven."""

from fractions import Fraction as Q
from functools import cache
from pathlib import Path
import sys

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "normal-sol"))
import CheckChen39TrueQTripleSol as sieve
from CheckChen39CenterShapeSol import smooth_strip_mass
from Chen39InteriorExcisionCertificate import TIGHT_EULER_HI, TIGHT_EULER_LO
from Chen39TightDHR import dhr_envelopes


A, B, OUTER = Q(".052"), Q(".402"), Q(".005")
R = sieve.LEVEL / 2
DMESH, DUNIT = 4000, 10**12
AREA_MESH, PARTS, UNIT = 18000, 24, 10**12


@cache
def tables():
    _, upper, lower, _ = dhr_envelopes(DMESH, DUNIT, 14)
    return upper, lower, *sieve.linear_table()


def dhr_model(level):
    upper2, lower2, lower1, upper1 = tables()
    upper, lower = Q(10000), Q(0)
    for one_depth in range(3, 11):
        index = (DMESH * (level - one_depth * OUTER) / A).__floor__()
        if not 0 < index < len(upper2):
            continue
        h1 = Q(int(upper1[one_depth * sieve.MESH]), sieve.INIT)
        l1 = Q(int(lower1[one_depth * sieve.MESH]), sieve.INIT)
        h2 = 8 * TIGHT_EULER_HI**2 * Q(upper2[index], DUNIT)
        l2 = 8 * TIGHT_EULER_LO**2 * Q(lower2[index], DUNIT)
        upper = min(upper, h1 * h2)
        lower = max(lower, h1 * l2 + (l1 - h1) * h2)
    return upper, lower


def upper_unit(value):
    return Q((UNIT * value).__ceil__(), UNIT)


def bounds():
    theta = 8 - 2 / B
    euler = sieve.EULER_UPPER**3 * A**2 * OUTER
    marked = fifth = Q(0)
    for lo, hi in sieve.cells(A, B, 1800):
        mass = sieve.log_interval(hi / lo, 6)[1] - (hi - lo) / B
        level = sieve.LEVEL - hi
        area = sieve.triple_area_lower(A, A, OUTER, level / 2, AREA_MESH)
        marked += upper_unit(mass * min(euler / area, dhr_model(level)[0]))
    step = (3 * B - 1) / PARTS
    for i in range(PARTS):
        lo = 1 - 2 * B + i * step
        cap = Q(((lo + step + 3 * B - 1) * 2000).__ceil__(), 2000)
        mass = smooth_strip_mass(cap, 2000, A, 5, 5)
        area = sieve.triple_area_lower(R, OUTER, lo, R, AREA_MESH)
        fifth += upper_unit(euler * step * mass / (B * area))
    rate = (theta - 2 + 2 * A / B) / sieve.triple_area_lower(R, A, A, R, AREA_MESH)
    step = (B - A) / PARTS
    for i in range(PARTS):
        area = sieve.triple_area_lower(R, A, A + i * step, R, AREA_MESH)
        rate += 2 * step / (B * area)
    outer = euler * rate * sieve.buchstab_tail_upper(OUTER, 12, 600)
    return theta * dhr_model(sieve.LEVEL)[1], 2 * marked, 2 * fifth, outer


if __name__ == "__main__":
    positive, marked, fifth, outer = bounds()
    net = positive - marked - fifth - outer
    print("positive lower", (UNIT * positive).__floor__(), "/", UNIT)
    for name, debit in (("two real marks", marked), ("two fifth ranks", fifth), ("outer tail", outer)):
        print(name, (UNIT * debit).__ceil__(), "/", UNIT)
    print("net lower", (UNIT * net).__floor__(), "/", UNIT)
    assert net > Q(".02914")
