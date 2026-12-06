"""Outward angular fees for the cofactor at the actual global minimum."""

from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from CheckUniqueMinimumCompositeCells import (
    D, R, STRONG, WEAK, display, exact_weak_base, log_upper, selberg_cdf_lower, three_root_upper,
)

MOTHER_SCALE_LOWER = Q(".9998")
BOTTOM = Q(".0282")
CAPS = tuple(map(Q, (".498", ".315", ".215", ".150", ".110", ".090")))
PRICE_GRID = tuple(map(Q, (".076", ".08", ".09", ".10", ".12", ".15", ".18", ".21", ".23"))) + (R,)
RAW_LOWER = Q(".031752306")
HIGH_UPPER = Q(".020416058901")
OLD_BUDGET = Q(".004484148")


@lru_cache(maxsize=None)
def triple_price(cutoff):
    prob = selberg_cdf_lower((R, cutoff, cutoff), R)
    exact = Q("1.002")*STRONG**2*WEAK / (R*cutoff**2*prob)
    return min(exact, three_root_upper(cutoff)) if cutoff >= Q(".08") else exact


def fee_at(cutoff):
    return triple_price(max(item for item in PRICE_GRID if item <= cutoff))


def smallest_product(total, width, count):
    """Minimum of a product on the ordered simplex with spread at most width."""
    assert total > (count - 1)*width
    products = []
    for j in range(count):
        low = (total - (count-j)*width)/count
        high = (total + j*width)/count
        products.append(low**j * high**(count-j))
    return min(products)


def one_owner(rank, bottom, top, width, boxes=240):
    count = rank-1
    step = (top-bottom)/boxes
    area = width**(count-1)/factorial(count)
    value = Q(0)
    for i in range(boxes):
        left = bottom + step*i
        right = left + step
        cutoff = max(STRONG, min(R, MOTHER_SCALE_LOWER*left))
        product = smallest_product(1-right, width, count)
        value += step*fee_at(cutoff) / (left*product)
    return area*value


def sibling_fee(rank, width):
    top = min(Q(1, rank), CAPS[rank-2]/MOTHER_SCALE_LOWER)
    weak = one_owner(rank, BOTTOM, top, width)
    strong = one_owner(rank, STRONG, top, width) if rank <= 4 else Q(0)
    return weak + 2*strong


def nearby_foreign_factor(width=Q(1, 20000), boxes=24):
    """A semiprime owner and a true factor on one of the other two axes."""
    bottom, top = Q(1, 8), Q(1, 5)
    step = (top-bottom)/boxes
    value = Q(0)
    for i in range(boxes):
        left, right = bottom+i*step, bottom+(i+1)*step
        radius = (D-right-width)/2
        cutoff = min(MOTHER_SCALE_LOWER*left, radius)
        prob = selberg_cdf_lower((radius, cutoff, cutoff), radius, mesh=7500, rho_mesh=3500)
        cost = Q("1.002")*STRONG**2*WEAK/(radius*cutoff**2*prob)
        # log(1+width/x) <= width/x; x^2*(1-x) increases throughout.
        value += cost*step*width/(left**2*(1-left))
    return 6*value


def log_lower(ratio):
    z = (ratio-1)/(ratio+1)
    assert 0 <= z < 1
    return 2*sum(z**(2*i+1)/(2*i+1) for i in range(16))


def fifth_rank_two_smallest(cut, boxes=2400):
    """Both actual smallest factors have exponent sum greater than cut."""
    mesh, scale = 6000, 10**16
    stop = ceil(mesh*(1-STRONG)/STRONG)
    prev = [scale*(j >= mesh) for j in range(stop+1)]
    for _ in range(2,5):
        cur = [0]*(stop+1)
        for j in range(2*mesh+1,stop+1):
            den = j-mesh-1
            cur[j] = cur[j-1]+(prev[den+1]+den-1)//den
        prev = cur
    step = (Q(1,5)-STRONG)/boxes
    mass = Q(0)
    for i in range(boxes):
        left, right = STRONG+i*step, STRONG+(i+1)*step
        minimum = max(left,cut-right)
        index = ceil(mesh*(1-left)/minimum)
        mass += step*Q(prev[index],scale)/(left*(1-left))
    return mass


def nearby_fifth_ledger():
    near = broad = cost = Q(0)
    for a,b,one_four,two_five in (
            (".0282",".031",".058496326",".274494289"),
            (".031",".033",".036531944",".263684417")):
        a,b,one_four,two_five = map(Q,(a,b,one_four,two_five))
        weight = WEAK/b*log_lower(b/a)
        near += weight*one_four
        broad += weight*two_five
        radius = (Q(".4998")-b)/2
        prob = selberg_cdf_lower((radius,STRONG,b),radius)
        cost += 2*WEAK/b*log_upper(b/a)*Q("1.002")*STRONG/(radius*prob)
    print("near one-four and two-five lower",display(near,12,upper=False),
          display(broad,12,upper=False))
    assert near > Q(".005948233150") and broad > Q(".032107028130")
    for cut,base in ((Q(".32"),near),(Q(".33"),near),(Q(".27"),broad)):
        high = cost*fifth_rank_two_smallest(cut)
        print("two smallest sum",str(cut),"high fee up",display(high,12),
              "marked union lower",display(base-high,12,upper=False),
              "escape under old budget",display(base-high-OLD_BUDGET,12,upper=False))


def main():
    proved = exact_weak_base(BOTTOM, Q(".771640521"))
    assert proved > RAW_LOWER
    union = RAW_LOWER - HIGH_UPPER
    print("same interior lower", display(union, 12, upper=False))
    widths = (Q(1,4000), Q(1,100), Q(1,30), Q(1,16), Q(1,12))
    fees = [sibling_fee(k, delta) for k, delta in enumerate(widths, 3)]
    for k, fee in enumerate(fees, 3):
        print(k, "upper", display(fee, 12))
    foreign = nearby_foreign_factor()
    print("2, marked other axis upper", display(foreign, 12))
    charge = sum(fees) + foreign
    print("all sibling cells upper", display(charge, 12),
          "net after fee", display(union-charge, 12, upper=False))
    assert charge < Q(".004186982178") < OLD_BUDGET
    assert union-charge > Q(".007149264921")
    ordinary = RAW_LOWER-Q(".020846467")-charge
    assert ordinary > Q(".006718856822")
    print("ordinary half-level, after the same six fees",display(ordinary,12,upper=False))
    assert (union-charge)/12 > Q(".000595772076")
    assert ordinary/12 > Q(".000559904735")
    nearby_fifth_ledger()


if __name__ == "__main__":
    main()
