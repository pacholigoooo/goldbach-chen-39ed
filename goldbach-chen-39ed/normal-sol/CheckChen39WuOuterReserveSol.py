"""Outward adjustments to the common Wu tail and outer companion rank."""

from fractions import Fraction
from inspect import getsource
from math import factorial
from pathlib import Path
import sys


def check_center(extra, head):
    import CheckChen39ConstrainedSwitchSol as center
    import CheckChen39OrderedMarkSol as prefixes

    level = Fraction(499980 - extra, 1000000)
    center.R = level / 2
    prefixes.D_INDEX = (level * prefixes.GRID).__floor__()
    sys.argv = [sys.argv[0], "--wu", "--rough", ".0084", "--cap", "9",
                "--prefix-step", "4", "--joint-forward", "--head-lower", head]
    center.main()


def dickman_upper(argument, mesh=1000):
    """Left-endpoint upper sum for t*rho(t) at a mesh endpoint."""
    upper_index = argument * mesh
    assert upper_index.denominator == 1
    scale = 10**16
    terms = [scale] * (mesh + 1)
    area = mesh * scale
    for index in range(mesh + 1, upper_index.numerator + 1):
        bound = (area + index - 1) // index
        terms.append(bound)
        area += bound - terms[index - mesh]
    return Fraction(terms[-1], scale)


def check_outer(extra, largest_allowed, depth=Fraction(7), bins=Fraction(512)):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "review-astra"))
    import CheckWuNineOuterRank as outer

    omega = Fraction(extra, 1000000) / depth
    rho = dickman_upper(depth - 1)
    positive_precision = Fraction(".00000001")
    roughness_loss = Fraction(".8") * (2 * Fraction("1.782") / depth * rho + positive_precision)
    assert bins.denominator == 1
    print(f"depth={depth} omega={omega} bins={bins} outer_sieve_upper="
          f"{(roughness_loss * 10**15).__ceil__()}/10^15")
    for allowed in range(largest_allowed - 3, largest_allowed + 2):
        tail = Fraction("7.841") * outer.inverse_tail(omega, bins.numerator, allowed + 1)
        cost = ((tail + roughness_loss) * 10**15).__ceil__()
        print(f"rank<={allowed} combined_outer_fee={cost}/10^15")

    scope = dict(vars(outer))
    source = getsource(outer.additional_pair_credit)
    before = "old_cap, ordinary = 327990, 499980"
    assert before in source
    exec(compile(source.replace(before, f"old_cap, ordinary = 327990, {499980 - extra}"),
                 "<additional Wu pair credit>", "exec"), scope)
    count, credit = scope["additional_pair_credit"]()
    print(f"double_marker_boxes={count} credit={(credit * 10**15).__floor__()}/10^15")

    for maximum, pair in ((".132", ".235"), (".138", ".249"),
                          (".140", ".253"), (".145", ".259")):
        maximum, pair = Fraction(maximum), Fraction(pair)
        angle = smooth_mass(maximum, 1 - maximum)
        angle += smooth_mass(pair - maximum, 1 - pair) * outer.log_upper(
            pair * (1 - maximum) / (maximum * (1 - pair))
        )
        fee = (Fraction("7.841") * angle * 10**15).__ceil__()
        print(f"maximum>{maximum} largest_pair>{pair} extra_shape_fee={fee}/10^15")


def smooth_mass(cap, free_sum):
    """Upper Chernoff mass, after the true-prime-product normalization by omega."""
    bounds = []
    for numerator in range(240, 381, 5):
        tilt = Fraction(numerator, 100)
        power_series = sum(tilt**j / (j * factorial(j)) for j in range(1, 51))
        tail = tilt**51 / (51 * factorial(51)) / (1 - tilt / 52)
        exponent = tilt * free_sum / cap - power_series - tail
        assert exponent > 0
        exp_lower = sum(exponent**j / factorial(j) for j in range(81))
        bounds.append(cap / exp_lower)
    return min(bounds)


if __name__ == "__main__":
    mode, reserve, argument, *options = sys.argv[1:]
    if mode == "center":
        check_center(int(reserve), argument)
    elif mode == "outer":
        check_outer(int(reserve), int(argument), *(Fraction(value) for value in options))
    else:
        raise SystemExit("Use center <millionths> <head> or outer <millionths> <rank>")
