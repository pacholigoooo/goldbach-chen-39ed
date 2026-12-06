"""Outward counts for q prime, q+6 in P3, and the two remaining right factors."""

from fractions import Fraction as Q

from CheckChen39PiecewiseMarksSol import (
    AREA_MESH,
    AREA_SCALE,
    RADIUS,
    Panel,
    area,
    angular_penalty,
    cap_largest,
    check_euler,
    forward_marks,
    rank_tail,
    report,
    retuned_center_fee,
    small_center_lower,
    verify_activation,
)


PRIMARY, CENTER, OUTER, STOP = map(Q, (".060", ".046", ".014", ".252"))
ACTIVATION_BREAKS = (PRIMARY, *map(Q, (".080", ".104", ".128", ".150", ".180", ".220", ".252", "1")))
PLAN = Panel(
    PRIMARY, CENTER, OUTER, (PRIMARY, STOP, Q(1)), (1, 0),
    ACTIVATION_BREAKS, (1, 1, 1, 1, 1, 1, 1, 0), 3,
)
CENTER_PLAN = (183, 221, 293, 221, 299, 299, 299, 100), Q(".55"), 3
OUTER_PLAN = (183, 230, 298, 291, 299, 299, 299, 100), Q(".60"), 3


def main():
    check_euler()
    verify_activation(OUTER, *CENTER_PLAN, PLAN)
    verify_activation(CENTER, *OUTER_PLAN, PLAN)
    reversed_panel = Panel(CENTER, PRIMARY, OUTER, (), (), (), ())
    first_cut = Q(".037")
    positive = small_center_lower(first_cut, Q(".191"), Q(".077"), reversed_panel)
    restore = retuned_center_fee(16000, first_cut, reversed_panel, False)
    mark = forward_marks(PLAN)
    primary = angular_penalty(16000, PLAN, 3)[1]
    report("early primary cutoff lower", positive, upward=False)
    report("actual primary cutoff restoration upper", restore, upward=True)
    report("actual primary marks upper", mark, upward=True)
    report("primary rank tail upper", primary, upward=True)
    center = rank_tail(CENTER, OUTER, 6, 1000, 4, *CENTER_PLAN, PLAN)
    report("center rank tail upper", center[2], upward=True)
    report("center prefix gain lower", center[1], upward=False)
    outer = rank_tail(OUTER, CENTER, 9, 1000, 5, *OUTER_PLAN, PLAN)
    report("outer rank tail upper", outer[2], upward=True)
    report("outer prefix gain lower", outer[1], upward=False)
    net = positive - restore - mark - primary - center[2] - outer[2]
    assert net > Q(".01079")
    report("net lower", net, upward=False)
    primary_rate = (PLAN.euler_factor * AREA_SCALE
                    / area(RADIUS, CENTER, OUTER)[int(RADIUS * AREA_MESH)])
    shape_fee = (primary_rate * cap_largest(3, Q(".356"))
                 + center[3] * cap_largest(5, Q(".218"))
                 + outer[3] * cap_largest(8, Q(".137")))
    assert net - shape_fee > Q(".0027")
    report("largest-factor restrictions upper", shape_fee, upward=True)
    report("net with largest-factor restrictions lower", net - shape_fee, upward=False)


if __name__ == "__main__":
    main()
