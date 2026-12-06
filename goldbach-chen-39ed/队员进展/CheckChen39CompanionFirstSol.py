"""Re-run the signed P9/P24 and P9/P26 rows with both real companions."""

from argparse import ArgumentParser
from fractions import Fraction as Q
import json
from math import factorial
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
NORMAL = ROOT / "normal-sol"
SCALE = 10**15


def ordinary_javascript(filename, replacements, arguments=()):
    source = (NORMAL / filename).read_text(encoding="utf-8")
    for declaration, replacement in replacements.items():
        assert source.count(declaration) == 1
        source = source.replace(declaration, replacement)
    prelude = "\n".join(
        f"process.argv[{index}] = {json.dumps(value)};"
        for index, value in enumerate(arguments, start=2)
    )
    output = subprocess.check_output(
        ["node", "--max-old-space-size=96", "--input-type=module"],
        input=prelude + "\n" + source,
        encoding="utf-8",
        cwd=ROOT,
    )
    return [json.loads(line) for line in output.splitlines()]


def reallocated_slots():
    old_level = Q(".49998")
    ordinary_level = Q(".49996")
    switch_level = Q(".4999652")
    delta = Q(".0000342")
    move = Q(".0001499")
    shift_nu = Q(".0000717")
    margin = Q(".000030")
    assert 0 < move < Q(".00015") and delta < shift_nu < move
    assert Q(".333434") - shift_nu > max(Q(1, 3), 2 * Q(".4997") / 3)
    assert max(switch_level, ordinary_level) + delta < Q(1, 2)
    assert old_level - margin + 5 * delta + 2 * (shift_nu - move) < switch_level
    assert 3 * delta / 2 + shift_nu < move
    assert 22 * delta + 3 * shift_nu < 12 * move
    assert 40 * delta + 5 * shift_nu < 24 * move
    assert 3 * delta < 2 * margin + 3 * shift_nu
    assert 4 * delta < margin + 3 * shift_nu / 2
    assert 7 * delta < 4 * margin + 6 * shift_nu

    return ordinary_level, delta


def check_extra_true_pair(delta, epsilon):
    # The extra real short/middle pair credit uses its own slots.
    kappa, deep_level, nu_low = Q(".032") + delta, Q(".4915"), Q(".3999")
    type_three_r = Q(".292")
    type_three_s = deep_level - type_three_r
    assert 1 - nu_low > kappa + deep_level
    assert 5 * kappa + 2 * (deep_level - nu_low + epsilon) < Q(".4998")
    assert 22 * kappa + 17 * deep_level - 3 * nu_low + 12 * epsilon < 8
    assert 40 * kappa + 34 * deep_level - 5 * nu_low + 24 * epsilon < 16
    assert 22 * kappa + 5 * deep_level + 12 * Q(".003") + Q("4.5") < 8
    assert 40 * kappa + 10 * deep_level + 24 * Q(".003") + Q("9.5") < 16
    assert max(
        4 * kappa + 4 * type_three_r + 3 * type_three_s - 1,
        Q(7, 4) * (kappa + type_three_r) + Q(3, 2) * type_three_s,
        Q(3, 2) * (kappa + type_three_r) + 2 * type_three_s,
    ) < Q(".90015")


def needed_head(level):
    sys.path.insert(0, str(NORMAL))
    import Chen39SharedCenterCapCertificate as shared

    shared.D = level
    shared.R = level / 2
    import CheckChen39ConstrainedSwitchSol as companion

    rough = Q(".0084")
    price = companion.wu_inverse_price(rough)
    fee = price * companion.inverse_angular_upper(rough, 10)
    saving = companion.adaptive_gain(
        4,
        companion.WU_BASE,
        rough,
        companion.WU_COLORS,
        10,
        override_inverse=price,
        extra_forward=lambda cutoff: companion.forward_prices(
            companion.WU_BASE, rough, cutoff, wu=True
        ),
    )
    return fee - saving, price


def outer_work(level, delta, cap):
    path = ROOT / "review-astra" / "CheckWuNineOuterRank.py"
    source = path.read_text(encoding="utf-8")
    declaration = "old_cap, ordinary = 327990, 499980"
    ordinary = level * 10**6
    assert ordinary.denominator == 1 and source.count(declaration) == 1
    source = source.replace(declaration, f"old_cap, ordinary = 327990, {ordinary}")
    outer = {"__name__": "outer_rank_certificate"}
    exec(compile(source, str(path), "exec"), outer)
    cutoff = delta / 7
    boxes, credit = outer["additional_pair_credit"]()
    assert boxes == {24: 3845, 26: 3846}[cap]
    upper_sieve_price = Q("2.1") * 2 * Q("1.782") * outer["dickman_integer_upper"](6) / 7
    mesh = {24: 2048, 26: 512}[cap]
    upper_rank_price = Q("7.841") * outer["inverse_tail"](cutoff, mesh, cap + 1, last_draw=72)
    return credit, upper_sieve_price, upper_rank_price


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--outer-rank", type=int, choices=(24, 26), default=24)
    cap = parser.parse_args().outer_rank
    level, delta = reallocated_slots() if cap == 26 else (Q(".4998"), Q(".00018"))
    assert level + delta < Q(1, 2)
    forward_changes = {"const LEVEL = 499980;": f"const LEVEL = {level * 10**6};"}
    reverse_changes = {
        "const HALF_LEVEL = 499980n;": f"const HALF_LEVEL = {level * 10**6}n;"
    }
    if cap == 24:
        forward_changes.update({
            "const EPS = 150;": "const EPS = 2;",
            "const S_RESERVE = 3000;": "const S_RESERVE = 20;",
            "const MARGIN = 30;": "const MARGIN = 5;",
            "max(333434,": "max(333350,",
            "function slots(kappa, d, first, second) {":
                "function slots(kappa, d, first, second) { kappa += 180;",
        })
        reverse_changes.update({
            "const EPS = 150n;": "const EPS = 2n;",
            "const SLOT_RESERVE = 3000n;": "const SLOT_RESERVE = 20n;",
            "const RESERVE = 100n;": "const RESERVE = 5n;",
            "function reverseLevel(kappa, low, high) {":
                "function reverseLevel(kappa, low, high) { kappa += 180n;",
        })
    epsilon = Q(".000002") if cap == 24 else Q(".00015")
    check_extra_true_pair(delta, epsilon)
    head, = ordinary_javascript(
        "CheckChen39WuStreamingSol.mjs",
        forward_changes,
        ("8400", "20"),
    )
    reverse = ordinary_javascript("CheckChen39WuReversePairSol.mjs", reverse_changes)
    reverse = next(row for row in reverse if row["rough"] == "8400")
    original_head = Q(int(head["head"]) + int(reverse["combinedUnits"]), SCALE)
    cost, price = needed_head(level)
    credit, sieve_fee, rank_fee = outer_work(level, delta, cap)
    balance = original_head - cost + credit - sieve_fee - rank_fee
    if cap == 26:
        # Reuse the previous outward angular upper bound for (.172,.336).
        shape_fee = Q(".000822442643833") * price * Q("1.001")
        five_prime_fee = Q(0)
        assert balance > Q(".0000640")
        assert balance - shape_fee > Q(".0000134")
    else:
        path = ROOT / "CheckChen39NineFactorShape.cjs"
        core, marker, _ = path.read_text(encoding="utf-8").partition("const originalMargin = ")
        assert marker
        angle = int(subprocess.check_output(
            ["node", "--max-old-space-size=96"],
            input=core + "\nconsole.log(shapeUpper(420, 825).toString());",
            encoding="utf-8",
            cwd=ROOT,
        ))
        shape_fee = Q(angle, SCALE) * price * Q("1.001")
        beta = Q(".2182")
        five_prime_angle = (5 * beta - 1)**4 / (
            factorial(5) * factorial(4) * (1 - 4 * beta) * beta**4
        )
        five_prime_fee = five_prime_angle * (price * Q("1.001") + Q("7.841") * delta / 7)
        assert balance > Q(".00003701")
        assert balance - shape_fee - five_prime_fee > Q(".0000012")
    for label, value, direction in (
        ("positive head", original_head, "lower"),
        ("nine-rank fee", cost, "upper"),
        ("extra true pair credit", credit, "lower"),
        ("outer sieve difference", sieve_fee, "upper"),
        (f"outer rank >={cap + 1}", rank_fee, "upper"),
        ("shape fee", shape_fee, "upper"),
        ("both five-prime shapes", five_prime_fee, "upper"),
        (f"P9/P{cap} without extra shape", balance, "lower"),
        (f"P9/P{cap} with extra shapes", balance - shape_fee - five_prime_fee, "lower"),
    ):
        units = value * SCALE
        integer = units.__floor__() if direction == "lower" else units.__ceil__()
        print(label, direction, integer, "/", SCALE)


if __name__ == "__main__":
    main()
