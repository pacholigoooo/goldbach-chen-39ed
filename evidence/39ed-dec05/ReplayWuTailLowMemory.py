"""Run the existing nine-factor tail certificate with a shared result for its repeated integral."""

from fractions import Fraction
import gc
import json
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1] / "goldbach-chen-39ed/normal-sol"
sys.path.insert(0, str(PROJECT))
import CheckChen39ConstrainedSwitchSol as target
import CheckChen39OrderedMarkSol as marks


raw_upper = marks.inverse_angular_upper
cached = {}
ring = json.loads((HERE / "wu-ten-rank-ring.json").read_text(encoding="utf-8-sig"))


def checked_upper(c, order=10, grid=8000):
    key = c, order, grid
    if key not in cached:
        value = raw_upper(c, order, grid)
        if key != (Fraction(21, 2500), ring["rank"], ring["grid"]):
            raise ValueError("Unexpected angular parameters")
        if value != Fraction(int(ring["numerator"]), int(ring["denominator"])):
            raise ValueError("Direct and streaming angular upper bounds differ")
        cached[key] = value
        print(f"Direct angular upper equals streaming upper: {value}", flush=True)
    else:
        # The adaptive table is already populated when it asks for this same scalar.
        # Dropping memoized input tables leaves the integer recurrence unchanged.
        marks.product_cdf_with_one_companion.cache_clear()
        target.mixed_areas.cache_clear()
        gc.collect()
    return cached[key]


target.inverse_angular_upper = checked_upper
marks.inverse_angular_upper = checked_upper
sys.argv[1:] = ["--wu", "--rough", ".0084", "--cap", "9", "--prefix-step", "4",
                "--joint-forward", "--head-lower", ".028383934134758",
                "--min-margin", ".0000851196"]
target.main()
