"""The two fixed physical prime boxes and switched tail costs."""

from fractions import Fraction as Q
from math import ceil, floor
from pathlib import Path
from runpy import run_path


def main():
    root = Path(__file__).resolve().parents[2]
    masses = run_path(str(root / "CheckChen39ThreeCoordinateTails.py"))["upper_rank_masses"]
    a, b = Q(".076"), Q(".024")
    pad = Q("1.783") * Q("1.002")
    # Log_X(s r1 r2) lies between .04804 and .0482, including the original s.
    upper_ratio = 1 - Q(".0482")
    primary = masses(a)
    cofactor = masses(b / (1 - Q(".04804")))
    strong_fee = 2 * pad * a / (Q(".2255") - a - b) * sum(
        value for k, value in primary.items() if k >= 6
    )
    cofactor_fee = pad * b / (upper_ratio * (Q(".24965") * upper_ratio - 2*a)) * sum(
        value for k, value in cofactor.items() if k >= 7
    )
    base = Q(".579452322")
    assert base - strong_fee - cofactor_fee > Q(".049707562")
    # log(B/A) >= (B-A)/B in each mark box.
    harmonic = Q(1, 2402) * Q(1, 2404)
    assert harmonic > Q(17, 10**8)
    print("both primary tails up, cofactor tail up, net down, units 1e-9",
          ceil(10**9 * strong_fee), ceil(10**9 * cofactor_fee),
          floor(10**9 * (base - strong_fee - cofactor_fee)))
    print("two mark box harmonic product is greater than", harmonic)


if __name__ == "__main__":
    main()
