"""Directional bounds for two designated P4 residuals on the same prime-q bank."""

from fractions import Fraction as Q
from math import ceil, floor
from pathlib import Path
from runpy import run_path


def rank_four_curve(mesh, stop, scale):
    previous = [scale * (i >= mesh) for i in range(stop + 1)]
    for _ in range(2, 5):
        current = [0] * (stop + 1)
        for i in range(2 * mesh + 1, stop + 1):
            j = i - mesh - 1
            current[i] = current[i - 1] + (previous[j + 1] + j - 1) // j
        previous = current
    return previous


def exceptional_three_smallest():
    """Upper angular mass for a genuine seven-prime product, x1+x2+x3 >= .21."""
    grid, mesh, scale = 1000, 1000, 10**16
    first = 24
    last = ceil(Q(grid - 2 * first, 5))
    fourth = rank_four_curve(mesh, ceil(Q(mesh * grid, first)), scale)
    upper = 0
    for z in range(first, last):
        for x in range(first, z + 1):
            for y in range(x, z + 1):
                smallest_sum = x + y + z
                if smallest_sum + 3 < 210 or grid - smallest_sum <= 4 * z:
                    continue
                w_index = (mesh * (grid - smallest_sum) + z - 1) // z
                # x<y appears twice in the double integral with prefactor 1/2.
                denom = x * y * z * (grid - smallest_sum - 3) * (2 if x == y else 1)
                upper += (fourth[w_index] * grid + denom - 1) // denom
    return Q(upper, scale)


def main():
    repo = Path(__file__).resolve().parents[2]
    upper_masses = run_path(str(repo / "CheckChen39ThreeCoordinateTails.py"))["upper_rank_masses"]
    primary, third = Q(".076"), Q(".024")
    radius = Q(".24965")
    scale = Q("1.783") * Q("1.002")
    primary_tail = sum(v for k, v in upper_masses(primary).items() if k >= 5)
    third_tail = sum(v for k, v in upper_masses(third).items() if k >= 8)
    primary_price = scale * primary / (radius - primary - third)
    third_price = scale * third / (radius - 2 * primary)
    primary_fee = 2 * primary_price * primary_tail
    third_fee = third_price * third_tail
    # Franze mixed certificate, H=.015, absolute grid 1/60000, rho grid 1/12000.
    base = Q(".798170927")
    assert primary_fee < Q(".653085920")
    assert third_fee < Q(".106871090")
    assert base - primary_fee - third_fee > Q(".038213917")
    print("primary rank >=5 angular upper, third rank >=8 angular upper (1e-9)",
          ceil(10**9 * primary_tail), ceil(10**9 * third_tail))
    print("two primary fees up, third fee up, net down (1e-9)",
          ceil(10**9 * primary_fee), ceil(10**9 * third_fee),
          floor(10**9 * (base - primary_fee - third_fee)))
    exceptional = exceptional_three_smallest()
    marked_net = base - primary_fee - third_fee - third_price * exceptional
    assert exceptional < Q(".073876")
    assert marked_net > Q(".00577")
    print("escaped seven-prime angle up, extra fee up, marked net down (1e-9)",
          ceil(10**9 * exceptional), ceil(10**9 * third_price * exceptional),
          floor(10**9 * marked_net))


if __name__ == "__main__":
    main()
