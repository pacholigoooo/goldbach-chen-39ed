"""Generate the four companion mother-angle tables using the original exact kernel."""

import json
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "evening-1202"))
from TwoBinCover import angular_cells


def main():
    c, B, Y = map(Fraction, (".0045", ".0245", ".0815"))
    mesh = 4000
    units = 10**18
    orders = list(range(6, 10))
    tables = []
    for order in orders:
        cells = angular_cells(c, B, Y, order, Fraction(1, mesh))
        rows = []
        for low in range(order + 1):
            row = []
            for middle in range(order - low + 1):
                exact = cells[low, middle] * units
                upper = exact.__ceil__()
                assert upper - 1 < exact <= upper and upper >= 0
                row.append(upper)
            rows.append(row)
        tables.append(rows)
        angular_cells.cache_clear()

    data = dict(c=str(c), B=str(B), Y=str(Y), mesh=mesh, units=units,
                orders=orders, mother_upper=tables)
    (HERE / "ExtraCompanionAngles.json").write_bytes(
        (json.dumps(data, separators=(",", ":")) + "\n").encode("ascii")
    )


if __name__ == "__main__":
    main()
