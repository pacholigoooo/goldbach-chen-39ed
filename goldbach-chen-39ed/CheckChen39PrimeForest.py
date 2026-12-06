"""Bound paths in the necessary gap-six and 5p-2 prime graph by a finite wheel."""
from math import gcd, prod


def descendants(modulus, steps):
    usable = [gcd(6 * j - 1, modulus) == 1 for j in range(modulus)]
    rows = []
    for j in range(modulus):
        center = (5 * j - 1) % modulus
        if not usable[j] or not usable[center]:
            rows.append(())
            continue
        children = [center]
        for direction, distance in ((1, 1), (-1, 2)):
            for step in range(1, distance + 1):
                k = (center + direction * step) % modulus
                if not usable[k]:
                    break
                children.append(k)
        rows.append(children)
    paths = [int(value) for value in usable]
    for _ in range(steps):
        paths = [sum(paths[k] for k in children) for children in rows]
    return max(paths), paths.index(max(paths))


modulus = prod((7, 11, 13, 17))
bound, residue = descendants(modulus, 60)
assert bound == 88645150180868
assert bound**3 < 5**60
print("wheel, depth, maximum, first maximizing residue:", modulus, 60, bound, residue)
print("maximum cubed:", bound**3)
print("5 to the 60th power:", 5**60)
