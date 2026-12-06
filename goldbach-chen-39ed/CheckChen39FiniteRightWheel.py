"""Certify which small left-prime cuts a fixed bank of genuine Chen pairs covers."""
from argparse import ArgumentParser
from itertools import product
from math import gcd, isqrt
from pathlib import Path

BASE = Path(__file__).resolve().parent / "finite-recheck"
FILES = {347: "right347.txt", 353: "right353.txt", 647: "hard-rights.txt", 653: "right653.txt"}


def prime_numbers(bound):
    prime = bytearray([1]) * (bound + 1)
    for p in range(2, isqrt(bound) + 1):
        if prime[p]:
            prime[p*p::p] = bytes((bound - p*p) // p + 1)
    return [p for p in range(2, bound + 1) if prime[p]]


def forbidden_masks(rights, prime):
    cells = [0] * prime
    for index, right in enumerate(rights):
        cells[right % prime] |= 1 << index
    return [cells[a] | cells[(a + 2) % prime] for a in range(prime)]


def surviving_floor(rights, bound, prefix_count):
    """Fix prefix residues exactly, then subtract later two-root maxima."""
    primes = [p for p in prime_numbers(bound) if p > 7]
    masks = [forbidden_masks(rights, p) for p in primes]
    full = (1 << len(rights)) - 1
    floor = len(rights)
    for prefix in product(*masks[:prefix_count]):
        live = full
        for removed in prefix:
            live &= ~removed
        lower = live.bit_count()
        for choices in masks[prefix_count:]:
            lower -= max((live & removed).bit_count() for removed in choices)
        floor = min(floor, lower)
    return floor


def square_conflict_colors(rights, bound):
    """Two right ends conflict if one larger prime square can spoil them both."""
    adjacent = [set() for _ in rights]
    top = isqrt(max(rights) - min(rights) + 2)
    for p in prime_numbers(top):
        if p <= bound:
            continue
        square = p * p
        cells = {}
        for i, q in enumerate(rights):
            a = q % square
            for b in (a, (a - 2) % square, (a + 2) % square):
                for j in cells.get(b, ()):
                    adjacent[i].add(j)
                    adjacent[j].add(i)
            cells.setdefault(a, []).append(i)
    colors = [-1] * len(rights)
    used = [set() for _ in rights]
    todo = set(range(len(rights)))
    while todo:
        i = max(todo, key=lambda j: (len(used[j]), len(adjacent[j]), -j))
        color = 0
        while color in used[i]:
            color += 1
        colors[i] = color
        todo.remove(i)
        for j in adjacent[i]:
            used[j].add(color)
    assert all(colors[i] != colors[j] for i in range(len(rights)) for j in adjacent[i])
    return max(colors) + 1


def square_density_numerator(bound, denominator=10**12, cutoff=100_000):
    squares = [p*p for p in prime_numbers(cutoff) if p > bound]
    finite = sum((denominator + sq - 1) // sq for sq in squares)
    return 2 * (finite + (denominator + cutoff - 1) // cutoff)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bound", type=int, default=43)
    parser.add_argument("--prefix", type=int, default=2)
    parser.add_argument("--squares", action="store_true")
    args = parser.parse_args()
    assert all(any(gcd((n-q)*(n-q+2), 1050) == 1 for q in FILES)
               for n in range(4, 1050, 6))
    for row, filename in FILES.items():
        rights = [int(q) for q in (BASE / filename).read_text().splitlines() if q.strip()]
        assert all(q % 1050 == row for q in rights) and len(set(rights)) == len(rights)
        floor = surviving_floor(rights, args.bound, args.prefix)
        print(f"{row}: {len(rights)} genuine rights, uniform lower bound {floor}", flush=True)
        if args.squares:
            colors = square_conflict_colors(rights, args.bound)
            independent = max(0, (floor + colors - 1) // colors)
            print(f"  square-conflict colors {colors}, separated rights at least {independent}", flush=True)
    if args.squares:
        print(f"per-candidate upper density <= {square_density_numerator(args.bound)}/1000000000000")


if __name__ == "__main__":
    main()
