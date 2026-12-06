"""Check attained upper examples on the old small bank; optionally seek smaller ones."""

from argparse import ArgumentParser
from math import prod
from random import Random

from ShortRightClusters import build_bank, primes_to


ELEVEN = [(5, 1), (7, 2), (11, 2), (13, 1), (17, 5), (19, 5),
          (23, 1), (29, 16), (31, 26), (37, 28), (47, 2)]
FIFTEEN = [(5, 1), (7, 2), (11, 2), (13, 10), (17, 5), (19, 7), (23, 6),
           (29, 26), (31, 17), (41, 8), (43, 28), (47, 2), (53, 18),
           (61, 15), (73, 8)]


def direct(points, path):
    return [q for q in points if all((r-q)*(r-q+2) % p for p, r in path)]


def search(points, slots, restarts):
    rng = Random(390611 + slots)
    flags = primes_to(200)
    rows = {}
    for p in range(5, 200, 2):
        if not flags[p//2]:
            continue
        residues = [0]*p
        for i, q in enumerate(points):
            residues[q % p] |= 1 << i
        rows[p] = [a | residues[(r+2) % p] for r, a in enumerate(residues)]
    full = (1 << len(points))-1

    def best_next(partial):
        remaining = full
        for p, r in partial:
            remaining &= ~rows[p][r]
        used = {p for p, _ in partial}
        best = (remaining.bit_count()+1, -1, -1)
        for p, masks in rows.items():
            if p in used:
                continue
            for r, hit in enumerate(masks):
                candidate = ((remaining & ~hit).bit_count(), p, r)
                if candidate < best:
                    best = candidate
        return best

    opt = (FIFTEEN if slots >= 15 else ELEVEN)[:slots]
    while len(opt) < slots:
        _, p, r = best_next(opt)
        opt.append((p, r))
    best_count = len(direct(points, opt))
    for restart in range(restarts):
        path = opt.copy()
        if restart:
            for i in rng.sample(range(slots), rng.randint(2, 4)):
                p, _ = path[i]
                path[i] = (p, rng.randrange(p))
        while True:
            changed = False
            order = list(range(slots))
            rng.shuffle(order)
            for i in order:
                before = path[i]
                partial = path[:i]+path[i+1:]
                _, p, r = best_next(partial)
                path[i] = (p, r)
                changed |= path[i] != before
            if not changed:
                break
        actual = len(direct(points, path))
        if actual < best_count:
            opt, best_count = path, actual
    return best_count, sorted(opt)


def main():
    parser = ArgumentParser()
    parser.add_argument("--search", type=int, default=0)
    parser.add_argument("--restarts", type=int, default=8)
    args = parser.parse_args()
    points = build_bank(1_750_000, 5, [0])
    assert len(points) == 3259 and points[-1] == 1749611
    assert len(direct(points, ELEVEN)) == 48
    assert len(direct(points, FIFTEEN)) == 22
    print("original_eleven", len(direct(points, ELEVEN)), "modulus", prod(p for p, _ in ELEVEN))
    print("old_fifteen", len(direct(points, FIFTEEN)), "modulus", prod(p for p, _ in FIFTEEN))
    larger = build_bank(5_000_000, 5, [0])
    assert len(larger) == 7265 and larger[-1] == 4998941
    print("larger_bank", len(larger), "max", larger[-1])
    if args.search:
        if not 4 <= args.search <= 25 or not 0 < args.restarts <= 200:
            raise ValueError("choose 4 to 25 slots and at most 200 restarts")
        count, path = search(points, args.search, args.restarts)
        print("slots", args.search, "remaining", count, "path", path)
        print("survivors", *direct(points, path))


if __name__ == "__main__":
    main()
