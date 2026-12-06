"""Certify how many short-pattern anchors survive arbitrary prescribed prime classes."""

from argparse import ArgumentParser
from array import array
from functools import cache
from itertools import combinations
from math import gcd, isqrt


def small_odd_factors(limit):
    table = array("H", [0]) * ((limit + 1) // 2)
    for p in range(3, isqrt(limit) + 1, 2):
        if not table[p // 2]:
            for i in range(p * p // 2, len(table), p):
                if not table[i]:
                    table[i] = p
    return table


def factor_counter(n, table):
    factors = []
    while not n % 2:
        factors.append(2)
        n //= 2
    while n > 1:
        p = table[n // 2] or n
        factors.append(p)
        n //= p
    return factors


def prime_masks(anchors, factors):
    # Two different anchors can meet one target residue only if the prime
    # divides their difference or that difference plus or minus two.
    relevant = {11, 13, 17}
    for a, b in combinations(anchors, 2):
        gap = b - a
        for d in (gap, gap - 2, gap + 2):
            relevant.update(factors(d))
    prime_rows = {}
    for p in sorted(relevant):
        if p <= 7:
            continue
        buckets = {}
        for i, q in enumerate(anchors):
            residue = q % p
            buckets[residue] = buckets.get(residue, 0) | 1 << i
        masks = {mask | buckets.get((r + sign) % p, 0) for r, mask in buckets.items()
                 for sign in (-2, 2)}
        # A nonzero hit set occurs at a target congruent to one of these
        # anchors, or two below one. Empty target classes may also occur.
        prime_rows[p] = sorted(masks, key=int.bit_count, reverse=True)
    return prime_rows


def mask_cost(masks, survivors):
    cap = 0
    for mask in masks:
        if mask.bit_count() <= cap:
            break
        cap = max(cap, (mask & survivors).bit_count())
    return cap


def adaptive(survivors, remaining, possible, untracked, goal, depth):
    if survivors.bit_count() < goal:
        return False
    if not remaining:
        return True
    costs = sorted(((mask_cost(masks, survivors), p) for p, masks in possible.items()),
                   reverse=True)
    largest = sorted([u for u, p in costs] + [untracked] * remaining, reverse=True)
    if survivors.bit_count() - sum(largest[:remaining]) >= goal:
        return True
    if not depth or not costs or costs[0][0] <= 1:
        return False
    _, chosen = costs[0]
    others = {p: masks for p, masks in possible.items() if p != chosen}
    if not adaptive(survivors, remaining, others, untracked, goal, depth - 1):
        return False
    children = {survivors & ~mask for mask in possible[chosen]}
    return all(adaptive(child, remaining - 1, others, untracked, goal, depth - 1)
               for child in sorted(children, key=int.bit_count))


def lower_bounds(anchors, factors, split_count, max_k, detailed, target_k, goal, depth):
    if not anchors:
        return [0] * (max_k + 1), not goal
    rows = prime_masks(anchors, factors)
    split = (11, 13, 17)[:split_count]
    for p in split:
        assert p in rows
    ranked = sorted((masks[0].bit_count(), p) for p, masks in rows.items() if p not in split)
    monitored = {p: rows[p] for _, p in ranked[-detailed:]}
    threshold = max([1] + [cost for cost, p in ranked if p not in monitored])
    lower = [len(anchors)] * (max_k + 1)
    full = (1 << len(anchors)) - 1
    nodes = {(0, full)}
    for p in split:
        children = set(nodes)
        for used, survivors in nodes:
            for mask in rows[p]:
                children.add((used + 1, survivors & ~mask))
        nodes = children
    for used, survivors in nodes:
        caps = [threshold] * max_k
        for masks in monitored.values():
            caps.append(mask_cost(masks, survivors))
        caps.sort(reverse=True)
        remaining = survivors.bit_count()
        for k in range(used, max_k + 1):
            lower[k] = min(lower[k], max(0, remaining))
            if k < max_k:
                remaining -= caps[k - used]
    ok = not goal or lower[target_k] >= goal or all(
        adaptive(s, target_k - used, monitored, threshold, goal, depth)
        for used, s in sorted(nodes, key=lambda entry: entry[1].bit_count())
        if used <= target_k)
    if ok:
        for k in range(target_k + 1):
            lower[k] = max(lower[k], goal)
    return lower, ok


def main():
    parser = ArgumentParser()
    parser.add_argument("bank")
    parser.add_argument("targets", type=int, choices=(2, 3))
    parser.add_argument("position", choices=("start", "forward", "any"))
    parser.add_argument("--limit", type=int, default=160)
    parser.add_argument("--split", type=int, default=2, choices=range(4))
    parser.add_argument("--tracked", type=int, default=35)
    parser.add_argument("--max-k", type=int, default=20)
    parser.add_argument("--goal-k", type=int, default=0)
    parser.add_argument("--goal", type=int, default=0)
    parser.add_argument("--depth", type=int, default=4)
    args = parser.parse_args()
    if min(args.limit, args.tracked, args.max_k) < 1 or not 0 <= args.goal_k <= args.max_k:
        raise ValueError("all numerical bounds must be positive")
    with open(args.bank, encoding="ascii") as f:
        starts = [int(line) for line in f]
    assert starts and starts == sorted(set(starts))
    centers = sorted({q + 6 * j for q in starts for j in range(args.targets + 1)})
    table = small_odd_factors(max(centers) + 3)
    for n in centers:
        assert n % 6 == 5
        assert len(factor_counter(n, table)) == 1 and len(factor_counter(n + 2, table)) <= 2

    @cache
    def factors(d):
        return tuple({p for p in factor_counter(d, table) if p > 7})

    if args.position == "start":
        offsets = (0,)
    elif args.position == "forward":
        offsets = range(0, 6 * (args.targets - 1), 6)
    else:
        offsets = range(0, 6 * args.targets, 6)
    bank = sorted({q + t for q in starts for t in offsets})
    collective = [len(bank)] * (args.max_k + 1)
    seen = {}
    all_ok = True
    print("starts", len(starts), "anchor_bank", len(bank), "targets", args.targets,
          "position", args.position, "per_wheel_cap", args.limit,
          "split", args.split, "tracked", args.tracked, "goal_k", args.goal_k,
          "goal", args.goal, "depth", args.depth, flush=True)
    for b in range(4, 210, 6):
        eligible = tuple(q for q in bank if gcd((b - q) * (b - q + 2), 210) == 1)[:args.limit]
        if eligible not in seen:
            seen[eligible] = lower_bounds(eligible, factors, args.split, args.max_k, args.tracked,
                                          args.goal_k, args.goal, args.depth)
        lower, ok = seen[eligible]
        all_ok = all_ok and ok
        print(b, *lower, sep="\t", flush=True)
        collective = [min(x, y) for x, y in zip(collective, lower)]
    print("minimum", *collective, sep="\t")
    if args.goal:
        print("adaptive_proved", int(all_ok))


if __name__ == "__main__":
    main()
