"""Hybridize omitted residues of two aligned witnesses with a single-threaded MILP."""

from bisect import bisect_right
from collections import Counter
from math import isqrt
from pathlib import Path
import sys

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_array


def primes(limit):
    return [p for p in range(2, limit + 1) if all(p % q for q in range(2, isqrt(p) + 1))]


def main(a, b, output, seconds, radius, extra=None, flexible=0, pivot=0):
    first = list(map(int, a.read_text().split()))
    second = list(map(int, b.read_text().split()))
    reflected = [first[0] + first[-1] - x for x in reversed(first)]
    if len(set(reflected) & set(second)) > len(set(first) & set(second)):
        first = reflected
    assert (first[0], first[-1]) == (second[0], second[-1])
    possible = list(range(second[0], second[-1] + 1))
    mutable = []
    both = set(first) & set(second)
    for p in primes(3150):
        if p > len(possible):
            break
        if extra is not None and len({x % p for x in possible}) < p:
            continue
        holes_a = set(range(p)) - {x % p for x in first}
        holes_b = set(range(p)) - {x % p for x in second}
        overlap = holes_a & holes_b
        if extra is not None and (p == pivot or flexible and flexible <= p <= radius and overlap and p <= 700):
            mutable.append((p, sorted(holes_a | holes_b)))
        elif overlap and (p <= radius or len(overlap) == 1 and holes_a == holes_b):
            r = min(overlap)
            possible = [x for x in possible if x % p != r]
        elif not overlap or p <= 1000:
            mutable.append((p, sorted(holes_a | holes_b)))
        else:
            r = min(overlap)
            possible = [x for x in possible if x % p != r]

    assert set(first) | set(second) <= set(possible)
    mutable = [(p, holes) for p, holes in mutable if len({x % p for x in possible}) == p]
    if extra is not None:
        bridge_sites = {possible[i] for i in range(1, len(possible)-1) if possible[i+1]-possible[i-1] > 24}
        bridge_sites.update([possible[0], possible[-1]])
        expanded = []
        for p, holes in mutable:
            scores_a = Counter(x % p for x in first)
            scores_b = Counter(x % p for x in second)
            forbidden = {x % p for x in bridge_sites}
            ranked = sorted((min(scores_a[r], scores_b[r]), scores_b[r], scores_a[r], r)
                            for r in range(p) if r not in forbidden and r not in holes)
            expanded.append((p, sorted(set(holes) | {word[-1] for word in ranked[:extra]})))
        mutable = expanded
        forbidden_union = {p: set(holes) for p, holes in mutable}
        both = {x for x in possible if all(x % p not in rs for p, rs in forbidden_union.items())}
    n = len(possible)
    row_ids, columns, values = [], [], []
    low, high = [], []

    def add(terms, lo, hi):
        for column, coefficient in terms:
            row_ids.append(len(low))
            columns.append(column)
            values.append(coefficient)
        low.append(lo)
        high.append(hi)

    # With the same endpoints fixed by both parents, every internal window
    # of 24 integers must contain a survivor. Check only distinct windows
    # starting immediately after a possible site, skipping shared anchors.
    cut_count = 0
    for i, x in enumerate(possible):
        if x + 24 >= possible[-1]:
            break
        stop = bisect_right(possible, x + 24)
        if any(possible[j] in both for j in range(i + 1, stop)):
            continue
        add(((j, 1) for j in range(i + 1, stop)), 1, np.inf)
        cut_count += 1

    variable_count = n
    for p, holes in mutable:
        group = []
        for r in holes:
            y = variable_count
            variable_count += 1
            group.append(y)
            for i, x in enumerate(possible):
                if x % p == r:
                    add([(i, 1), (y, 1)], -np.inf, 1)
        add(((y, 1) for y in group), 1, 1)

    # Fixed parent coordinates appear automatically under every allowed
    # combination, hence fixing their corresponding indicators is safe.
    bounds = np.zeros(variable_count)
    for i, x in enumerate(possible):
        if x in both:
            bounds[i] = 1
    c = np.zeros(variable_count)
    c[:n] = -1
    integrality = np.zeros(variable_count)
    integrality[n:] = 1
    matrix = coo_array((values, (row_ids, columns)), shape=(len(low), variable_count)).tocsc()
    print(f'sites={n} shared={len(both)} prime_groups={len(mutable)} choices={variable_count-n} gap_cuts={cut_count}', flush=True)
    result = milp(c, integrality=integrality, bounds=Bounds(bounds, 1),
                  constraints=LinearConstraint(matrix, low, high),
                  options={'time_limit': seconds, 'threads': 1, 'disp': True})
    print(f'status={result.status} objective={result.fun} bound={getattr(result, "mip_dual_bound", None)}', flush=True)
    if result.x is not None:
        witness = [x for i, x in enumerate(possible) if result.x[i] > .5]
        output.write_text(''.join(f'{x}\n' for x in witness), newline='\n')
        print(f'Wrote witness with {len(witness)} points')
        return len(witness)
    return 0


if __name__ == '__main__':
    main(Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]),
         int(sys.argv[6]) if len(sys.argv) > 6 else None, int(sys.argv[7]) if len(sys.argv) > 7 else 0,
         int(sys.argv[8]) if len(sys.argv) > 8 else 0)
