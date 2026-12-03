"""Make connected hosts by fixing specific residues omitted by a valid base set."""

from math import isqrt
from pathlib import Path
import sys


def primes(limit):
    return [p for p in range(2, limit + 1) if all(p % q for q in range(2, isqrt(p) + 1))]


def component(sites, anchor):
    i = sites.index(anchor)
    lo = hi = i
    while lo > 0 and sites[lo] - sites[lo - 1] <= 24:
        lo -= 1
    while hi + 1 < len(sites) and sites[hi + 1] - sites[hi] <= 24:
        hi += 1
    return sites[lo:hi+1]


def freeze(witness, cutoffs, output):
    assert witness == sorted(set(witness))
    assert max(b - a for a, b in zip(witness, witness[1:])) <= 24
    sites = list(range(witness[0] - 3000, witness[-1] + 3001))
    choices = {p: min(set(range(p)) - {x % p for x in witness}) for p in primes(max(cutoffs))}
    with output.open('w', newline='\n') as f:
        for i, cutoff in enumerate(cutoffs):
            host = component([x for x in sites if all(x % p != r for p, r in choices.items() if p <= cutoff)],
                             witness[0])
            assert set(witness) <= set(host)
            print(f'row={i} through-prime={cutoff} size={len(host)} span={host[-1] - host[0]}')
            f.write(' '.join(map(str, host)) + '\n')


if __name__ == '__main__':
    w = list(map(int, Path(sys.argv[1]).read_text().split()))
    freeze(w, list(map(int, sys.argv[3:])), Path(sys.argv[2]))
