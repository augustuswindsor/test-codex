"""Replay the 8,350 diameter exclusion and derive the 163 mandatory coordinates."""

import argparse
from io import BytesIO
from math import isqrt
from pathlib import Path
import re
import tarfile

from prior_data import inputs


TARGET = 1018
GAP = 20
MIN_DIAMETER = 8350
DEPTH = 8


def primes(limit):
    return tuple(p for p in range(2, limit + 1) if all(p % q for q in range(2, isqrt(p) + 1)))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def archive_rows(archive, rows, bound):
    completed = set()
    with tarfile.open(fileobj=BytesIO(archive), mode='r:gz') as tar:
        for member in tar:
            if not member.isfile() or not member.name.endswith('.log'):
                continue
            source = tar.extractfile(member)
            for row, size, best, _ in re.findall(rb'^DONE_ROW (\d+) size (\d+) best (\d+) visits (\d+)', source.read(), re.M):
                row, size, best = int(row), int(size), int(best)
                require(0 <= row < len(rows) and len(rows[row]) == size and best == bound,
                        f'Inconsistent completion record for row {row}')
                completed.add(row)
    return completed


def split(host):
    part = []
    for site in host:
        if part and site - part[-1] > GAP:
            yield part
            part = []
        part.append(site)
    if part:
        yield part


def mandatory(host, minimum_span=0):
    return {host[i] for i in range(1, len(host) - 1)
            if host[i + 1] - host[i - 1] > GAP
            and (i < TARGET or host[i - 1] - host[0] < minimum_span)
            and (len(host) - i - 1 < TARGET or host[-1] - host[i + 1] < minimum_span)}


def residue_children(host, p):
    occupied = {x % p for x in host}
    if len(occupied) < p:
        return None
    illegal = {x % p for x in mandatory(host)}
    return (part for r in range(p) if r not in illegal
            for part in split(x for x in host if x % p != r)
            if len(part) >= TARGET)


def trim_short_windows(host):
    # A short target-point set lies between the first and last short
    # consecutive target-point windows of its current containing host.
    first = last = None
    for i in range(len(host) - TARGET + 1):
        j = i + TARGET - 1
        if host[j] - host[i] < MIN_DIAMETER:
            if first is None:
                first = i
            last = j
    return host[first:last + 1] if first is not None else []


class ShortSetCheck:
    def __init__(self):
        self.visits = 0

    def excluded(self, host, moduli, depth):
        self.visits += 1
        host = trim_short_windows(host)
        if not host:
            return True
        if not depth:
            return False
        best = None
        for p in moduli:
            options = residue_children(host, p)
            if options is None:
                continue
            pieces = [piece for child in options if (piece := trim_short_windows(child))]
            if not pieces:
                return True
            rank = (len(pieces), sum(len(piece) - TARGET for piece in pieces), p)
            if best is None or rank < best:
                best, chosen, children = rank, p, pieces
        if best is None:
            return False
        rest = tuple(p for p in moduli if p != chosen)
        return all(self.excluded(child, rest, depth - 1) for child in children)


def verify(data, artifact_root):
    rows = [list(map(int, line.split())) for line in data['front33.txt'].splitlines()]
    require(len(rows) == len({tuple(row) for row in rows}) == 813, 'Unexpected frontier')
    require(all(row[0] == 0 and all(0 < b - a <= GAP for a, b in zip(row, row[1:])) for row in rows),
            'A frontier row is not sorted and connected')
    complete = archive_rows(data['beauty-receipts-1430.tar.gz'], rows, 1017)
    residual = archive_rows(data['astra-residual-1022.tar.gz'], rows, 1022)
    require(len(complete) == 783 and len(residual) == 30 and not complete & residual
            and complete | residual == set(range(len(rows))), 'The inherited row partition did not validate')
    parent = set(map(int, data['host33.txt'].split()))
    witness = set(map(int, data['W.txt'].split()))
    require(len(parent) == 1457 and len(witness) == 1017 and witness <= parent, 'Invalid parent or witness')
    possible_sites = set()
    mandatory_sites = None
    min_mandatory = []
    trial_primes = tuple(p for p in primes(137) if p >= 53)
    for i in sorted(residual):
        row = rows[i]
        require(row[-1] == max(parent) - min(parent) == 8846 and min(parent) == 0, 'Unexpected host span')
        reflected = [row[-1] - x for x in reversed(row)]
        require((set(row) <= parent) != (set(reflected) <= parent), f'Row {i} has no unique orientation')
        host = row if set(row) <= parent else reflected
        check = ShortSetCheck()
        require(check.excluded(host, trial_primes, DEPTH), f'Row {i} has an unresolved short-pattern branch')
        fixed = mandatory(host, MIN_DIAMETER)
        mandatory_sites = fixed if mandatory_sites is None else mandatory_sites & fixed
        min_mandatory.append(len(fixed))
        possible_sites.update(host)
        print(f'{i:3}  short patterns excluded  visits={check.visits:4}  mandatory={len(fixed)}', flush=True)
    require(len(mandatory_sites) == 163 and mandatory_sites <= witness, 'Unexpected mandatory coordinates')
    require(len(possible_sites) == 1241, 'Unexpected coordinate union')
    missing = []
    for p in primes(47):
        classes = set(range(p)) - {x % p for x in mandatory_sites}
        require(len(classes) == 1, f'Prime {p} lacks a unique possible omitted residue')
        missing.append((p, classes.pop()))
    for name, sites in [('mandatory-sites.txt', mandatory_sites), ('available-sites.txt', possible_sites)]:
        printed = ' '.join(map(str, sorted(sites))) + '\n'
        require((artifact_root / name).read_text() == printed, f'Packaged coordinates differ in {name}')
    print(f'All 30 residual rows exclude diameter < {MIN_DIAMETER}; diameter <= {max(possible_sites) - min(possible_sites)}.')
    print(f'{len(mandatory_sites)} shared mandatory coordinates; {min(min_mandatory)}-{max(min_mandatory)} per row.')
    print(f'{len(possible_sites)} available coordinates in their union.')
    print(f'Unique omitted residue pairs (prime, residue): {missing}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--data', type=Path, default=Path('prior-data'))
    args = parser.parse_args()
    verify(inputs(args.data), Path(__file__).resolve().parent)
