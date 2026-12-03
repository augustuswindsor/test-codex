"""Compare the two A208243 computations and verify the published tables."""

import argparse
import csv
from pathlib import Path

from audit_runs import trial_prime


FIRST = 3
LIMIT = 100_000_000_000
CHUNK = 10_000_000_000
Q_CAP = 100_000
COUNT = ("q", "count")
MAIN = (*COUNT, "first_n", "last_n")
MAXIMUM = ("n", "q", "p")
PARTS = ("first_n", "last_n", "q", "count", "first_hit", "last_hit")


def read_tsv(path, fields):
    with path.open(encoding="utf-8-sig", newline="") as stream:
        rows = csv.reader(stream, delimiter="\t")
        if tuple(next(rows, ())) != fields:
            raise ValueError(f"Unexpected columns in {path}")
        values = [tuple(map(int, row)) for row in rows]
    if any(len(row) != len(fields) for row in values):
        raise ValueError(f"Malformed row in {path}")
    return values


def write_tsv(path, fields, rows):
    with path.open("w", encoding="ascii", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(fields)
        writer.writerows(rows)


def by_q(rows):
    table = {row[0]: row[1:] for row in rows}
    if len(table) != len(rows) or list(table) != sorted(table):
        raise ValueError("Expected one row per q in increasing order")
    return table


def ranges(limit, chunk):
    return [(FIRST, min(chunk, limit)), *[(n, min(n + chunk - 1, limit))
            for n in range(chunk + 1, limit + 1, chunk)]]


def candidates_from(path):
    candidates = [int(line) for line in path.read_text(encoding="ascii").splitlines()]
    if (not candidates or candidates != sorted(set(candidates))
            or any(q < 2 or q > Q_CAP or q % 2 for q in candidates)):
        raise ValueError("Expected a sorted list of distinct, positive even q values")
    return candidates


def validate_point(n, q, p, candidates):
    if q not in candidates or not (p == 2 * n - 1 - q and trial_prime(p)):
        raise ValueError(f"Invalid witness at n={n}")
    if any(trial_prime(2 * n - 1 - r) for r in candidates if r < q):
        raise ValueError(f"q is not minimal at n={n}")


def compare(candidates, parts, main, independent, maxima, limit):
    """Rebuild totals from consecutive intervals, then compare every q."""
    allowed = set(candidates)
    combined = {}
    end = FIRST - 1
    expected_total = limit - FIRST + 1
    for lo, hi, rows in parts:
        if lo != end + 1 or hi < lo:
            raise ValueError(f"Gap or overlap at {lo}..{hi}")
        interval = by_q(rows)
        if sum(row[0] for row in interval.values()) != hi - lo + 1:
            raise ValueError(f"Incomplete partition at {lo}..{hi}")
        for q, (count, a, b) in interval.items():
            if (q not in allowed or not lo <= a <= b <= hi or not 1 <= count <= b - a + 1
                    or (count == 1) != (a == b)):
                raise ValueError(f"Invalid count or extrema for q={q} at {lo}..{hi}")
            prior, prev_first, prev_last = combined.get(q, (0, a, b))
            combined[q] = (prior + count, min(prev_first, a), max(prev_last, b))
        end = hi
    if end != limit or combined != by_q(main):
        raise ValueError("The interval tables do not reproduce the main total")
    expected_independent = fill_zeros(candidates, main)
    if expected_independent != independent or sum(c for _, c in independent) != expected_total:
        raise ValueError("The complete frequency tables disagree")

    q_max = max(combined)
    count, first_hit, last_hit = combined[q_max]
    if (len(maxima) != count or maxima != sorted(set(maxima))
            or maxima[0][0] != first_hit or maxima[-1][0] != last_hit
            or any(q != q_max or not FIRST <= n <= limit for n, q, _ in maxima)
            or len({n for n, _, _ in maxima}) != count):
        raise ValueError("The two sets of maximum positions disagree")
    for n, q, p in maxima:
        validate_point(n, q, p, candidates)

    # The first occurrence of a q is its only chance to set a strict record.
    first_occurrences = sorted((a, q) for q, (_, a, _) in combined.items())
    if len({a for a, _ in first_occurrences}) != len(first_occurrences):
        raise ValueError("Two q values claim the same first occurrence")
    records = []
    previous = 0
    for n, q in first_occurrences:
        if q > previous:
            p = 2 * n - 1 - q
            validate_point(n, q, p, candidates)
            records.append((n, q, p))
            previous = q
    print(f"{len(candidates)} frequencies match ({len(main)} nonzero). "
          f"{len(parts)} intervals cover {expected_total:,} indices; 0 uncovered.")
    print(f"Maximum least q = {q_max:,}, attained at {maxima}. {len(records)} strict records.")
    return records


def fill_zeros(candidates, main):
    positive = {q: count for q, count, _, _ in main}
    if not positive.keys() <= set(candidates):
        raise ValueError("Main table contains a q outside the independently generated candidate list")
    return [(q, positive.get(q, 0)) for q in candidates]


def parts_from_table(path):
    grouped = {}
    for lo, hi, q, count, a, b in read_tsv(path, PARTS):
        grouped.setdefault((lo, hi), []).append((q, count, a, b))
    return [(lo, hi, rows) for (lo, hi), rows in grouped.items()]


def public_tables(directory):
    candidates = candidates_from(directory / "candidates-100000.txt")
    main = read_tsv(directory / "main-histogram.tsv", MAIN)
    independent = read_tsv(directory / "independent-histogram.tsv", COUNT)
    maxima = read_tsv(directory / "max-positions.tsv", MAXIMUM)
    parts = parts_from_table(directory / "interval-histograms.tsv")
    records = compare(candidates, parts, main, independent, maxima, LIMIT)
    if records != read_tsv(directory / "least-q-records.tsv", MAXIMUM):
        raise ValueError("The published strict records disagree")


def reproduced_tables(directory, limit, chunk):
    candidates = candidates_from(directory / "candidates-100000.txt")
    main = read_tsv(directory / "main" / f"histogram-{limit}.tsv", MAIN)
    independent = read_tsv(directory / "independent" / "combined-q-counts.tsv", COUNT)
    maxima = read_tsv(directory / "independent" / "combined-max-positions.tsv", MAXIMUM)
    parts = []
    for lo, hi in ranges(limit, chunk):
        primary = read_tsv(directory / "main" / f"range-{lo}-{hi}.tsv", MAIN)
        secondary = read_tsv(directory / "independent" / f"range-{lo}-{hi}-q-counts.tsv", COUNT)
        if fill_zeros(candidates, primary) != secondary:
            raise ValueError(f"The two frequency tables disagree at {lo}..{hi}")
        parts.append((lo, hi, primary))
    return compare(candidates, parts, main, independent, maxima, limit)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run", type=Path, help="Output directory from reproduce.py")
    parser.add_argument("--limit", type=int, default=LIMIT)
    parser.add_argument("--chunk", type=int, default=CHUNK)
    args = parser.parse_args()
    if args.run:
        reproduced_tables(args.run, args.limit, args.chunk)
    else:
        public_tables(Path(__file__).resolve().parents[1] / "data")


if __name__ == "__main__":
    main()
