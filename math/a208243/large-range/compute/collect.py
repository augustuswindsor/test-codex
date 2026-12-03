"""Verify interval coverage and combine ordered histograms of the least usable q."""

from pathlib import Path
import csv
import re
import subprocess
import sys


def read_hist(path):
    with Path(path).open(encoding="utf-8-sig", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    out = {int(row["q"]): (int(row["count"]), int(row["first_n"]), int(row["last_n"])) for row in rows}
    if len(out) != len(rows) or any(c < 1 or a > b for c, a, b in out.values()):
        raise ValueError(f"invalid histogram {path}")
    return out


def combine(intervals):
    end = 2
    out = {}
    for first, last, hist in intervals:
        if first != end+1 or sum(c for c, _, _ in hist.values()) != last-first+1:
            raise ValueError(f"interval coverage failed for {first}..{last}")
        for q, (c, a, b) in hist.items():
            if a < first or b > last or (c == 1) != (a == b):
                raise ValueError(f"bad extrema for q={q} in {first}..{last}")
            prior = out.get(q, (0, a, b))
            out[q] = (prior[0]+c, min(prior[1], a), max(prior[2], b))
        end = last
    return out


def save(hist, path):
    with Path(path).open("w", encoding="utf-8", newline="\n") as stream:
        stream.write("q\tcount\tfirst_n\tlast_n\n")
        for q, (count, first, last) in sorted(hist.items()):
            stream.write(f"{q}\t{count}\t{first}\t{last}\n")


def run(binary, first, last, cap, path):
    proc = subprocess.run([str(Path(binary).resolve()), str(last), str(cap), str(path), str(first)],
                          capture_output=True, text=True, check=True)
    header = dict(re.findall(r"(\w+)=(\d+)", proc.stdout.splitlines()[0]))
    if [int(header[x]) for x in ("first_n", "last_n", "represented", "unrepresented")] != [first, last, last-first+1, 0]:
        raise ValueError(f"unverified range {first}..{last}")
    path.with_suffix(".log").write_text(proc.stdout, encoding="utf-8")
    print(proc.stdout.strip(), flush=True)
    return first, last, read_hist(path)


def main():
    if len(sys.argv) != 5:
        raise SystemExit("Usage: python collect.py EXECUTABLE LIMIT CHUNK_SIZE Q_CAP")
    binary, limit, chunk, cap = sys.argv[1], *map(int, sys.argv[2:])
    intervals = []
    for first in [3, *range(chunk+1, limit+1, chunk)]:
        last = min(chunk if first == 3 else first+chunk-1, limit)
        intervals.append(run(binary, first, last, cap, Path(f"range-{first}-{last}.tsv")))
    save(combine(intervals), f"histogram-{limit}.tsv")


if __name__ == "__main__":
    main()
