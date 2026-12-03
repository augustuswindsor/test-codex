"""Check interval coverage and combine independently screened consecutive runs."""

import argparse
import csv
import hashlib
import json
from math import isqrt
from pathlib import Path


def read_table(path: Path) -> list[tuple[int, ...]]:
    with path.open(newline="") as stream:
        reader = csv.reader(stream, delimiter="\t")
        next(reader)
        return [tuple(map(int, row)) for row in reader]


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def trial_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def validate_run(prefix: Path, candidates: list[int]) -> tuple:
    summary_path = Path(str(prefix) + "-summary.json")
    counts_path = Path(str(prefix) + "-q-counts.tsv")
    maxima_path = Path(str(prefix) + "-max-positions.tsv")
    meta = json.loads(summary_path.read_text())
    counts = dict(read_table(counts_path))
    maxima = read_table(maxima_path)
    assert list(counts) == candidates, f"{prefix}: incorrect candidate list"
    assert meta["tested"] == meta["last_n"] - meta["first_n"] + 1
    assert meta["tested"] == meta["covered"] + meta["uncovered"]
    assert sum(counts.values()) == meta["covered"]
    qmax = max((q for q, count in counts.items() if count), default=0)
    assert meta["maximum_minimum_q"] == qmax
    assert len(maxima) == meta["maximum_count"] == counts.get(qmax, 0)
    assert maxima == sorted(set(maxima))
    for n, q, p in maxima:
        assert meta["first_n"] <= n <= meta["last_n"]
        assert q == qmax and p == 2 * n - 1 - q and trial_prime(p)
        assert not any(trial_prime(2 * n - 1 - earlier) for earlier in candidates if earlier < q)
    return meta, counts, maxima, {
        "summary": digest(summary_path),
        "q_counts": digest(counts_path),
        "max_positions": digest(maxima_path),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidates", type=Path)
    parser.add_argument("output_prefix", type=Path)
    parser.add_argument("parts", nargs="+", type=Path)
    args = parser.parse_args()
    candidates = [int(row) for row in args.candidates.read_text().splitlines()]
    cap = 0
    first_n = 3
    counts = dict.fromkeys(candidates, 0)
    maximum = 0
    maxima = []
    elapsed = 0.0
    uncovered = 0
    details = []
    for prefix in args.parts:
        meta, tally, achieved, hashes = validate_run(prefix, candidates)
        assert meta["first_n"] == (cap + 1 if cap else first_n), f"Gap or overlap at {prefix}"
        cap = meta["last_n"]
        elapsed += meta["elapsed_seconds"]
        uncovered += meta["uncovered"]
        for q in candidates:
            counts[q] += tally[q]
        shard_max = meta["maximum_minimum_q"]
        if shard_max > maximum:
            maximum, maxima = shard_max, achieved
        elif shard_max == maximum:
            maxima.extend(achieved)
        details.append({"prefix": prefix.as_posix(), "first_n": meta["first_n"],
                        "last_n": cap, "sha256": hashes})

    result = {
        "first_n": first_n,
        "last_n": cap,
        "tested": cap - first_n + 1,
        "covered": sum(counts.values()),
        "uncovered": uncovered,
        "candidate_sha256": digest(args.candidates),
        "maximum_minimum_q": maximum,
        "maximum_count": len(maxima),
        "not_covered_if_q_limit_10000": uncovered + sum(c for q, c in counts.items() if q > 10000),
        "elapsed_seconds": round(elapsed, 3),
        "parts": details,
    }
    assert result["tested"] == result["covered"] + uncovered
    out = str(args.output_prefix)
    Path(out + "-q-counts.tsv").write_bytes(
        ("q\tcount\n" + "".join(f"{q}\t{c}\n" for q, c in counts.items())).encode("ascii")
    )
    Path(out + "-max-positions.tsv").write_bytes(
        ("n\tq\tp\n" + "".join(f"{n}\t{q}\t{p}\n" for n, q, p in maxima)).encode("ascii")
    )
    Path(out + "-summary.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({k: v for k, v in result.items() if k != "parts"}))
    print("Maximum positions:", maxima)


if __name__ == "__main__":
    main()
