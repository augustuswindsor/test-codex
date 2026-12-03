"""Find practical pairs by exact, finite subset sums of the distinct divisors."""

from hashlib import sha256
from pathlib import Path
import argparse
import json
from time import perf_counter


def divisors_through(limit: int) -> list[list[int]]:
    divisors: list[list[int]] = [[] for _ in range(limit + 1)]
    for divisor in range(1, limit + 1):
        for multiple in range(divisor, limit + 1, divisor):
            divisors[multiple].append(divisor)
    return divisors


def practical(value: int, divisors: list[int]) -> bool:
    # Bit j means that some subset of divisors sums exactly to j.
    wanted = (1 << (value + 1)) - 1
    sums = 1
    for divisor in divisors:
        sums |= (sums << divisor) & wanted
    return sums == wanted


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    if args.limit < 2:
        parser.error("limit must be at least 2")

    started = perf_counter()
    divisors = divisors_through(args.limit + 2)
    flags = [False] + [practical(n, divisors[n]) for n in range(1, args.limit + 3)]
    candidates = [q for q in range(1, args.limit + 1) if flags[q] and flags[q + 2]]
    output = "".join(f"{q}\n" for q in candidates).encode("ascii")
    args.output.write_bytes(output)
    result = {
        "q_limit": args.limit,
        "integer_checks": args.limit + 2,
        "practical_integers": sum(flags),
        "candidate_count": len(candidates),
        "all_candidates_even": all(q % 2 == 0 for q in candidates),
        "first_candidates": candidates[:20],
        "last_candidate": candidates[-1] if candidates else None,
        "candidates_sha256": sha256(output).hexdigest(),
        "elapsed_seconds": perf_counter() - started,
    }
    args.output.with_suffix(".json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
