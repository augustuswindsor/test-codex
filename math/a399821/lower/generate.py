"""Generate a self-contained Lean certificate for a bounded-gap admissible list."""

import argparse
from hashlib import sha256
from math import isqrt, prod
from pathlib import Path
import re


def read_witness(path: Path, gap: int) -> tuple[list[int], str, int]:
    data = path.read_bytes()
    tokens = data.decode("utf-8-sig").split()
    if not tokens or any(not re.fullmatch("[0-9]+", token) for token in tokens):
        raise ValueError("expected a nonempty whitespace-separated list of natural numbers")
    points = [int(token) for token in tokens]
    gaps = [right - left for left, right in zip(points, points[1:])]
    if any(step <= 0 for step in gaps):
        raise ValueError("points must already be in strictly increasing order")
    largest_gap = max(gaps, default=0)
    if largest_gap > gap:
        raise ValueError(f"found gap {largest_gap}, greater than the requested bound {gap}")
    return points, sha256(data).hexdigest(), largest_gap


def smallest_factors(bound: int) -> list[int]:
    sieve = list(range(bound + 1))
    for p in range(2, isqrt(bound) + 1):
        if sieve[p] == p:
            for composite in range(p * p, bound + 1, p):
                if sieve[composite] == composite:
                    sieve[composite] = p
    return sieve


def modulus_certificate(points: list[int]) -> tuple[int, int, list[tuple[int, int]], int]:
    factors = smallest_factors(max(2, len(points)))
    omitted = {}
    for p in range(2, len(factors)):
        if factors[p] != p:
            continue
        used = {x % p for x in points}
        residue = next((r for r in range(p) if r not in used), None)
        if residue is None:
            raise ValueError(f"the list covers every residue modulo {p}")
        omitted[p] = residue
    modulus = prod(omitted)
    shift = 0
    for p, residue in omitted.items():
        other_factors = modulus // p
        shift -= residue * other_factors * pow(other_factors, -1, p)
    rows = [(0, 0), (0, 0)]
    for p in range(2, len(points) + 1):
        if p in omitted:
            rows.append((0, omitted[p]))
        else:
            divisor = factors[p]
            rows.append((divisor, p // divisor))
    return modulus, shift % modulus, rows, sum(p <= len(points) for p in omitted)


def product_inverse(block: list[int], modulus: int, shift: int) -> int:
    result = 1
    for point in block:
        result = result * (shift + point) % modulus
    return pow(result, -1, modulus)


def lean_list(items: list[str], per_line: int = 12) -> str:
    lines = [
        "  " + ", ".join(items[start : start + per_line])
        for start in range(0, len(items), per_line)
    ]
    return "[\n" + ",\n".join(lines) + "\n]" if items else "[]"


def certificate(
    points: list[int],
    modulus: int,
    shift: int,
    rows: list[tuple[int, int]],
    gap: int,
    block_size: int,
    name: str,
    digest: str,
) -> str:
    blocks = [points[start : start + block_size] for start in range(0, len(points), block_size)]
    block_names = [f"block{index:03}" for index in range(len(blocks))]
    row_blocks = [rows[start : start + block_size] for start in range(0, len(rows), block_size)]
    row_names = [f"row{index:03}" for index in range(len(row_blocks))]
    source = (Path(__file__).resolve().parent / "Admissibility.lean").read_text(encoding="utf-8")
    body = [
        source.rstrip(),
        "",
        f"-- Input SHA-256: {digest}",
        "",
        f"namespace {name}",
        "",
        "open Admissibility",
        "",
        "set_option maxRecDepth 16000",
        "set_option maxHeartbeats 0",
        "",
        f"private def modulus : ℕ := {modulus}",
        f"private def shift : ℕ := {shift}",
        "",
    ]
    for index, (row_name, row_block) in enumerate(zip(row_names, row_blocks)):
        body.extend(
            [
                f"private def {row_name} : List (ℕ × ℕ) := "
                + lean_list([f"({a}, {b})" for a, b in row_block], 12),
                f"private theorem {row_name}_checked :",
                f"    checkCoverage modulus shift {index * block_size} {row_name} = true := by decide +kernel",
                "",
            ]
        )
    for block_name, block in zip(block_names, blocks):
        inverse = product_inverse(block, modulus, shift)
        body.extend(
            [
                f"private def {block_name} : List ℕ := " + lean_list([str(x) for x in block]),
                f"private def {block_name}_inverse : ℕ := {inverse}",
                f"private theorem {block_name}_checked :",
                f"    ∀ p : ℕ, p.Prime → p ∣ modulus → ∀ x ∈ {block_name}, ¬ p ∣ shift+x :=",
                f"  inverse_sound (inv := {block_name}_inverse) (by decide +kernel)",
                "",
            ]
        )
    count = len(points)
    body.extend(
        [
            "private def blocks : List (List ℕ) := " + lean_list(block_names),
            "private def rowBlocks : List (List (ℕ × ℕ)) := " + lean_list(row_names),
            "",
            "private theorem checkedBlocks :",
            "    ∀ xs ∈ blocks, ∀ p : ℕ, p.Prime → p ∣ modulus → ∀ x ∈ xs, ¬ p ∣ shift+x :=",
            *[f"  prependCheck {block_name}_checked <|" for block_name in block_names],
            "  fun _ h => (List.not_mem_nil h).elim",
            "",
            f"private theorem checkedSize : blocks.flatten.length = {count} := by decide +kernel",
            f"private theorem checkedGaps : checkGaps {gap} blocks.flatten = true := by decide +kernel",
            f"private theorem checkedCoverageSize : {count}+1 ≤ rowBlocks.flatten.length := by decide +kernel",
            "private theorem checkedCoverage : checkCoverageBlocks modulus shift 0 rowBlocks = true :=",
            *[f"  coverageCons {row_name}_checked <|" for row_name in row_names],
            "  rfl",
            "",
            f"theorem existsWitness : HasWitness {count} {gap} :=",
            f"  certify {count} {gap} modulus shift blocks rowBlocks checkedSize checkedGaps",
            "    checkedCoverageSize checkedCoverage checkedBlocks",
            "",
            f"end {name}",
            "",
            f"#print axioms {name}.existsWitness",
            "",
        ]
    )
    return "\n".join(body)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="whitespace-separated nonnegative integer list")
    parser.add_argument("output", type=Path, help="destination .lean file")
    parser.add_argument("--gap", type=int, required=True, help="maximum allowed consecutive gap")
    parser.add_argument("--block-size", type=int, default=64)
    parser.add_argument("--name", default="GapCertificate", help="namespace for the generated theorem")
    args = parser.parse_args()
    if args.gap < 0 or args.block_size < 1:
        parser.error("--gap must be nonnegative and --block-size must be positive")
    if not re.fullmatch("[A-Za-z_][A-Za-z_0-9]*", args.name):
        parser.error("--name must be a simple Lean identifier")
    try:
        points, digest, largest_gap = read_witness(args.input, args.gap)
        modulus, shift, rows, prime_count = modulus_certificate(points)
    except (OSError, UnicodeError, ValueError) as error:
        parser.error(str(error))
    args.output.write_text(
        certificate(points, modulus, shift, rows, args.gap, args.block_size, args.name, digest),
        encoding="utf-8",
    )
    print(f"{len(points)} points, maximum gap {largest_gap}, {prime_count} checked prime rows")
    print(f"Lean theorem: {args.name}.existsWitness")
    print(f"Input SHA-256: {digest}")


if __name__ == "__main__":
    main()
