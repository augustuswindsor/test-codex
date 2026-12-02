"""Replay both explicit admissible patterns and match their Lean receipts offline."""

import json
from hashlib import sha256
from math import isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent


def primes_through(limit):
    for n in range(2, limit + 1):
        if all(n % d for d in range(2, isqrt(n) + 1)):
            yield n


def check(gap, count, span):
    stem = f"gap{gap}-{count}"
    witness = (HERE / f"{stem}.txt").read_bytes()
    xs = [int(x) for x in witness.split()]
    steps = [b - a for a, b in zip(xs, xs[1:])]
    if len(xs) != count or xs[0] != 0 or xs[-1] != span:
        raise ValueError(f"{stem} has different dimensions")
    if min(steps) <= 0 or max(steps) != gap:
        raise ValueError(f"{stem} has a wrong consecutive gap")
    primes = list(primes_through(count))
    for p in primes:
        if len({x % p for x in xs}) == p:
            raise ValueError(f"{stem} covers all residue classes modulo {p}")
    # A list of count members always misses a residue modulo any p > count.
    source = (HERE / f"{stem}-checked.lean").read_bytes()
    lean_text = source.decode("utf-8-sig").replace("\r\n", "\n")
    if f"-- Input SHA-256: {sha256(witness).hexdigest()}" not in lean_text:
        raise ValueError(f"{stem} has a different Lean input")
    receipt = json.loads((HERE / f"{stem}-checked.json").read_bytes())
    reply = receipt["reply"]
    messages = reply["lean_messages"]
    if (receipt["http_status"] != 200 or not reply["okay"]
            or receipt["source_sha256"] != sha256(source).hexdigest()
            or not receipt["matches_source_ignoring_trailing_whitespace"]
            or reply["content"].replace("\r\n", "\n").rstrip() != lean_text.rstrip()
            or messages.get("errors") or messages.get("warnings") or reply["failed_declarations"]):
        raise ValueError(f"{stem} has a failed or mismatched Lean receipt")
    audit = [line for line in messages["infos"] if ".existsWitness' depends on axioms:" in line]
    if len(audit) != 1 or audit[0].split("axioms:", 1)[1].strip() != "[propext, Classical.choice, Quot.sound]":
        raise ValueError(f"{stem} has an unexpected axiom audit")
    print(f"{count} distinct points, span {span}, gap {gap}, {len(primes)} prime moduli checked;"
          f" Lean {reply['info']['request_id']}")


if __name__ == "__main__":
    check(22, 1614, 15086)
    check(24, 2734, 27334)
    small = list(primes_through(1361))
    if small[-2:] != [1327, 1361] or len(small) - 1 != 217:
        raise ValueError("small-prime barrier failed")
    print("The 217 primes through 1327 end before the next prime, 1361.")
