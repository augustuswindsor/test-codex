"""Independently verify the finite A208243 result with Python's standard library."""

import json
from math import isqrt
from pathlib import Path


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def verify_practical(n, certificate):
    expected = {d for d in range(1, n + 1) if n % d == 0}
    if len(certificate) != len(expected) or set(certificate) != expected:
        raise ValueError(f"Incomplete or repeated divisors for {n}")

    # Bit k records whether a subset of the divisors seen so far sums to k.
    sums = 1
    for divisor in certificate:
        sums |= sums << divisor
    if sums != (1 << (sum(certificate) + 1)) - 1:
        raise ValueError(f"A divisor subset sum is missing for {n}")


def main():
    evidence = Path(__file__).with_name("certificates.json")
    with evidence.open(encoding="utf-8") as stream:
        certificates = json.load(stream)

    candidates = [q for q, _, _ in certificates]
    if len(candidates) != 19 or len(set(candidates)) != 19:
        raise ValueError("Expected 19 distinct candidate values")
    for q, q_divisors, q_plus_two_divisors in certificates:
        verify_practical(q, q_divisors)
        verify_practical(q + 2, q_plus_two_divisors)

    for n in range(3, 3001):
        target = 2 * n - 1
        witness = next((q for q in candidates if is_prime(target - q)), None)
        if witness is None:
            raise ValueError(f"No witness for n = {n}")

    print("19 candidate values checked. Each q and q + 2 is practical.")
    print("All 2,998 indices from 3 to 3,000 have a valid representation.")


if __name__ == "__main__":
    main()
