"""Build the shortest list of primes that certifies the target interval."""
from __future__ import annotations
from pathlib import Path

import argparse
import json
import struct
from sympy import prevprime


def build(lo: int, hi: int, c: int, dest: Path) -> None:
    current = lo
    primes = []
    slack = []
    while current <= hi:
        last_allowed = current + (current - 1) // c
        prime = int(prevprime(last_allowed + 1))
        if prime <= current:
            raise ValueError(f"Counterexample at {current}, largest allowed prime is {prime}")
        primes.append(prime)
        slack.append(last_allowed - prime)
        current = prime

    # A certificate consists of one unsigned 64-bit prime per entry.
    dest.write_bytes(struct.pack("<" + str(len(primes)) + "Q", *primes))
    print(json.dumps(dict(first=lo, last=hi, constant=c, witnesses=len(primes),
                         first_prime=primes[0], last_prime=primes[-1], max_slack=max(slack))))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("out", type=Path)
    parser.add_argument("--lo", type=int, default=2010760)
    parser.add_argument("--hi", type=int, default=7713133853)
    parser.add_argument("--constant", type=int, default=16597)
    args = parser.parse_args()
    build(args.lo, args.hi, args.constant, args.out)
