"""Replay a prime chain using only Python's standard library."""
import argparse
import hashlib
import json
import math
from pathlib import Path
import struct


def small_primes(upper):
    sieve = bytearray([1]) * (upper + 1)
    sieve[:2] = bytes(2)
    for p in range(2, math.isqrt(upper) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((upper - p*p) // p + 1)
    return [p for p, yes in enumerate(sieve) if yes]


def replay(path, c, start, stop):
    raw = path.read_bytes()
    if not raw or len(raw) % 8:
        raise ValueError("Incomplete 64-bit data")
    primes = [p for (p,) in struct.iter_unpack("<Q", raw)]
    cutoff = math.isqrt(max(primes))
    product = math.prod(small_primes(cutoff))
    current = start
    for p in primes:
        if current > stop or not current < p or not c*p < (c+1)*current:
            raise ValueError(f"Broken coverage at {current} -> {p}")
        if p <= cutoff or math.gcd(p, product) != 1:
            raise ValueError(f"Unverified primality at {p}")
        current = p
    if current <= stop:
        raise ValueError("Certificate ends before the requested range")
    return {"from":start, "to":stop, "constant":c, "entries":len(primes),
            "first_prime":primes[0], "last_prime":primes[-1],
            "trial_divisor_cutoff":cutoff, "sha256":hashlib.sha256(raw).hexdigest()}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("chain", type=Path)
    p.add_argument("--constant", type=int, default=16617)
    p.add_argument("--start", type=int, default=2010760)
    p.add_argument("--stop", type=int, default=7713133853)
    args = p.parse_args()
    print(json.dumps(replay(args.chain, args.constant, args.start, args.stop)))
