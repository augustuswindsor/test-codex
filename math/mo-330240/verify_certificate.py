"""Verify the supplied certificates using the order-three recurrence."""

import json
from pathlib import Path


def check(condition, message):
    if not condition:
        raise ValueError(message)


def cubic_rows():
    a0, a1, a2 = 0, 0, 1
    while True:
        yield a0
        a0, a1, a2 = a1, a2, (a2 << 1) ^ (a1 << 1) ^ (a1 << 2) ^ (a0 << 3)


def replay(certificate):
    support = int(certificate["t170_witness_hex"], 16)
    old_dual = int(certificate["exclude_t170_through_46083_hex"], 16)
    new_dual = int(certificate["exclude_t682_through_46084_hex"], 16)
    stop = certificate["last_index"]
    check(stop == 46_084 and support.bit_length() == stop + 1, "Bad endpoint")
    check(support.bit_count() == certificate["t170_witness_terms"], "Bad support size")
    check((old_dual >> 170) & 1, "First dual must detect t^170")
    check((new_dual >> 682) & 1, "Second dual must detect t^682")

    total = 0
    known_monomial_prefix = 0
    pivots = {}
    milestones = []
    rows = cubic_rows()
    for index in range(stop + 1):
        if index == stop:
            low_rank_before = sum(degree < 682 for degree in pivots)
        a0 = next(rows)
        if index < stop:
            check((a0 & old_dual).bit_count() % 2 == 0, f"First dual fails at {index}")
        check((a0 & new_dual).bit_count() % 2 == 0, f"Second dual fails at {index}")
        if support & 1:
            total ^= a0
        support >>= 1

        reduced = a0
        while reduced:
            degree = reduced.bit_length() - 1
            pivot = pivots.get(degree)
            if pivot is None:
                pivots[degree] = reduced
                break
            reduced ^= pivot
        prior_prefix = known_monomial_prefix
        while known_monomial_prefix in pivots:
            known_monomial_prefix += 1
        if known_monomial_prefix != prior_prefix:
            milestones.append([index, known_monomial_prefix])
        if str(index) in certificate["ranks"]:
            check(len(pivots) == certificate["ranks"][str(index)], f"Bad rank at {index}")

    check(total == 1 << 170, "The indicated sum differs from t^170")
    check(known_monomial_prefix == 682, "Missing pivot below degree 682")
    check(low_rank_before == 681, "Wrong low-degree intersection dimension at 46083")
    check(milestones == certificate["first_missing_exponent_milestones"], "Bad milestones")
    new_monomials = [degree for degree in range(682) if (old_dual >> degree) & 1]
    print("Verified the t^170 representation and both separating functionals.")
    print("Verified every monomial of degree at most 681 belongs to the span at 46084.")
    print(f"Exponents entering at index 46084 below 682: {new_monomials}")
    print(json.dumps({"ranks": certificate["ranks"], "milestones": milestones}))


def replay_extended(certificate):
    masks = {
        int(exponent): int(mask, 16)
        for exponent, mask in certificate["separating_functionals_hex"].items()
    }
    check(certificate["last_index"] == 160_000, "Wrong extended endpoint")
    check(set(masks) == {682, 2730}, "Missing extended certificate")
    for exponent, mask in masks.items():
        check((mask >> exponent) & 1, f"Dual must detect t^{exponent}")
    rows = cubic_rows()
    for index in range(certificate["last_index"] + 1):
        row = next(rows)
        for exponent, mask in masks.items():
            check((row & mask).bit_count() % 2 == 0, f"Dual for t^{exponent} fails at {index}")
    print(f"Verified exclusion of t^682 and t^2730 through A({certificate['last_index']}).")


if __name__ == "__main__":
    path = Path(__file__).with_name("certificate.json")
    replay(json.loads(path.read_text(encoding="utf-8")))
    extended = path.with_name("extended-certificate.json")
    replay_extended(json.loads(extended.read_text(encoding="utf-8")))
