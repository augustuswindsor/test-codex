"""Construct exact polynomial-span certificates for Monsky's Example 2."""

import json
from pathlib import Path


STOP = 46_084


def upstream_rows():
    """Encode each polynomial over F_2 by its integer coefficient mask."""
    a0, a1, a2, a3 = 0, 0, 1, 2
    while True:
        yield a0
        a0, a1, a2, a3 = a1, a2, a3, (a0 << 4) ^ (a1 << 2) ^ (a2 << 1)


def separating_mask(pivots, exponent):
    """Set the chosen free coordinate to one and cancel every pivot row."""
    if exponent in pivots:
        raise ValueError(f"Exponent {exponent} is already a pivot")
    mask = 1 << exponent
    for degree in sorted(pivots):
        row, _ = pivots[degree]
        if (row & mask).bit_count() % 2:
            mask |= 1 << degree
    return mask


def make_certificate():
    pivots = {}
    first_missing_degree = 0
    milestones = []
    rows = upstream_rows()
    for index in range(STOP + 1):
        if index == STOP:
            before_mask = separating_mask(pivots, 170)
            before_rank = len(pivots)
        row, support = next(rows), 1 << index
        while row:
            degree = row.bit_length() - 1
            if degree in pivots:
                pivot_row, pivot_support = pivots[degree]
                row ^= pivot_row
                support ^= pivot_support
            else:
                pivots[degree] = (row, support)
                break
        previous_missing_degree = first_missing_degree
        while first_missing_degree in pivots:
            first_missing_degree += 1
        if first_missing_degree != previous_missing_degree:
            milestones.append([index, first_missing_degree])

    target_row, target_support = pivots[170]
    while target_row != 1 << 170:
        remainder = target_row ^ (1 << 170)
        pivot_row, pivot_support = pivots[remainder.bit_length() - 1]
        target_row ^= pivot_row
        target_support ^= pivot_support

    return {
        "statement": "mo-330240",
        "source_blob": "a1b1c9cc7a3fda91e521d409d24d354e74454805",
        "last_index": STOP,
        "t170_witness_hex": hex(target_support),
        "t170_witness_terms": target_support.bit_count(),
        "exclude_t170_through_46083_hex": hex(before_mask),
        "exclude_t682_through_46084_hex": hex(separating_mask(pivots, 682)),
        "ranks": {str(STOP - 1): before_rank, str(STOP): len(pivots)},
        "first_missing_exponent_milestones": milestones,
    }


if __name__ == "__main__":
    path = Path(__file__).with_name("certificate.json")
    certificate = make_certificate()
    path.write_text(json.dumps(certificate, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(path)
