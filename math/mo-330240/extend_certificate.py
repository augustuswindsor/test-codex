"""Find an explicit dual certificate for a longer prefix of the same sequence."""

import json
from pathlib import Path

from make_certificate import upstream_rows


STOP = 160_000
TARGET_EXPONENTS = (682, 2730)


def extend_certificate():
    pivots = {}
    rows = upstream_rows()
    for index in range(STOP + 1):
        row = next(rows)
        while row:
            degree = row.bit_length() - 1
            pivot = pivots.get(degree)
            if pivot is None:
                pivots[degree] = row
                break
            row ^= pivot
        if index % 20_000 == 0:
            print(f"At index {index}, rank is {len(pivots)}", flush=True)

    # The degrees skipped in elimination are the free coordinates of the
    # dual. Start with one of these equal to one, then solve upwards.
    masks = {}
    for exponent in TARGET_EXPONENTS:
        if exponent in pivots:
            continue
        mask = 1 << exponent
        for degree in sorted(pivots):
            if (pivots[degree] & mask).bit_count() % 2:
                mask |= 1 << degree
        masks[str(exponent)] = hex(mask)

    first_missing = 0
    while first_missing in pivots:
        first_missing += 1
    return {
        "statement": "mo-330240",
        "last_index": STOP,
        "rank": len(pivots),
        "first_missing_exponent": first_missing,
        "separating_functionals_hex": masks,
    }


if __name__ == "__main__":
    path = Path(__file__).with_name("extended-certificate.json")
    certificate = extend_certificate()
    path.write_text(json.dumps(certificate, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(path)
