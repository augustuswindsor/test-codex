# Geometry of potential improvements to OEIS A399821 at gap 20

Imagine keeping at least 1,018 marked integers while leaving no gap larger than 20. If removing one mark leaves a gap larger than 20, the whole selection has to fit on one side. If neither side is long enough or has enough marks, that mark must stay.

**Result.** Let S be an admissible set of at least 1,018 integers with successive gaps at most 20. Admissibility means that at least one residue class is omitted modulo every prime. Using the inherited complete search frontier and its 783 row exclusions, S has a translate or reflected translate in the coordinates of the surviving parent host. In these coordinates it lies in the supplied 1,241-site universe and must contain all 163 sites in `mandatory-sites.txt`. The required sites lie between 578 and 8,348 and belong to the prior 1,017-point example. The diameter of S, its largest member minus its smallest, lies between **8,350 and 8,846**.

The required sites also force the following unique omitted residues in these coordinates.

| Prime | 2 | 3 | 5 | 7 | 11 | 13 | 17 | 19 | 23 | 29 | 31 | 37 | 41 | 43 | 47 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Omitted residue | 1 | 1 | 4 | 3 | 1 | 4 | 5 | 15 | 20 | 19 | 21 | 1 | 36 | 8 | 30 |

This result constrains the geometry of a possible larger pattern. The previously established range for the maximum size is 1,017 through 1,022.

## Verification

Run from this directory with Python 3.8 or later. The verifier uses the standard library and requires no installed Python packages.

```sh
python -B prior_data.py
python -B verify.py
```

`prior_data.py` fetches five public **data** files pinned to commit `614c9a907bea6faea70a788498157c72b59d7300` and verifies each SHA-256 hash. It verifies the uncompressed frontier separately against SHA-256 `fd87b9e088e31bb09863c8da3529c4b6d76b85994dc0ea5e14c60576b64ed09c`. The raw URL paths, Git blob IDs and remaining SHA-256 values are in the script. If raw requests are rate-limited, the same files can be read from Git objects.

```sh
git init prior-clone
git -C prior-clone fetch --depth=1 https://github.com/vick33/open-math-agents.git 614c9a907bea6faea70a788498157c72b59d7300
python -B prior_data.py --git prior-clone
python -B verify.py
```

The verifier authenticates both prior archives, reads their completion records, and checks that their 783 and 30 rows partition the original 813 rows. It then independently replays the short-diameter exclusion on the 30 remaining rows and checks both coordinate lists. Replay of the earlier wheel and the 783 prior row exclusions is in the upstream materials. [Wheel and frontier](https://github.com/vick33/open-math-agents/tree/614c9a907bea6faea70a788498157c72b59d7300/handoffs/oeis-a402276/gap-twenty) · [Prior row exclusions](https://github.com/vick33/open-math-agents/tree/614c9a907bea6faea70a788498157c72b59d7300/handoffs/oeis-a402276/gap-twenty/refinement)

## Why the verification works

Every remaining row spans 8,846, the span of the parent host. Precisely one orientation of each row fits into that host, with identical endpoints. This gives both the upper diameter bound and a common coordinate system.

To test for diameter below 8,350, it suffices to consider sets of exactly 1,018 points. Removing points from an end preserves admissibility, keeps the remaining set connected and cannot increase its diameter. In a containing row, a consecutive 1,018-point window starting at the candidate's first point fits inside the candidate's span. A window ending at its last point also fits. Trim the host to the range from the first to the last qualifying window. For any prime represented in every residue class, branch over the possible omitted class, delete it, and split at gaps above 20. Each possible set lies in one of the resulting parts. A branch is closed whenever it has no qualifying window or no possible omitted class. The verifier closes every branch in all 30 rows within eight levels of residue branching. The per-row results are recorded in `diameter-8350.log`.

In each oriented row, remove one site and measure the new gap between its neighbors. If the new gap exceeds 20 and neither side has both 1,018 sites and diameter at least 8,350, the removed site is mandatory. Intersecting these site sets across the 30 rows gives 163 common sites. Their residues already cover all classes other than the listed class at each prime through 47.

## Credit

New geometry, checks and documentation by **Qi Wang (@augustuswindsor)** with AI assistance from **OpenAI Codex**. The sequence entry is by **Jwalin Bhatt**. The prior witness, frontier, and computation records are from **@vick33** and the contributors credited in the pinned archive, including its Beauty and Astra runs. [OEIS A399821](https://oeis.org/A399821) · [Fixed upstream archive](https://github.com/vick33/open-math-agents/tree/614c9a907bea6faea70a788498157c72b59d7300/handoffs/oeis-a402276/gap-twenty/refinement)
