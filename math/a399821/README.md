# Bounds for admissible prime patterns with gaps 22 and 24

**Qi Wang** (@augustuswindsor), with OpenAI Codex, December 2026.

How many distinct integers can a pattern contain if neighboring marks are at most 22 units apart and, modulo every prime, at least one residue is missing? The answer is between **1,614 and 1,655**. When the largest allowed gap is 24, it is between **2,739 and 3,080**. These are bounds for entries 11 and 12 of OEIS A399821.

| OEIS index | Maximum gap | Constructed size | Span of construction | Upper bound |
| ---: | ---: | ---: | ---: | ---: |
| 11 | 22 | 1,614 | 15,086 | 1,655 |
| 12 | 24 | 2,739 | 27,334 | 3,080 |

The public sequence table lists exact values through index 8. Earlier work by vick33 gives the exact value 815 at index 9 and bounds of 1,017 and 1,022 at index 10. Our [gap-20 supplement](gap20-structure/README.md) shows that an improvement on the 1,017-point example would have to span 8,350 through 8,846 and include 163 specified sites after translation and possible reflection. That supplement uses the earlier search frontier. The results for gaps 22 and 24 start directly from the prime moduli. [OEIS definition and method](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A399/A399821.seq) · [vick33's prior result](https://github.com/vick33/open-math-agents/blob/614c9a907bea6faea70a788498157c72b59d7300/handoffs/oeis-a402276/gap-twenty/refinement/README.md)

## Checking the constructions

The [1,614 positions](lower/gap22-1614.txt) and [2,739 positions](lower/gap24-2739.txt) are the entire constructions. Run `python lower/verify.py` from this directory. It checks each successive gap and every prime up to the number of positions. A set of size k can occupy at most k different residues, so every larger prime automatically has a missing residue. The check uses only the Python standard library and takes less than a second on the machine used for this work.

For a second verification, each construction comes with a self-contained Lean 4.33.1 proof. The two theorems each assert the existence of a set of the stated size with the given gap bound and a missing residue at **every** prime. AXLE checked both sources with Mathlib and reported zero warnings, errors and failed declarations. The outputs name the three standard axioms (propositional extensionality, classical choice and quotient soundness). [Gap 22 Lean source](lower/gap22-1614-checked.lean) · [AXLE record](lower/gap22-1614-checked.json) · [Gap 24 Lean source](lower/gap24-2739-checked.lean) · [AXLE record](lower/gap24-2739-checked.json)

The 2,739-point pattern was obtained by combining omitted residues from two constructions on the same interval. [Search inputs and reproduction](lower/search24/README.md)

## Why the upper search covers every pattern

1. Fix a finite set of small primes. For each prime choose a residue the unknown pattern misses. The Chinese remainder theorem gives one common integer translation that moves every chosen residue to zero. The translated pattern lies among the integers coprime to the product of these primes.
2. The integers coprime to that product repeat periodically. A gap larger than the permitted gap separates the pattern completely. Enumerating every connected component of one period, including the component across the period boundary, therefore supplies an exhaustive initial collection of finite sets.
3. In any surviving set, choose a further prime. If a residue is already missing, every subset passes that prime. Otherwise at least one of the occupied residues must be deleted. Try every eligible residue and split the remaining ordered points at gaps larger than the limit. A valid pattern must fit entirely in one resulting component. A component with fewer than the target number of sites cannot contain such a pattern.
4. Once all the branches fail, the threshold is impossible even under the relaxed test that uses only finitely many primes. It is consequently impossible for a pattern admissible at all primes.

Two C++17 implementations use this argument. [The first implementation](upper/cluster_bounds.cpp) starts at the first prime product with a gap large enough to break the period. It normalizes translations and reflections. Near the threshold it can also prune a branch using forced deletions. For each prime it retains the union of all sufficiently long options. Any point outside that union must be deleted. A further lower bound on deletions reserves disjoint pools of sites for different primes, taking the smallest number that any eligible missing residue would delete from the unreserved sites.

[The second implementation](upper/verify_upper.cpp) enumerates the full period 9,699,690 of the product of primes through 19. It explicitly scans each remaining ordered list after deleting a chosen residue, without identifying translated or reflected lists. The upper bounds are deterministic computational exclusions. The Lean files above check the two constructions.

## Reproducing the upper bounds

In a shell with a C++17 compiler, start in this directory. The first two tests exclude 1,656 sites at gap 22 and 3,081 sites at gap 24. The second implementation gives independent, weaker exclusions at 1,676 sites for gap 22 and 3,271 sites for gap 24. The [original run logs](upper/runs.txt) list the search counts.

```sh
c++ -O3 -std=c++17 upper/cluster_bounds.cpp -o bounds
c++ -O3 -std=c++17 upper/verify_upper.cpp -o verify_upper
./bounds exclude 22 401 1656 possible22.txt
./bounds exclude 24 397 3081 possible24.txt
./verify_upper 22 401 1676
./verify_upper 24 173 3271
```

Microsoft's C++ compiler can build either source with `cl /O2 /EHsc /std:c++17 source.cpp`. An exhaustive negative run prints `EXCLUDED`. The optional witness-search tools can also be used for further work. The `beam` mode of the first program retains promising configurations, and [improve_witness.cpp](lower/improve_witness.cpp) searches for exchanges. The upper bounds only use exhaustive runs.

## Consequence for actual primes

The same upper bounds apply to **any** chain of actual primes with the respective maximum gap. If every prime in a chain exceeds the finite cutoff, the chain already misses zero modulo every prime used for the exclusion. If the chain contains a prime at or below the cutoff (at most 401 here), it cannot cross from 1,327 to 1,361. These consecutive primes are 34 apart, and there are only 217 primes through 1,327. The lower constructions concern offsets only. Whether some common translation makes all the displayed offsets prime is open.
