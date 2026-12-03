# Mathematical results and reproducible proofs

**Contributor: Qi Wang** (@augustuswindsor). Produced with OpenAI Codex.

This index links the proofs, computational certificates and prior work for each contribution.

[中文成果摘要](成果摘要.md)

## Admissible patterns and clusters of primes

For OEIS A399821, entry 11 is between 1,614 and 1,655, and entry 12 is between 2,739 and 3,080. Lean verifies both explicit constructions. Exhaustive modular searches prove the upper bounds, which also apply to chains of actual primes with the corresponding maximum gaps. A supplement describes 163 sites that are compulsory in any potential improvement to a published example for entry 10. [Constructions, bounds and verification code](a399821/README.md)

## Polynomial spans over the field with two elements

For MathOverflow 330240, two explicit linear functionals show that neither the monomial of degree 682 nor the monomial of degree 2,730 belongs to the span of rows 0 through 160,000. The report also identifies 18 lower-degree monomials that first enter together at row 46,084. [Report and independently replayable certificates](https://github.com/augustuswindsor/test-codex/tree/f0600c7ebe3f0b2b8656d4fabaa2ee0eaa951661/math/mo-330240)

## A finite proof for practical numbers and a prime

Every odd integer of the form $2n-1$ for $3\le n\le 3000$ has a representation $p+q$ with $p$ prime and $q,q+2$ both practical. An explicit collection of 19 values of $q$ suffices. The complete finite proof was checked by Lean 4.33.1. [Proof, independent verifier and receipts](a208243/README.md)

Two independent computations extended the tested range to 100,000,000,000. Every index was covered. The sharp uniform cap on the smallest practical summand is 48,544, needed at exactly one index, 58,662,846,743. A separate Lean proof verifies the minimum at that index. [Range computation and formal certificate](a208243/large-range/README.md)

## A four-cycle criterion and a shorter ternary-digit proof

A finite simple graph contains a four-cycle exactly when two different vertices have two different common neighbors. The Lean proof formally verifies the decision criterion stated by Genbox. [Four-cycle criterion](mo-379520/README.md)

For a finite ternary-digit subproblem of Erdős 406, the replacement proof preserves Karataam's doubling scan and decreases the project's proof-length measure from 1,565 to 1,289 characters. [Original credit, comparison and Lean proof](erdos406/README.md)

## Points on the boundary of a polygon

For a unit equilateral triangle and any integer $n\ge 2$, the largest attainable minimum pairwise distance is $1/\lceil n/3\rceil$. For example, seven points can attain distance $1/3$, and every placement of seven points has a pair at distance at most $1/3$. The Lean source proves both assertions for all $n$; it also identifies the squared distance used in the proof with squared Euclidean distance in Cartesian coordinates.

The [Lean source](EquilateralBoundary.lean) imports Mathlib. The [cloud checker report](lean_check_result.json) includes the file digest, Lean 4.33.1 result, and the standard axioms used. The same [write-up](边界布点证明.md) gives exact answers on the unit square for every $n\ge 2$, with a mathematical proof and a [Python program](verify_boundary_placements.py) to reproduce the configurations. The [complete Lean proof for the square](SquareBoundaryAll.lean) gives both the construction and the upper bound for every $n\ge 2$. The [AXLE verification record](square_lean_check.json) contains the checked source, diagnostics and axiom audit. The exact algorithm for an arbitrary convex polygon remains open in this work. [Original MathOverflow question](https://mathoverflow.net/questions/512085) · [Project entry](https://lefttosolve.com/p/mo-512085)

## OEIS A398149

The first occurrence of 153 is at index 13,111,578. Among the first one billion terms the least missing positive value is 324, and the largest is 589, first at index 613,602,426. Two independently written programs agreed on all 392 first-occurrence positions and on a rolling check over the entire prefix. The conjecture for all positive integers remains open. [Results](A398149_results.json) · [Reproduction details](数列A398149计算结果.md) · [OEIS definition](https://oeis.org/A398149)

## Prior work

The earlier public work by GitHub user davidNbreslauer, especially board note 598609 of 30 November 2026, gives a side-clearance feasibility model for the square, a fixed-polygon algorithm and a grid approximation using the Tkachenko–Wang theorem. The formulas here give explicit optimum values for all point counts on the unit equilateral triangle and square. The general approximation is included as a related derivation of the previously recorded approach. [Earlier public note](https://lefttosolve.com/api/desk/board?problem=mo-512085&since=596688)
