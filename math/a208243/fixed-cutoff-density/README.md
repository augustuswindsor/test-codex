# Limitation of a fixed upper bound on the practical summand

**Qi Wang** (@augustuswindsor), with OpenAI Codex.

Through index 100 billion, every tested representation problem has a solution with the practical summand at most 48,544. For **every fixed cap Q**, the proportion of indices representable with q ≤ Q tends to **zero** in the long run. This conclusion even holds when q can be any nonnegative integer up to Q. [Finite computation](../large-range/README.md)

For each representable n ≤ N, choose a prime p and an integer q between 0 and Q with 2n − 1 = p + q. Then p ≤ 2N, and the pair (p, q) determines n. Write π(x) for the number of primes at most x. At most (Q + 1)π(2N) indices can be represented. Dividing by N gives the claimed limit because π(x)/x tends to zero. Adding the two practical-number conditions can only reduce the count.

The [Lean source](FixedCutoffDensity.lean) proves the counting inequality and the limiting statement. It derives the required prime-density estimate from Chebyshev's bound in Mathlib. The [Lean 4.33.1 verification record](verification.json) includes the source checked, the result and the axioms of both theorems. This is an elementary consequence of prime sparsity. The conjecture permits q to grow with n.
 [Chebyshev’s estimate in Mathlib](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Chebyshev.html#Chebyshev.eventually_primeCounting_le)
