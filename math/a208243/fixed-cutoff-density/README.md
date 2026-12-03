# Limitation of a fixed upper bound on the practical summand

**Qi Wang** (@augustuswindsor), with OpenAI Codex.

Through index 100 billion, every tested representation problem has a solution with the practical summand at most 48,544. For **every fixed cap Q**, the proportion of indices representable with q ≤ Q tends to **zero** in the long run. This conclusion even holds when q can be any nonnegative integer up to Q. [Finite computation](../large-range/README.md)

For each representable n ≤ N, choose a prime p and an integer q between 0 and Q with 2n − 1 = p + q. Then p ≤ 2N, and the pair (p, q) determines n. Write π(x) for the number of primes at most x. At most (Q + 1)π(2N) indices can be represented. Dividing by N gives the claimed limit because π(x)/x tends to zero. Adding the two practical-number conditions can only reduce the count.

The [Lean source](FixedCutoffDensity.lean) proves the counting inequality and the limiting statement. It derives the required prime-density estimate from Chebyshev's bound in Mathlib. The [Lean 4.33.1 verification record](verification.json) includes the source checked, the result and the axioms of both theorems. This is an elementary consequence of prime sparsity. The conjecture permits q to grow with n.
 [Chebyshev’s estimate in Mathlib](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Chebyshev.html#Chebyshev.eventually_primeCounting_le)

## How many different offsets are necessary?

Choose any finite list of distinct nonnegative candidate values for q. It can contain arbitrarily large numbers, and you can pick a different list for every N. If the list has k entries, the number of covered indices up to N is at most k times π(2N), where π counts primes. Each pair consisting of a prime and a candidate determines at most one index. The practical-number requirements can only reduce coverage.

For N = 100,000,000,000, there are exactly 8,007,105,059 primes up to 2N. Any twelve offsets can therefore cover at most 96,085,260,708 of the 99,999,999,998 indices from 3 through N. **At least 3,914,739,290 indices escape every given twelve-element list. Covering them all requires at least thirteen distinct offsets.** This gives a lower bound. To reproduce the prime count, evaluate `sympy.primepi(200_000_000_000)`. The ten prime-sieve windows from the original computation give the same total after their boundary overlaps are subtracted. [Counts and overlaps](100b-offset-count.json)

The list size also obeys an asymptotic restriction. If its size divided by log(2N) tends to zero, the fraction of indices it covers tends to zero, even if the list is chosen optimally for each N. For any positive ε and all sufficiently large N, the fraction is at most 2(log 4 + ε)k/log(2N), uniformly over every list at that N. This follows from the finite pair count and Chebyshev's prime-counting estimate. It applies before imposing the two practical-number conditions, so it applies to A208243 as well. All three statements passed Lean 4.33.1 with the standard axioms. [Lean source](VariableOffsetMenus.lean) · [Verification record](verification-variable.json)
