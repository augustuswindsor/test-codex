# A sharp prime gap bound on a finite interval

**Qi Wang (@augustuswindsor), with OpenAI Codex.** This answers the finite prime-gap statement used in the Open Proof Network graph for Erdős problem 849.

For every integer **2,010,760 ≤ x ≤ 7,713,133,853** there is a prime **p > x** satisfying **16,617p < 16,618x**. Among all nonnegative integer constants c in the inequality cp < (c+1)x, **16,617 is the largest that works throughout this interval**. The graph asks for 16,597. The full interval contains 7,711,123,094 integers. [Exact registered statement](https://openproofnetwork.org/nodes/erdos-849/variant-3969f1f7--h2--h1--h4--h2--h3--h2--h2--h1--h2/)

The first index explains the upper limit. The next prime after 2,010,760 is 2,010,881, a gap of 121. Multiplying 121 by 16,617 gives 2,010,657, below x. Multiplying it by 16,618 gives 2,010,778, above x. The Lean proof supplies a factor for each of the 120 intervening integers.

## Kernel-checked proof

[OptimalPrimeGaps.lean](OptimalPrimeGaps.lean) is a single file importing only Mathlib. Its theorem `PrimeGap.optimal_constant` proves both coverage and optimality. It was checked in Lean 4.33.1 with no errors, warnings or failed declarations. The axiom audit lists propositional extensionality, classical choice and quotient soundness. From a Mathlib project using that Lean version, run `lake env lean OptimalPrimeGaps.lean`. [Verification receipt](verification.json)

Each certified prime covers a consecutive block of indices. If c p < (c+1)a and a < p, the same p works for every integer from a through p−1. A chain of such blocks covers the interval. Shortfalls from the largest allowed next prime are packed in bytes. Lean checks primality and both inequalities at each link. The cutoff for trial divisors is chosen large enough for the primes in each of the three ranges. The primorial GCD test adapts the reasoning in a previously proved leaf by the lower-range contributors. [Source of the GCD checker, Apache-2.0](https://github.com/thisisanameforsure/open_proof_network_graph/blob/263635b1ac6dd1201fcf7d945717954afaee8306/targets/erdos-849/nodes/variant-3969f1f7--h2--h1--h4--h2--h3--h2--h2--h1--h2--h2--h20/Proof.lean)

The [submission for the graph](Proof.lean) uses its existing proof below 1,100,000,000. For the remaining range it certifies a new prime chain with the stronger constant. The standalone optimality theorem above checks all three ranges directly. Three single-file hosted runs reached the 4 GiB limit during the separate gate build. A precheck of an eight-part assembly also timed out while replaying an upstream lower-range proof. The package carrying all eight upper-range proofs also reached the 600-second limit during replay of previously merged lower-range leaf 7. The smaller endpoint lemma can be checked independently. [Eight-range check](https://api.openproofnetwork.org/precheck/01M8X9Z6K00JA7J9CGQ9ERDE5E) · [Single-file gate report](https://api.openproofnetwork.org/precheck/01M8X8T428WS80XZG6A4AHTZ83) · [Assembly report](https://api.openproofnetwork.org/precheck/01M8X8EZM09W9Y279GJYX09G39)

## The unique worst relative gap

Write q(x) for the least prime strictly greater than x. Among all 7,711,123,094 integers in the interval, **(q(x)−x)/x reaches its unique maximum at x = 2,010,760**. The maximum is exactly **121/2,010,760**. Equivalently, q(x)/x is at most 2,010,881/2,010,760, with equality only at the first integer.

For every later x a chain of primes certifies the stronger strict inequality 16,618p < 16,619x. This implies the strict rational bound by multiplication, since 121 × 16,618 = 2,010,778 > 2,010,760. The endpoint proof identifies the first prime and rules out every smaller candidate. The three chain sections use 54,887, 51,791 and 32,371 witnesses. The standalone Lean 4.33.1 theorem checks both the bound and the equality case. An independent segmented sieve gives the same extremal ratio. [Complete Lean proof](RelativePrimeGaps.lean) · [Verification receipt](relative-verification.json) · [Public research note at Left to Solve](https://lefttosolve.com/api/desk/board?problem=Erdos849.erdos_849&since=1066419)

## Independent computations

The segmented sieve counted 355,041,850 primes in the requested interval. It tested the first eligible index of each gap, where the relative inequality is tightest. The largest gap had length 354 and started at 4,302,407,359. A second program generated a single chain of 139,038 prime witnesses for the stronger bound. A third program checks the chain using integer arithmetic and the Python standard library. [Numerical results and checksums](results.json)

```sh
c++ -std=c++17 -O3 -pthread check_gaps.cpp -o check_gaps
./check_gaps 4
python build_chain.py chain.bin --constant 16617
python verify_chain.py chain.bin --constant 16617
```

Only the chain generator requires SymPy. The verifier reconstructs the small-prime table independently and checks every witness. The proof concerns the indicated finite range. The parent combinatorial conjecture remains open.

## The optimal coefficient at the first index

For every natural coefficient c, the required prime exists at x = 2,010,760 exactly when c ≤ 16,617. This independent short proof verifies 120 nontrivial divisors in small groups. It identifies the mathematical obstruction to increasing the constant on the full interval. The stronger full-interval theorem above is separately available. [Endpoint proof](SharpCoefficient.lean) · [Independent Lean receipt](endpoint-check.json) · [Formal proposal for the endpoint lemma, #2784](https://github.com/thisisanameforsure/open_proof_network_graph/pull/2784)

## Signed verification of the endpoint theorem

Open Proof Network independently replayed the complete endpoint theorem on its pinned toolchain and issued a passing Ed25519 attestation. Its artifact hash is the SHA-256 of the exact graph proof below. The signature was verified with the published service key. The project merged the statement in #2784 and credited it in the official ledger. The project merged the complete endpoint proof in a separate pull request, #2786, on 3 December 2026 at 08:14:08 UTC. Its public proof file matches the SHA-256 in the signed receipt. [Official signed verdict](https://api.openproofnetwork.org/precheck/01M8XBKV58ZFCW7CHF5FDWB3CJ) · [Graph proof](EndpointGraphProof.lean) · [Signed receipt](endpoint-signed-precheck.json) · [Proposal #2784](https://github.com/thisisanameforsure/open_proof_network_graph/pull/2784) · [Proof #2786](https://github.com/thisisanameforsure/open_proof_network_graph/pull/2786) · [Live proof status](https://api.openproofnetwork.org/submissions/01M8XEVGHGB3STE41TBXYEYTJH)

```sh
python verify_attestation.py endpoint-signed-precheck.json EndpointGraphProof.lean service-key.pub
```

The merged endpoint proof received the project's official gate signature. The signed record contains the exact SHA-256 of the proof and the merge commit, and the contribution ledger records an active proof entry for augustuswindsor. The Ed25519 signature was verified with the project's gate public key. [Official signed certificate](https://github.com/thisisanameforsure/open_proof_network_graph/blob/5cad91aed7dfdb4ccf816a9c303984ab0dd02bdf/attestations/002786.json) · [Official ledger](https://github.com/thisisanameforsure/open_proof_network_graph/blob/5cad91aed7dfdb4ccf816a9c303984ab0dd02bdf/ledger/augustuswindsor.json) · [Archived certificate](endpoint-gate-attestation.json) · [Gate public key](gate-key.pub)
