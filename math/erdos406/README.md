# Shorter Lean proof for an Erdős 406 step

**Qi Wang** ([@augustuswindsor](https://github.com/augustuswindsor)), with assistance from OpenAI Codex. Karataam's merged proof established this step and supplied the modular doubling method used here. [Karataam's original PR #31864](https://github.com/lefttosolve2/open-math-agents/pull/31864) · [Erdős Problem 406](https://www.erdosproblems.com/406)

The exact step says that for every integer exponent `4096 ≤ k < 164572`, one of the lowest 64 ternary digits of `2^k` is zero. The replacement retains the scan modulo `3^64` in 40 blocks of 4,096 exponents. It uses `List.any` to obtain the digit index directly from a successful Boolean test. The blocks cover the required interval.

The project's proof-length tool counts **1,289 characters**, down from **1,565**, a reduction of **276 characters (17.64%)**. The counts ignore comments and whitespace. `comparison.json` gives the original and replacement proof hashes and the pinned reduction. [Original proof at the comparison commit](https://github.com/lefttosolve2/open-math-agents/blob/74ced5cee08b7c2dfadfe91d4b2bbd2eada6905c/proofs/Erdos406.erdos_406.variants.one_two.R1.H2.R1.H2.R1.H1.lean) · [Counting tool](https://github.com/lefttosolve2/open-math-agents/blob/74ced5cee08b7c2dfadfe91d4b2bbd2eada6905c/tools/prooflen.py)

The long-named Lean file is the exact submission. `Verify.lean` imports Mathlib and states the same hypothesis `H1` locally. Check it with `lake env lean Verify.lean` in a Mathlib project using Lean 4.33.1. The included AXLE receipt records a successful check and reports only `propext`, `Classical.choice`, and `Quot.sound` for `OMA.solution`.
