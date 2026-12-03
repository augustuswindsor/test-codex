# A208243 at n = 58,662,846,743

**Qi Wang (@augustuswindsor), with AI assistance from OpenAI Codex.**

Take the odd integer **117,325,693,485**. Subtracting **48,544** gives the prime **117,325,644,941**. The two numbers **48,544** and **48,546** are practical. This certificate proves that **48,544 is the smallest possible subtraction** with those properties.

This index was identified as the unique worst case in the separate computation through 100,000,000,000. The Lean theorem verifies the minimum at this particular index. The range and uniqueness result use the separate computational search. [OEIS A208243](https://oeis.org/A208243) · [Left to Solve problem](https://lefttosolve.com/p/oeis-a208243)

## Verified statement

```lean
A208243Least.least_58662846743 :
  IsLeast {q : ℕ | A208243Least.Represents 58662846743 q} 48544
```

`Represents n q` means that `q` and `q + 2` are practical and `2 * n - 1 - q` is prime. The practical-number predicate requires a positive integer and represents every integer up to the divisor sum as a sum of distinct positive divisors. This is the predicate from the upstream Lean statement.

## How the certificate works

The positive part checks the two divisor lists and their coverage, proves their total sums using multiplicativity, and verifies the complement prime by the Lucas criterion with exact modular exponentiation.

For minimality, any practical integer at least 2 must be even, since otherwise it cannot represent 2. A practical integer at least 4 that is congruent to 2 modulo 4 must be divisible by 3, since otherwise it cannot represent 4. Applying this to both members of a practical pair leaves only the residue classes 4 and 6 modulo 12 for candidates greater than 2. Lean also handles 0 and 1 and checks candidate 2 directly.

The remaining **8,091** explicit cases are checked in blocks of 64. The certificate gives a nontrivial divisor of the complement in **6,331** cases. In **1,395** cases the sum of all small divisors of `q` is too small to represent a stated integer, and in **365** cases the same obstruction applies to `q+2`. Every used numerical equality or inequality is verified by the Lean kernel. The JSON certificate duplicates the embedded integer codes and positive divisor lists for inspection.

## Reproduction

The source and generator templates are self-contained in this directory. The audit uses the Python standard library and independently checks the arithmetic data, the exact source hash and the original AXLE receipt.

```sh
python -B audit.py least-58662846743.lean least-58662846743-axle.json
python -B generate.py 58662846743 48544 reproduced.lean
python -B audit.py reproduced.lean least-58662846743-axle.json
```

In another Lean 4.33.1 workspace with Mathlib, check `least-58662846743.lean` using `lake env lean least-58662846743.lean`. The hosted check can also be replayed with the supplied standard-library client.

```sh
python -B check_axle.py least-58662846743.lean reproduced-axle.json --timeout 240
```

The included AXLE reply has HTTP status 200, matches the source, and reports no errors, warnings, or failed declarations. The theorem depends only on Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`. The request ID is `6cc647e2-003a-44d3-a40a-7eb70ece9fff`.

| Artifact | SHA-256 |
|---|---|
| `least-58662846743.lean` | `456bf1bccf5a5bd49ede3b6ad8613f2fa11e9274e1545d6bd483db3216443454` |
| `least-58662846743-axle.json` | `3f1aefe4d09e48f242c71dc48e28476efb4052da473c4e2b6fbc4f0e8cd27b64` |

The OEIS conjecture is attributed to Zhi-Wei Sun. The upstream Lean translation is credited to @eltociear and its finite-range reduction to @goldjoshua81-dev. The divisor-subsum lemmas were reused from the earlier finite-range proof. The small-divisor obstruction was reused from the accompanying cutoff argument. [Earlier finite-range reduction](https://lefttosolve.com/p/oeis-a208243.R1)
