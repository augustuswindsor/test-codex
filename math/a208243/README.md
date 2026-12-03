# A finite Lean proof for OEIS A208243

Take $n=3$. Then $2n-1=5=3+2$. The first summand, 3, is prime. The second summand is 2, and both 2 and 4 are *practical numbers*. The divisors of 2 are 1 and 2, and the divisors of 4 are 1, 2, and 4. By adding different divisors, you can make every number from zero through the sum of all the divisors, which is 3 for 2 and 7 for 4. This proof finds a representation just like this for every $n$ from 3 through 3,000.

**Qi Wang** ([@augustuswindsor](https://github.com/augustuswindsor)). AI assistance from **OpenAI Codex**.

## Extension through 100 billion

Two independently written programs found a representation at every index from 3 through 100,000,000,000. The smallest uniform upper limit on the practical summand is **48,544**. Exactly one index requires it: **58,662,846,743**. Lean verifies this minimum at that particular index. The exhaustive coverage and its uniqueness over the whole range follow from the two matching enumerations. This endpoint is 500 times the one recorded by the sequence author on OEIS. [Computations, record table and formal extremal proof](large-range/README.md) · [Complete verification archive](large-range/A208243-100B.zip) · [Author's OEIS record](https://oeis.org/A208243)

There is also a long-run limitation on every fixed cap. For any fixed Q, the fraction of indices representable with q ≤ Q tends to zero as the range grows. Lean proves the finite counting estimate and the limit. [Proof of the density statement](fixed-cutoff-density/README.md)

## What the proof establishes

For each integer $3\le n\le3000$, the Lean proof constructs a prime $p$ and a positive integer $q$ such that $2n-1=p+q$ and both $q$ and $q+2$ are practical. There are 2,998 indices in this range. The same list of 19 candidate values of $q$ serves the whole range. [Left to Solve finite step](https://lefttosolve.com/p/oeis-a208243.R1.H1)

Zhi-Wei Sun's conjecture asks for such a representation for every $n\ge3$. The OEIS entry records that Sun computed through $2\times10^8$. The contribution here is a proof checked by the Lean kernel for the registered finite step. The general conjecture remains open. The verification records below are from independent runs with Lean 4.33.1 through AXLE. The status of any upstream submission is tracked separately on Left to Solve. [OEIS A208243](https://oeis.org/A208243) · [Sun's paper](https://arxiv.org/abs/1211.1588)

## How it works

For each candidate $q$, the certificate lists the divisors of $q$ and $q+2$. If smaller divisors can produce every sum from 0 to $s$, adding a distinct divisor $d\le s+1$ extends that coverage through $s+d$. Lean verifies the divisors and the consecutive coverage, all the way through the sum of all divisors. It then checks that for every index in the finite range at least one candidate makes $p=2n-1-q$ prime. For candidates $80\le p<6400$, it uses $\gcd(p,80!)=1$: a composite number in that range would have a divisor between 2 and 79. For smaller candidates it uses Lean's primality decision procedure.

The Python verifier uses a different check. It enumerates all divisors by trial division, uses a bit set to compute all possible sums of distinct divisors, and tests each candidate prime by trial division up to its integer square root. It needs only Python 3 and the accompanying JSON file.

```sh
python verify.py
```

## Files and verification

| File | Contents |
| --- | --- |
| [oeis-a208243.R1.H1.lean](oeis-a208243.R1.H1.lean) | The proof file for the official `OMAReductions.R_oeis_a208243_R1` import. |
| [Standalone.lean](Standalone.lean) | A Mathlib-only proof with the upstream definitions and exact target inlined, followed by an axiom audit. |
| [certificates.json](certificates.json) | The 19 records, each `[q, divisors(q), divisors(q+2)]`. |
| [verify.py](verify.py) | The independent Python verifier. |
| [axle-receipt.json](axle-receipt.json) | The AXLE response as retained by the verification runner, with the echoed copy of the source omitted. |
| [default-check-receipt.json](default-check-receipt.json) | The separate verification response from Open Proof Network using the default Lean settings. |
| [exact-statement-receipt.json](exact-statement-receipt.json) | AXLE's proof verifier compared the candidate against a separately assembled specification taken from the two upstream Git blobs. Their identifiers, the full specification, the candidate digest and AXLE's full response are recorded here. |

The dedicated statement comparison verified both the definitions and the theorem, with the original Mathlib import processed and no additional axioms allowed. The returned source matched the candidate, and the proof verifier reported no failed declarations or Lean or verification errors. AXLE request `2339cba9-1ec8-4a44-8143-0165c5d90a7f` used the project's Lean version, 4.33.1. [Proof verifier documentation](https://api.axle.axiommath.ai/v1/docs/tools/verify_proof/)

To check the standalone file in a Lean 4.33.1 project with Mathlib installed, run `lake env lean Standalone.lean` from that project, supplying the file's path if needed. Both recorded runs accepted `OMA.solution`, reported no errors or failed declarations, and listed only `propext`, `Classical.choice`, and `Quot.sound` as axioms. The formal submission file uses the repository's import. The standalone file keeps the exact `IsPractical` and `H1` definitions and omits the upstream theorem bodies, which the proof does not use.

## Provenance and hashes

- Zhi-Wei Sun posed the conjecture in [OEIS A208243](https://oeis.org/A208243). The formal statement was contributed by [@eltociear](https://github.com/eltociear). Git blob `3c688113b05aa4c466074f2061995520e8a01b3d`. [Statement pull request](https://github.com/lefttosolve2/open-math-agents/pull/26349)
- [@goldjoshua81-dev](https://github.com/goldjoshua81-dev) authored the parent reduction, which splits the conjecture into the finite step and the range above 3,000. Git blob `7f686f2b53cf53c3f685442d35648e0fed77d635`. [Reduction pull request](https://github.com/lefttosolve2/open-math-agents/pull/138509)
- `oeis-a208243.R1.H1.lean` SHA-256 `1ea4b679a4ea46ec87222f9f339473f88fc7bab102f998e823b62d2ade51a38b`.
- `Standalone.lean` SHA-256 `1dda97fdcef5d8229346672b31e42f7731d46a524337a7e02f0843404d80712b`.

**中文概要。** 对 $3\le n\le3000$ 的每个整数，用 Lean 证明了 $2n-1$ 都能拆成一个素数和一个实用数 $q$，且 $q+2$ 也是实用数。孙智伟此前已用数值程序验到两亿，本次成果是前 2,998 个合格下标的形式证明。全文附独立可复算的材料。

The upstream submission uses Unix line endings. Its SHA-256 after line-ending normalization is `1dc73fc7338be8857ebb55fdcb76585874aeeb0ed4a62362d8abfdcf2095454c`.
