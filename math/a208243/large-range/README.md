# OEIS A208243 through 100,000,000,000

**Qi Wang (@augustuswindsor), with AI assistance from OpenAI Codex.**

For every integer \(3\le n\le 100{,}000{,}000{,}000\), we computed the least positive \(q\) such that \(q\) and \(q+2\) are practical and \(p=2n-1-q\) is prime. All **99,999,999,998** indices have a representation. The largest of the least values is **48,544**, attained only at **\(n=58{,}662{,}846{,}743\)**. There \(p=117{,}325{,}644{,}941\). The upper limit is **500 times** the verification bound \(2\times10^8\) attributed to Zhi-Wei Sun in the OEIS entry. The conjecture for all \(n\ge3\) remains open. [OEIS A208243](https://oeis.org/A208243) · [Sun’s conjecture paper](https://arxiv.org/abs/1211.1588)

中文简介：两个独立程序逐项核验了从 3 到 1,000 亿的所有整数。每个整数都有所需分解。把每个位置能用的最小 \(q\) 取出来，最大值是 **48,544**，只在 \(n=58{,}662{,}846{,}743\) 处出现。两个程序对 1,172 个候选值的出现次数逐项一致。随附 Lean 证明核验该位置的最小值，并证明任意固定的 \(q\) 上限都会在任意远的位置失效。整个区间的覆盖与极值唯一性由两套穷举程序核验。

## Exhaustive computation

A positive integer \(m\) is practical if every integer from 1 through \(m\) is a sum of distinct positive divisors of \(m\). Take the divisors in increasing order. If the current sums cover \([0,s]\), the next divisor \(d\le s+1\) extends coverage through \(s+d\). At the first failure to extend, the missing value \(s+1<d\le m\) cannot be filled by any later divisor. Thus checking through \(m\) gives the same practical numbers as checking through the sum of all divisors. Every odd integer greater than 1 fails to represent 2. Since 3 is not practical, \(q=1\) is also excluded. Thus every practical pair \((q,q+2)\) starts at an even \(q\), and the complement prime must be odd.

- `cover.cpp` (C++20) enumerates practical pairs by the consecutive-coverage criterion and builds a packed sieve of odd primes for each 10-billion-index interval. It applies the prime masks in increasing \(q\) order to blocks of available indices. It records each nonzero count together with the first and last index having that least \(q\).
- `practical_candidates.py` enumerates every positive divisor of each integer through 100,002 and computes the exact subset sums by bit shifts. `segmented_practical.cpp` (C++17) rebuilds the odd-prime sieve for one short segment at a time and tries the candidates in increasing order for each word of 64 indices. It records all 1,172 counts and every index attaining the interval maximum.

The candidate lists agree exactly. The ten inclusive intervals are consecutive, with the first starting at 3. Each program includes the prime positions needed to the left of its interval. We compared all **1,172 frequencies in every interval**, filled omitted zeroes in the first histogram, and reproduced each program’s total from its intervals. Exactly **494** values of \(q\) were used. Both searches allowed \(q\le100{,}000\), and every position was covered, so each first hit is the least over all positive \(q\). The final count for \(q=48{,}544\) is one in both totals.

There are **53 strict records** for the running maximum of the least \(q\). The complete table begins at \((n,q)=(3,2)\). Sorting the first occurrence of every used \(q\) by \(n\) suffices to find the records, since a later occurrence of the same \(q\) cannot set a new record. For all 53 records we separately checked the prime complement by trial division and ruled out each smaller practical-pair candidate by the same method.

## Lean theorems

`A208243Least.least_58662846743` proves that \(48{,}544\) is the least \(q\) at the extremal index. The independent certificate checks the practical pair and complement prime and rules out every smaller \(q\). The Lean theorem concerns that one index. The two exhaustive programs establish the range-wide maximum and uniqueness. [Certificate and Lean reproduction](lean/extreme/README.md)

`PracticalCutoff.no_fixed_cutoff` proves that for any natural numbers \(Q\) and \(B\), some \(n>B\) has no prime \(2n-1-q\) for any \(q\le Q\). It uses \(D=2Q+3\), \(M=(B+1)D!\), and \(n=M+Q+2\). Then \(2n-1-q=2M+(D-q)\) has the proper divisor \(D-q\). This rules out a fixed finite list of practical pairs as a proof method for the full conjecture. The included AXLE check used Lean 4.33.1, request `77160b67-9ba5-4132-966d-016de5de1d65`, and reported no errors, warnings, or failed declarations. In a Lean 4.33.1 Mathlib workspace run `lake env lean` on `lean/Obstruction.lean`.

## Data and reproduction

| File | Contents |
| --- | --- |
| [Main total](data/main-histogram.tsv) | 494 positive `q, count, first_n, last_n` rows. `first_n` and `last_n` are indices where the least valid value equals `q`. |
| [Independent total](data/independent-histogram.tsv) | `q, count` for all 1,172 candidates, including zeroes. |
| [Interval histograms](data/interval-histograms.tsv) | The ten interval tables in one file. `first_hit` and `last_hit` are absolute indices within the inclusive interval `first_n` through `last_n`. The corresponding frequencies were checked against the independent run before consolidation. |
| [Strict records](data/least-q-records.tsv) | The complete 53-row table of `n, q, p`. |
| [Maximum positions](data/max-positions.tsv) | Every index attaining the largest least `q`. |
| [Candidate list](data/candidates-100000.txt) | All practical pairs starting at `q` through 100,000, listed by their first member. |
| [Source programs](compute/) | Original C++ and Python programs, a reproducer, and a table verifier. |
| [Lean sources and receipts](lean/) | The fixed-cutoff theorem and the independent certificate package for the extremal index. |
| [SHA-256 checksums](SHA256SUMS.txt) | Integrity manifest for the source files and data. |

From this directory, check the packaged tables with Python 3.10 or later. This checks totals and interval continuity, rebuilds the strict records, and uses trial division at the record positions. The full rerun also compares each interval’s frequency table from the two programs.

```sh
python -B compute/verify.py
```

To compile and run both programs on a 64-bit host with GCC or Clang, use the following commands. The first program holds a packed prime window of approximately 1.25 GB per 10-billion-index interval. The independent program uses a much smaller window. The wrapper runs the programs sequentially.

```sh
c++ -O3 -std=c++20 compute/cover.cpp -o cover
c++ -O3 -std=c++17 compute/segmented_practical.cpp -o segmented_practical
python -B compute/reproduce.py ./cover ./segmented_practical rerun
```

In a Visual Studio x64 developer terminal use these equivalent commands.

```powershell
cl /nologo /O2 /EHsc /std:c++20 /Fe:cover.exe compute/cover.cpp
cl /nologo /O2 /EHsc /std:c++17 /Fe:segmented_practical.exe compute/segmented_practical.cpp
python -B compute/reproduce.py ./cover.exe ./segmented_practical.exe rerun
```

For a quick end-to-end check, append `--limit 1000000 --chunk 456781` to the reproduction command and use a fresh output directory. It should cover 999,998 indices and find a maximum least \(q\) of 5,694 at \(n=186{,}532\) and \(n=384{,}037\).
