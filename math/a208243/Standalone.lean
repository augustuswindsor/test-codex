import Mathlib

/-!
# A208243: Number of ways to write 2n-1 = p+q, where p is a prime, and both q and q+2 are practical numbers (A005153).

Source: https://oeis.org/A208243
Credit: @eltociear

A practical number (A005153) is a positive integer `m` such that every `k ≤ σ(m)` is a sum of
distinct divisors of `m` (`1, 2, 4, 6, 8, 12, 16, 18, ...`). `a(n)` (offset 1) counts the ways to
write `2n - 1 = p + q` with `p` prime and `q`, `q + 2` both practical. The entry conjectures
(Zhi-Wei Sun):

  a(n) > 0 for all n = 3, 4, ....

`main` states that such `p`, `q` exist for every `n ≥ 3`. "A sum of distinct divisors" is the sum
of a subset of `m.divisors`; `σ(m)` is `ArithmeticFunction.sigma 1 m`.
-/

namespace OMA.S_oeis_a208243

/-- OEIS A005153: `m > 0` and every `k ≤ σ(m)` is a sum of distinct divisors of `m`. -/
def IsPractical (m : ℕ) : Prop :=
  0 < m ∧ ∀ k ≤ ArithmeticFunction.sigma 1 m, ∃ s ⊆ m.divisors, ∑ d ∈ s, d = k

end OMA.S_oeis_a208243

-- Reduction oeis-a208243.R1 of oeis-a208243.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (3 ≤ n, n ≤ 3000); H2 is the open tail n > 3000.
-- Search (kit/search/b16.py, gmpy2/numpy): a witness (p,q) exists for 3 ≤ n ≤ 10^5 (Stewart criterion for practical numbers).
-- H1 is the finite range n ≤ 3000; H2 (n > 3000) is the open tail.

namespace OMA.R_oeis_a208243_R1

open OMA.S_oeis_a208243

/-- Finite range: the statement for `3 ≤ n` and `n ≤ 3000`. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → n ≤ 3000 → ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * n - 1 = p + q

/-- Open tail: the statement for every `n > 3000`. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n → ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * n - 1 = p + q

end OMA.R_oeis_a208243_R1

namespace OMA.A208243Finite

open OMA.S_oeis_a208243

private def admissibleDivisors (q : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (d ∣ q) && decide (d ∉ ds) &&
      decide (d ≤ ds.sum + 1) && admissibleDivisors q ds

private theorem divisorSubsum {q : ℕ} (ds : List ℕ) (hds : admissibleDivisors q ds = true) :
    ∀ m ≤ ds.sum, ∃ S : Finset ℕ, S ⊆ ds.toFinset ∧ (∀ d ∈ S, d ∣ q) ∧
      (∑ d ∈ S, d) = m := by
  induction ds with
  | nil =>
      intro m hm
      have hz : m = 0 := by simpa using hm
      subst m
      exact ⟨∅, by simp, by simp, by simp⟩
  | cons d ds ih =>
      simp only [admissibleDivisors, Bool.and_eq_true, decide_eq_true_eq] at hds
      obtain ⟨⟨⟨hd, hnd⟩, hfit⟩, htail⟩ := hds
      intro m hm
      simp only [List.sum_cons] at hm
      by_cases hsmall : m ≤ ds.sum
      · obtain ⟨S, hS, hdvd, hsum⟩ := ih htail m hsmall
        refine ⟨S, ?_, hdvd, hsum⟩
        intro x hx
        rw [List.toFinset_cons, Finset.mem_insert]
        exact Or.inr (hS hx)
      · have hdm : d ≤ m := by omega
        obtain ⟨S, hS, hdvd, hsum⟩ := ih htail (m - d) (by omega)
        have fresh : d ∉ S := fun h => hnd (List.mem_toFinset.mp (hS h))
        refine ⟨insert d S, ?_, ?_, ?_⟩
        · intro x hx
          rw [List.toFinset_cons, Finset.mem_insert]
          exact (Finset.mem_insert.mp hx).imp_right (fun h => hS h)
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hd
          · exact hdvd x hx
        · rw [Finset.sum_insert fresh, hsum]
          omega

private def certifiedPair (t : ℕ × List ℕ × List ℕ) : Bool :=
  decide (0 < t.1 ∧ (∑ d ∈ t.1.divisors, d) ≤ t.2.1.sum ∧
    (∑ d ∈ (t.1 + 2).divisors, d) ≤ t.2.2.sum) &&
    admissibleDivisors t.1 t.2.1 && admissibleDivisors (t.1 + 2) t.2.2

private def holdsOn (ok : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => ok start && holdsOn ok (start + 1) k

private theorem holdsOnSound {ok : ℕ → Bool} (k start : ℕ) (h : holdsOn ok start k = true) :
    ∀ n, start ≤ n → n < start + k → ok n = true := by
  induction k generalizing start with
  | zero =>
      intro n hlo hhi
      omega
  | succ k ih =>
      simp only [holdsOn, Bool.and_eq_true] at h
      intro n hlo hhi
      by_cases he : n = start
      · simpa [he] using h.1
      · exact ih (start + 1) h.2 n (by omega) (by omega)

private def pairs : List (ℕ × List ℕ × List ℕ) := [
  (2, [2, 1], [4, 2, 1]),
  (18, [18, 9, 6, 3, 2, 1], [20, 10, 5, 4, 2, 1]),
  (196, [196, 98, 49, 28, 14, 7, 4, 2, 1], [198, 99, 66, 33, 22, 18, 11, 9, 6, 3, 2, 1]),
  (54, [54, 27, 18, 9, 6, 3, 2, 1], [56, 28, 14, 8, 7, 4, 2, 1]),
  (160, [160, 80, 40, 32, 20, 16, 10, 8, 5, 4, 2, 1], [162, 81, 54, 27, 18, 9, 6, 3, 2, 1]),
  (126, [126, 63, 42, 21, 18, 14, 9, 7, 6, 3, 2, 1], [128, 64, 32, 16, 8, 4, 2, 1]),
  (88, [88, 44, 22, 11, 8, 4, 2, 1], [90, 45, 30, 18, 15, 10, 9, 6, 5, 3, 2, 1]),
  (30, [30, 15, 10, 6, 5, 3, 2, 1], [32, 16, 8, 4, 2, 1]),
  (64, [64, 32, 16, 8, 4, 2, 1], [66, 33, 22, 11, 6, 3, 2, 1]),
  (306, [306, 153, 102, 51, 34, 18, 17, 9, 6, 3, 2, 1], [308, 154, 77, 44, 28, 22, 14, 11, 7, 4, 2, 1]),
  (700, [700, 350, 175, 140, 100, 70, 50, 35, 28, 25, 20, 14, 10, 7, 5, 4, 2, 1], [702, 351, 234, 117, 78, 54, 39, 27, 26, 18, 13, 9, 6, 3, 2, 1]),
  (270, [270, 135, 90, 54, 45, 30, 27, 18, 15, 10, 9, 6, 5, 3, 2, 1], [272, 136, 68, 34, 17, 16, 8, 4, 2, 1]),
  (1672, [1672, 836, 418, 209, 152, 88, 76, 44, 38, 22, 19, 11, 8, 4, 2, 1], [1674, 837, 558, 279, 186, 93, 62, 54, 31, 27, 18, 9, 6, 3, 2, 1]),
  (4, [4, 2, 1], [6, 3, 2, 1]),
  (1518, [1518, 759, 506, 253, 138, 69, 66, 46, 33, 23, 22, 11, 6, 3, 2, 1], [1520, 760, 380, 304, 190, 152, 95, 80, 76, 40, 38, 20, 19, 16, 10, 8, 5, 4, 2, 1]),
  (40, [40, 20, 10, 8, 5, 4, 2, 1], [42, 21, 14, 7, 6, 3, 2, 1]),
  (414, [414, 207, 138, 69, 46, 23, 18, 9, 6, 3, 2, 1], [416, 208, 104, 52, 32, 26, 16, 13, 8, 4, 2, 1]),
  (16, [16, 8, 4, 2, 1], [18, 9, 6, 3, 2, 1]),
  (378, [378, 189, 126, 63, 54, 42, 27, 21, 18, 14, 9, 7, 6, 3, 2, 1], [380, 190, 95, 76, 38, 20, 19, 10, 5, 4, 2, 1])
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem coveredPairs : pairs.all certifiedPair = true := by decide

private def witnessPool : List ℕ := [2, 18, 196, 54, 160, 126, 88, 30, 64, 306, 700, 270, 1672, 4, 1518, 40, 414, 16, 378]

private theorem pool_eq : witnessPool = pairs.map Prod.fst := rfl

private def wheel : ℕ := 71569457046263802294811533723186532165584657342365752577109445058227039255480148842668944867280814080000000000000000000

private theorem wheel_eq : wheel = Nat.factorial 80 := by decide

private def hasPrime (p : ℕ) : Bool :=
  if p < 80 then decide p.Prime else decide (p < 6400) && (p.gcd wheel == 1)

private theorem hasPrimeSound (p : ℕ) (h : hasPrime p = true) : p.Prime := by
  by_cases hsmall : p < 80
  · simpa [hasPrime, hsmall] using h
  · simp only [hasPrime, if_neg hsmall, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro d hd hs hdiv
    have hmul : d * d ≤ p := Nat.le_sqrt.mp hs
    have hle : d ≤ 80 := by
      by_contra hgt
      have h80 : 80 * 80 ≤ d * d := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hfact : d ∣ wheel := by
      rw [wheel_eq]
      exact Nat.dvd_factorial (by omega) hle
    have hgcd := Nat.dvd_gcd hdiv hfact
    rw [h.2] at hgcd
    have := Nat.le_of_dvd (by decide : 0 < 1) hgcd
    omega

private def usable (n : ℕ) (q : ℕ) : Bool :=
  decide (q < 2 * n - 1) && hasPrime (2 * n - 1 - q)

private def witnessExists (n : ℕ) : Bool := witnessPool.any (usable n)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock0 : holdsOn witnessExists 3 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock1 : holdsOn witnessExists 53 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock2 : holdsOn witnessExists 103 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock3 : holdsOn witnessExists 153 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock4 : holdsOn witnessExists 203 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock5 : holdsOn witnessExists 253 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock6 : holdsOn witnessExists 303 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock7 : holdsOn witnessExists 353 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock8 : holdsOn witnessExists 403 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock9 : holdsOn witnessExists 453 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock10 : holdsOn witnessExists 503 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock11 : holdsOn witnessExists 553 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock12 : holdsOn witnessExists 603 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock13 : holdsOn witnessExists 653 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock14 : holdsOn witnessExists 703 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock15 : holdsOn witnessExists 753 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock16 : holdsOn witnessExists 803 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock17 : holdsOn witnessExists 853 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock18 : holdsOn witnessExists 903 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock19 : holdsOn witnessExists 953 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock20 : holdsOn witnessExists 1003 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock21 : holdsOn witnessExists 1053 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock22 : holdsOn witnessExists 1103 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock23 : holdsOn witnessExists 1153 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock24 : holdsOn witnessExists 1203 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock25 : holdsOn witnessExists 1253 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock26 : holdsOn witnessExists 1303 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock27 : holdsOn witnessExists 1353 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock28 : holdsOn witnessExists 1403 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock29 : holdsOn witnessExists 1453 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock30 : holdsOn witnessExists 1503 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock31 : holdsOn witnessExists 1553 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock32 : holdsOn witnessExists 1603 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock33 : holdsOn witnessExists 1653 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock34 : holdsOn witnessExists 1703 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock35 : holdsOn witnessExists 1753 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock36 : holdsOn witnessExists 1803 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock37 : holdsOn witnessExists 1853 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock38 : holdsOn witnessExists 1903 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock39 : holdsOn witnessExists 1953 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock40 : holdsOn witnessExists 2003 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock41 : holdsOn witnessExists 2053 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock42 : holdsOn witnessExists 2103 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock43 : holdsOn witnessExists 2153 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock44 : holdsOn witnessExists 2203 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock45 : holdsOn witnessExists 2253 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock46 : holdsOn witnessExists 2303 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock47 : holdsOn witnessExists 2353 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock48 : holdsOn witnessExists 2403 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock49 : holdsOn witnessExists 2453 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock50 : holdsOn witnessExists 2503 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock51 : holdsOn witnessExists 2553 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock52 : holdsOn witnessExists 2603 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock53 : holdsOn witnessExists 2653 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock54 : holdsOn witnessExists 2703 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock55 : holdsOn witnessExists 2753 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock56 : holdsOn witnessExists 2803 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock57 : holdsOn witnessExists 2853 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock58 : holdsOn witnessExists 2903 50 = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repBlock59 : holdsOn witnessExists 2953 50 = true := rfl

private theorem allWitnesses (n : ℕ) (hn : 3 ≤ n) (hmax : n ≤ 3000) :
    witnessExists n = true := by
  let i := (n - 3) / 50
  have ilo : 3 + i * 50 ≤ n := by dsimp [i]; omega
  have ihi : n < 3 + i * 50 + 50 := by dsimp [i]; omega
  have bound : i ≤ 59 := by dsimp [i]; omega
  interval_cases i
  · exact holdsOnSound _ _ repBlock0 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock1 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock2 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock3 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock4 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock5 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock6 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock7 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock8 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock9 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock10 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock11 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock12 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock13 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock14 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock15 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock16 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock17 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock18 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock19 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock20 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock21 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock22 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock23 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock24 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock25 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock26 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock27 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock28 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock29 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock30 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock31 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock32 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock33 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock34 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock35 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock36 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock37 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock38 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock39 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock40 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock41 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock42 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock43 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock44 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock45 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock46 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock47 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock48 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock49 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock50 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock51 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock52 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock53 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock54 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock55 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock56 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock57 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock58 _ (by omega) (by omega)
  · exact holdsOnSound _ _ repBlock59 _ (by omega) (by omega)

private theorem coveringDivisors (q : ℕ) (hq : 0 < q) (ds : List ℕ)
    (hsize : (∑ d ∈ q.divisors, d) ≤ ds.sum)
    (hvalid : admissibleDivisors q ds = true) : IsPractical q := by
  refine ⟨hq, ?_⟩
  intro m hm
  rw [ArithmeticFunction.sigma_one_apply] at hm
  obtain ⟨S, _, hd, hs⟩ := divisorSubsum ds hvalid m (hm.trans hsize)
  exact ⟨S, fun d h => Nat.mem_divisors.mpr ⟨hd d h, ne_of_gt hq⟩, hs⟩

private theorem verifiedRange (n : ℕ) (hn : 3 ≤ n) (hmax : n ≤ 3000) :
    ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * n - 1 = p + q := by
  obtain ⟨q, hq, htest⟩ := List.any_eq_true.mp (allWitnesses n hn hmax)
  rw [pool_eq] at hq
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
  have hpair := List.all_eq_true.mp coveredPairs t ht
  simp only [usable, Bool.and_eq_true, decide_eq_true_eq] at htest
  simp only [certifiedPair, Bool.and_eq_true, decide_eq_true_eq] at hpair
  exact ⟨2 * n - 1 - t.1, t.1, hasPrimeSound _ htest.2,
    coveringDivisors _ hpair.1.1.1 _ hpair.1.1.2.1 hpair.1.2,
    coveringDivisors _ (by omega) _ hpair.1.1.2.2 hpair.2, by omega⟩

end OMA.A208243Finite

theorem OMA.solution : OMA.R_oeis_a208243_R1.H1 := OMA.A208243Finite.verifiedRange

#print axioms OMA.solution
