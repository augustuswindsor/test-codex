import Mathlib

namespace PracticalCutoff

def IsPractical (m : ℕ) : Prop :=
  0 < m ∧ ∀ k ≤ ArithmeticFunction.sigma 1 m, ∃ s ⊆ m.divisors, ∑ d ∈ s, d = k

def smallSum (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | b+1 => smallSum m b + if b ∣ m then b else 0

theorem smallSum_eq (m b : ℕ) :
    smallSum m b = ∑ d ∈ Finset.range b, if d ∣ m then d else 0 := by
  induction b with
  | zero => simp [smallSum]
  | succ b ih => simp [smallSum, Finset.sum_range_succ, ih]

theorem missing_sum (m r : ℕ) (hm : 0 < m) (hr : r ≤ m)
    (hsmall : smallSum m (r+1) < r) : ¬ IsPractical m := by
  rintro ⟨_, practical⟩
  have hself : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have htotal : m ≤ ArithmeticFunction.sigma 1 m := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact Finset.single_le_sum (fun (d : ℕ) _ => Nat.zero_le d) hself
  obtain ⟨s, hsub, hsum⟩ := practical r (hr.trans htotal)
  have hbound : s ⊆ (Finset.range (r+1)).filter (fun d => d ∣ m) := by
    intro d hd
    have hs : d ≤ ∑ i ∈ s, i := Finset.single_le_sum (fun (i : ℕ) _ => Nat.zero_le i) hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (Nat.mem_divisors.mp (hsub hd)).1⟩
  have hle : (∑ d ∈ s, d) ≤ ∑ d ∈ (Finset.range (r+1)).filter (fun i => i ∣ m), d :=
    Finset.sum_le_sum_of_subset_of_nonneg hbound (fun i _ _ => Nat.zero_le i)
  rw [Finset.sum_filter] at hle
  rw [← smallSum_eq] at hle
  omega

end PracticalCutoff

set_option maxRecDepth 16000
set_option maxHeartbeats 0

namespace A208243Least

open PracticalCutoff

def Represents (n q : ℕ) : Prop :=
  IsPractical q ∧ IsPractical (q + 2) ∧ Nat.Prime (2*n-1-q)

private theorem practical_even {m : ℕ} (hm : IsPractical m) (hsize : 2 ≤ m) :
    2 ∣ m := by
  by_contra h₂
  have hsum : smallSum m 3 = 1 := by simp [smallSum, h₂]
  exact missing_sum m 2 (by omega) hsize (by rw [hsum]; decide) hm

private theorem practical_three {m : ℕ} (hm : IsPractical m) (hsize : 4 ≤ m)
    (hmod : m % 4 = 2) : 3 ∣ m := by
  by_contra h₃
  have h₂ := practical_even hm (by omega)
  have h₄ : ¬4 ∣ m := by
    intro h
    have he := Nat.mod_eq_zero_of_dvd h
    omega
  have hsum : smallSum m 5 = 3 := by simp [smallSum, h₂, h₃, h₄]
  exact missing_sum m 4 (by omega) hsize (by rw [hsum]; decide) hm

private theorem represents_classes {n q : ℕ} (h : Represents n q) (hq : 4 ≤ q) :
    q % 12 = 4 ∨ q % 12 = 6 := by
  have heven := Nat.mod_eq_zero_of_dvd (practical_even h.1 (by omega))
  by_cases hx : q % 4 = 2
  · have hy := Nat.mod_eq_zero_of_dvd (practical_three h.1 hq hx)
    omega
  · have hplus : (q + 2) % 4 = 2 := by omega
    have hy := Nat.mod_eq_zero_of_dvd (practical_three h.2.1 (by omega) hplus)
    omega

private def obstruct (m r : ℕ) : Bool :=
  decide (0 < m ∧ r ≤ m ∧ smallSum m (r + 1) < r)

private theorem obstruct_sound {m r : ℕ} (h : obstruct m r = true) : ¬ IsPractical m := by
  have h' : 0 < m ∧ r ≤ m ∧ smallSum m (r + 1) < r := of_decide_eq_true h
  exact missing_sum m r h'.1 h'.2.1 h'.2.2

private def composite (p d : ℕ) : Bool :=
  decide (1 < d ∧ d < p ∧ d ∣ p)

private theorem composite_sound {p d : ℕ} (h : composite p d = true) : ¬ Nat.Prime p := by
  have h' : 1 < d ∧ d < p ∧ d ∣ p := of_decide_eq_true h
  intro hp
  rcases (Nat.dvd_prime hp).mp h'.2.2 with he | he <;> omega

/-- Residue class of the code encodes which condition fails. -/
private def checkRow (n q code : ℕ) : Bool :=
  if code % 3 = 0 then obstruct q (code / 3)
  else if code % 3 = 1 then obstruct (q+2) (code / 3)
  else composite (2*n-1-q) (code / 3)

private theorem checkRow_sound {n q code : ℕ} (h : checkRow n q code = true) :
    ¬ Represents n q := by
  intro hw
  by_cases h₀ : code % 3 = 0
  · exact obstruct_sound (r := code/3) (by simpa [checkRow, h₀] using h) hw.1
  · by_cases h₁ : code % 3 = 1
    · exact obstruct_sound (r := code/3) (by simpa [checkRow, h₀, h₁] using h) hw.2.1
    · exact composite_sound (d := code/3) (by simpa [checkRow, h₀, h₁] using h) hw.2.2

private def checkBlock (n r : ℕ) (start : ℕ) : List ℕ → Bool
  | [] => true
  | code :: tail => checkRow n (12*start+r) code && checkBlock n r (start+1) tail

private def Covered (n r a b : ℕ) : Prop :=
  ∀ i, a ≤ i → i < b → ¬ Represents n (12*i+r)

private theorem block_sound {n r : ℕ} (codes : List ℕ) (start : ℕ)
    (h : checkBlock n r start codes = true) : Covered n r start (start + codes.length) := by
  induction codes generalizing start with
  | nil =>
      intro i hlo hhi
      simp only [List.length_nil, Nat.add_zero] at hhi
      omega
  | cons code tail ih =>
      simp only [checkBlock, Bool.and_eq_true] at h
      intro i hlo hhi
      by_cases he : i = start
      · subst i
        exact checkRow_sound h.1
      · simp only [List.length_cons] at hhi
        exact ih (start+1) h.2 i (by omega) (by omega)

private theorem covered_empty (n r : ℕ) : Covered n r 0 0 := by
  intro i hlo hhi
  omega

private theorem covered_join {n r a b c : ℕ} (h₁ : Covered n r a b) (h₂ : Covered n r b c) :
    Covered n r a c := by
  intro i ha hc
  by_cases hi : i < b
  · exact h₁ i ha hi
  · exact h₂ i (by omega) hc

private theorem no_less {n Q a b : ℕ} (h₄ : Covered n 4 0 a) (h₆ : Covered n 6 0 b)
    (ha : Q ≤ 12*a+4) (hb : Q ≤ 12*b+6) (h₂ : ¬ Represents n 2) :
    ∀ q < Q, ¬ Represents n q := by
  intro q hlt h
  by_cases hq₀ : q = 0
  · subst q
    have hpos := h.1.1
    omega
  · by_cases hq₁ : q = 1
    · subst q
      have htwo : 2 ∣ (1+2 : ℕ) := practical_even h.2.1 (by decide)
      exact (by decide : ¬2 ∣ (1+2 : ℕ)) htwo
    · by_cases hq₂ : q = 2
      · subst q
        exact h₂ h
      · have he := Nat.mod_eq_zero_of_dvd (practical_even h.1 (by omega))
        rcases represents_classes h (by omega) with hq | hq
        · have heq : 12*(q/12)+4 = q := by omega
          exact h₄ (q/12) (by omega) (by omega) (by simpa [heq] using h)
        · have heq : 12*(q/12)+6 = q := by omega
          exact h₆ (q/12) (by omega) (by omega) (by simpa [heq] using h)

-- The generator inserts the three divisor-subsum lemmas from the prior checked
-- finite-range proof below, with the definition of IsPractical above.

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

private theorem coveringDivisors (q : ℕ) (hq : 0 < q) (ds : List ℕ)
    (hsize : (∑ d ∈ q.divisors, d) ≤ ds.sum)
    (hvalid : admissibleDivisors q ds = true) : IsPractical q := by
  refine ⟨hq, ?_⟩
  intro m hm
  rw [ArithmeticFunction.sigma_one_apply] at hm
  obtain ⟨S, _, hd, hs⟩ := divisorSubsum ds hvalid m (hm.trans hsize)
  exact ⟨S, fun d h => Nat.mem_divisors.mpr ⟨hd d h, ne_of_gt hq⟩, hs⟩

private def binaryExp : List Bool → ℕ
  | [] => 0
  | b :: bs => binaryExp bs + binaryExp bs + if b then 1 else 0

private def binaryPow (p a : ℕ) : List Bool → ℕ
  | [] => 1
  | b :: bs =>
    (binaryPow p a bs * binaryPow p a bs * (if b then a else 1)) % p

private theorem binaryPow_cast (p a : ℕ) (bs : List Bool) :
    (↑(binaryPow p a bs) : ZMod p) = (↑a : ZMod p) ^ binaryExp bs := by
  induction bs with
  | nil => simp [binaryPow, binaryExp]
  | cons b bs ih =>
      rw [binaryPow, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ih, binaryExp,
        pow_add, pow_add]
      cases b <;> simp

private theorem checked_pow {p a e r : ℕ} (bits : List Bool)
    (he : binaryExp bits = e) (hr : binaryPow p a bits = r) :
    (↑a : ZMod p)^e = (↑r : ZMod p) := by
  rw [← he, ← binaryPow_cast, hr]

private theorem checked_pow_ne_one {p a e r : ℕ} (bits : List Bool)
    (he : binaryExp bits = e) (hr : binaryPow p a bits = r) (hh : ¬ Nat.ModEq p r 1) :
    (↑a : ZMod p)^e ≠ 1 := by
  intro h
  apply hh
  apply (ZMod.natCast_eq_natCast_iff r 1 p).mp
  rw [← checked_pow bits he hr]
  simpa using h

private theorem same_prime_dvd {d p : ℕ} (hd : Nat.Prime d) (hp : Nat.Prime p)
    (h : d ∣ p) : d = p :=
  ((Nat.dvd_prime hp).mp h).resolve_left hd.ne_one

private theorem prime_2 : Nat.Prime 2 := by norm_num

private theorem prime_3 : Nat.Prime 3 := by norm_num

private theorem prime_29 : Nat.Prime 29 := by norm_num

private theorem prime_31 : Nat.Prime 31 := by norm_num

private theorem prime_37 : Nat.Prime 37 := by norm_num

private theorem prime_41 : Nat.Prime 41 := by norm_num

private theorem prime_5 : Nat.Prime 5 := by norm_num

private theorem prime_7 : Nat.Prime 7 := by norm_num

private theorem prime_13 : Nat.Prime 13 := by norm_num

private theorem prime_149 : Nat.Prime 149 := by norm_num

private theorem prime_50363 : Nat.Prime 50363 := by
  apply lucas_primality 50363 ((2 : ℕ) : ZMod 50363)
  · exact checked_pow (r := 1) [false, true, false, true, true, true, false, true, false, false, true, false, false, false, true, true] (by decide +kernel) (by decide +kernel)
  · intro d hd hdiv
    rw [show (50363 : ℕ) - 1 = (2 * (13 * (13 * 149))) by decide +kernel] at hdiv
    simp only [hd.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have he : d = 2 := same_prime_dvd hd prime_2 h
      subst d
      exact checked_pow_ne_one (r := 50362) [true, false, true, true, true, false, true, false, false, true, false, false, false, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 13 := same_prime_dvd hd prime_13 h
      subst d
      exact checked_pow_ne_one (r := 7034) [false, true, false, false, false, true, false, false, true, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 13 := same_prime_dvd hd prime_13 h
      subst d
      exact checked_pow_ne_one (r := 7034) [false, true, false, false, false, true, false, false, true, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 149 := same_prime_dvd hd prime_149 h
      subst d
      exact checked_pow_ne_one (r := 13651) [false, true, false, false, true, false, true, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_838040321 : Nat.Prime 838040321 := by
  apply lucas_primality 838040321 ((7 : ℕ) : ZMod 838040321)
  · exact checked_pow (r := 1) [false, false, false, false, false, false, false, false, true, true, false, true, true, true, true, false, true, true, false, false, true, true, true, true, true, false, false, false, true, true] (by decide +kernel) (by decide +kernel)
  · intro d hd hdiv
    rw [show (838040321 : ℕ) - 1 = (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (5 * (13 * 50363)))))))))) by decide +kernel] at hdiv
    simp only [hd.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h | h | h | h | h
    · have he : d = 2 := same_prime_dvd hd prime_2 h
      subst d
      exact checked_pow_ne_one (r := 838040320) [false, false, false, false, false, false, false, true, true, false, true, true, true, true, false, true, true, false, false, true, true, true, true, true, false, false, false, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := same_prime_dvd hd prime_2 h
      subst d
      exact checked_pow_ne_one (r := 838040320) [false, false, false, false, false, false, false, true, true, false, true, true, true, true, false, true, true, false, false, true, true, true, true, true, false, false, false, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := same_prime_dvd hd prime_2 h
      subst d
      exact checked_pow_ne_one (r := 838040320) [false, false, false, false, false, false, false, true, true, false, true, true, true, true, false, true, true, false, false, true, true, true, true, true, false, false, false, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := same_prime_dvd hd prime_2 h
      subst d
      exact checked_pow_ne_one (r := 838040320) [false, false, false, false, false, false, false, true, true, false, true, true, true, true, false, true, true, false, false, true, true, true, true, true, false, false, false, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := same_prime_dvd hd prime_2 h
      subst d
      exact checked_pow_ne_one (r := 838040320) [false, false, false, false, false, false, false, true, true, false, true, true, true, true, false, true, true, false, false, true, true, true, true, true, false, false, false, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := same_prime_dvd hd prime_2 h
      subst d
      exact checked_pow_ne_one (r := 838040320) [false, false, false, false, false, false, false, true, true, false, true, true, true, true, false, true, true, false, false, true, true, true, true, true, false, false, false, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := same_prime_dvd hd prime_2 h
      subst d
      exact checked_pow_ne_one (r := 838040320) [false, false, false, false, false, false, false, true, true, false, true, true, true, true, false, true, true, false, false, true, true, true, true, true, false, false, false, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := same_prime_dvd hd prime_2 h
      subst d
      exact checked_pow_ne_one (r := 838040320) [false, false, false, false, false, false, false, true, true, false, true, true, true, true, false, true, true, false, false, true, true, true, true, true, false, false, false, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 5 := same_prime_dvd hd prime_5 h
      subst d
      exact checked_pow_ne_one (r := 564476001) [false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 13 := same_prime_dvd hd prime_13 h
      subst d
      exact checked_pow_ne_one (r := 157139593) [false, false, false, false, false, false, false, false, true, true, true, false, false, true, false, true, true, true, true, false, true, false, true, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 50363 := same_prime_dvd hd prime_50363 h
      subst d
      exact checked_pow_ne_one (r := 225021600) [false, false, false, false, false, false, false, false, true, false, false, false, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_117325644941 : Nat.Prime 117325644941 := by
  apply lucas_primality 117325644941 ((3 : ℕ) : ZMod 117325644941)
  · exact checked_pow (r := 1) [false, false, true, true, false, false, false, true, false, false, true, false, false, false, true, false, true, true, true, false, false, true, false, false, true, false, false, false, true, false, true, false, true, true, false, true, true] (by decide +kernel) (by decide +kernel)
  · intro d hd hdiv
    rw [show (117325644941 : ℕ) - 1 = (2 * (2 * (5 * (7 * 838040321)))) by decide +kernel] at hdiv
    simp only [hd.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have he : d = 2 := same_prime_dvd hd prime_2 h
      subst d
      exact checked_pow_ne_one (r := 117325644940) [false, true, true, false, false, false, true, false, false, true, false, false, false, true, false, true, true, true, false, false, true, false, false, true, false, false, false, true, false, true, false, true, true, false, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := same_prime_dvd hd prime_2 h
      subst d
      exact checked_pow_ne_one (r := 117325644940) [false, true, true, false, false, false, true, false, false, true, false, false, false, true, false, true, true, true, false, false, true, false, false, true, false, false, false, true, false, true, false, true, true, false, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 5 := same_prime_dvd hd prime_5 h
      subst d
      exact checked_pow_ne_one (r := 35027985533) [false, false, true, true, true, false, false, false, false, false, true, false, true, true, true, false, true, false, false, false, false, true, false, true, false, true, true, false, true, true, true, false, true, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 7 := same_prime_dvd hd prime_7 h
      subst d
      exact checked_pow_ne_one (r := 58031032850) [false, false, true, false, true, false, false, false, false, false, true, true, true, false, false, true, true, false, true, false, false, false, false, false, true, true, true, false, false, true, true, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 838040321 := same_prime_dvd hd prime_838040321 h
      subst d
      exact checked_pow_ne_one (r := 9356625935) [false, false, true, true, false, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem sigma_0 : ArithmeticFunction.sigma 1 48544 = 100548 := by
  rw [show (48544 : ℕ) = (2^5) * (37^1) * (41^1) by decide +kernel]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show ((2^5) * (37^1) : ℕ).gcd (41^1) = 1 by decide +kernel)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show ((2^5) : ℕ).gcd (37^1) = 1 by decide +kernel)]
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (i := 5) prime_2]
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) prime_37]
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) prime_41]
  decide +kernel

private theorem sigma_1 : ArithmeticFunction.sigma 1 48546 = 115200 := by
  rw [show (48546 : ℕ) = (2^1) * (3^3) * (29^1) * (31^1) by decide +kernel]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show ((2^1) * (3^3) * (29^1) : ℕ).gcd (31^1) = 1 by decide +kernel)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show ((2^1) * (3^3) : ℕ).gcd (29^1) = 1 by decide +kernel)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show ((2^1) : ℕ).gcd (3^3) = 1 by decide +kernel)]
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) prime_2]
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (i := 3) prime_3]
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) prime_29]
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) prime_31]
  decide +kernel

private theorem checked_4_0 : Covered 58662846743 4 0 64 :=
  block_sound [59, 4415, 23, 17, 41, 607883, 53, 35, 17, 23, 24, 40, 24, 17, 24, 40,
    23, 41, 17, 59, 24, 40, 24, 17, 24, 464045, 24, 48, 17, 35, 23, 48,
    24, 17, 24, 40, 113, 23, 17, 40, 35, 40, 24, 17, 23, 131, 24, 48,
    17, 96, 24, 23, 24, 17, 24, 48, 41, 53, 17, 48, 24, 121, 35, 17] 0 (by decide +kernel)

private theorem checked_4_64 : Covered 58662846743 4 64 128 :=
  block_sound [24, 23, 89, 48, 17, 41, 24, 48, 23, 17, 53, 40, 59, 143, 17, 23,
    24, 40, 41, 17, 35, 80405, 23, 48, 17, 40, 24, 53, 24, 17, 24, 35,
    24, 96, 17, 40, 23, 215, 24, 17, 24, 40, 35, 23, 17, 71, 113, 40,
    24, 17, 23, 48, 24, 35, 17, 40, 24, 23, 24, 17, 89, 53, 24, 48] 64 (by decide +kernel)

private theorem checked_4_128 : Covered 58662846743 4 128 192 :=
  block_sound [17, 96, 24, 95, 71, 17, 41, 23, 24, 96, 17, 35, 24, 40, 23, 17,
    24, 96, 24, 41, 17, 23, 35, 48, 59, 17, 24, 71, 23, 491, 17, 53,
    41, 35, 95, 17, 24, 40, 24, 48, 17, 96, 23, 59, 35, 17, 24, 48,
    53, 23, 17, 40, 24, 92609, 89, 17, 23, 96, 41, 48, 17, 40, 59, 23] 128 (by decide +kernel)

private theorem checked_4_192 : Covered 58662846743 4 192 256 :=
  block_sound [24, 17, 35, 40, 24, 220, 17, 41, 24, 71, 24, 17, 24, 23, 24, 48,
    17, 59, 53, 89, 23, 17, 24, 40, 35, 96, 17, 23, 24, 113, 24, 17,
    71, 41, 23, 35, 17, 125, 24, 40, 24, 17, 24, 48, 24, 192, 17, 40,
    23, 96, 24, 17, 53, 40, 24, 23, 17, 35, 24, 41, 24, 17, 23, 95] 192 (by decide +kernel)

private theorem checked_4_256 : Covered 58662846743 4 256 320 :=
  block_sound [24, 96, 17, 48, 35, 23, 24, 17, 41, 96, 59, 48, 17, 89, 71, 35,
    24, 17, 24, 23, 24, 41, 17, 48, 24, 40, 23, 17, 24, 59, 95, 48,
    17, 23, 41, 48, 24, 17, 24, 53, 23, 96, 17, 40, 24, 192, 24, 17,
    35, 96, 24, 48, 17, 40, 23, 48, 53, 17, 24, 35, 41, 23, 17, 48] 256 (by decide +kernel)

private theorem checked_4_320 : Covered 58662846743 4 320 384 :=
  block_sound [24, 40, 24, 17, 23, 395, 35, 89, 17, 41, 24, 23, 113, 17, 24, 48,
    24, 35, 17, 71, 24, 40, 41, 17, 24, 23, 53, 48, 17, 121, 24, 40,
    23, 17, 24, 41, 89, 161, 17, 23, 24, 59, 71, 17, 24, 40, 23, 48,
    17, 113, 35, 40, 24, 17, 24, 40, 24, 96, 17, 95, 23, 35, 24, 17] 320 (by decide +kernel)

private theorem checked_4_384 : Covered 58662846743 4 384 448 :=
  block_sound [24, 71, 24, 23, 17, 40, 24, 48, 35, 17, 23, 48, 24, 53, 17, 59,
    24, 23, 24, 17, 24, 40, 113, 41, 17, 96, 95, 40, 24, 17, 35, 23,
    24, 96, 17, 40, 41, 121, 23, 17, 24, 35, 24, 48, 17, 23, 24, 53,
    24, 17, 24, 48, 23, 59, 17, 48, 24, 95, 24, 17, 24, 192, 41, 35] 384 (by decide +kernel)

private theorem checked_4_448 : Covered 58662846743 4 448 512 :=
  block_sound [17, 40, 23, 48, 24, 17, 71, 40, 59, 23, 17, 41, 24, 192, 24, 17,
    23, 53, 24, 48, 17, 35, 24, 23, 41, 17, 24, 59, 24, 71, 17, 48,
    35, 23273, 53, 17, 24, 23, 24, 48, 17, 96, 24, 35, 23, 17, 59, 40,
    24, 96, 17, 23, 71, 89, 35, 17, 24, 96, 23, 48, 17, 40, 24, 41] 448 (by decide +kernel)

private theorem checked_4_512 : Covered 58662846743 4 512 576 :=
  block_sound [24, 17, 24, 40, 53, 113, 17, 40, 23, 292, 24, 17, 35, 40, 24, 23,
    17, 96, 89, 40, 59, 17, 23, 35, 24, 41, 17, 48, 24, 23, 24, 17,
    24, 40, 35, 48, 17, 292, 41, 59, 24, 17, 113, 23, 24, 35, 17, 89,
    24, 40, 23, 17, 24, 95, 24, 53, 17, 23, 59, 48, 24, 17, 24, 40] 512 (by decide +kernel)

private theorem checked_4_576 : Covered 58662846743 4 576 640 :=
  block_sound [23, 96, 17, 35, 24, 40, 24, 17, 53, 40, 24, 48, 17, 41, 23, 113,
    71, 17, 24, 48, 95, 23, 17, 48, 24, 35, 41, 17, 23, 192, 24, 48,
    17, 40, 24, 23, 35, 17, 24, 41, 24, 89, 17, 48, 24, 192, 24, 17,
    24, 23, 24, 59, 17, 40, 24, 48, 23, 17, 35, 53, 24, 192, 17, 23] 576 (by decide +kernel)

private theorem checked_4_640 : Covered 58662846743 4 640 704 :=
  block_sound [24, 41, 24, 17, 24, 35, 23, 48, 17, 96, 24, 40, 53, 17, 41, 48,
    35, 220, 17, 40, 23, 71, 24, 17, 24, 59, 24, 23, 17, 53, 24, 40,
    24, 17, 23, 89, 24, 220, 17, 48, 41, 23, 24, 17, 59, 121, 53, 48,
    17, 35, 24, 48, 24, 17, 24, 23, 24, 96, 17, 40, 35, 40, 23, 17] 640 (by decide +kernel)

private theorem checked_4_704 : Covered 58662846743 4 704 768 :=
  block_sound [89, 40, 41, 71, 17, 23, 24, 35, 24, 17, 24, 48, 23, 192, 17, 41,
    53, 96, 35, 17, 24, 40, 24, 48, 17, 40, 23, 48, 41, 17, 24, 40,
    24, 23, 17, 113, 24, 59, 24, 17, 23, 41, 24, 48, 17, 40, 24, 23,
    24, 17, 53, 35, 24, 4463, 17, 48, 59, 40, 89, 17, 24, 23, 35, 48] 704 (by decide +kernel)

private theorem checked_4_768 : Covered 58662846743 4 768 832 :=
  block_sound [17, 96, 24, 41, 23, 17, 24, 48, 71, 35, 17, 23, 24, 121, 95, 17,
    41, 40, 23, 48, 17, 40, 24, 89, 24, 17, 24, 40, 24, 41, 17, 35,
    23, 96, 24, 17, 24, 53, 24, 23, 17, 40, 35, 48, 24, 17, 23, 48,
    24, 59, 17, 48, 89, 23, 53, 17, 24, 96, 24, 48, 17, 192, 24, 40] 768 (by decide +kernel)

private theorem checked_4_832 : Covered 58662846743 4 832 896 :=
  block_sound [35, 17, 24, 23, 41, 384, 17, 53, 24, 96, 23, 17, 95, 71, 24, 48,
    17, 23, 113, 48, 24, 17, 35, 59, 23, 96, 17, 48, 24, 40, 41, 17,
    24, 35, 24, 48, 17, 40, 23, 48, 24, 17, 59, 41, 35, 23, 17, 40,
    24, 40, 24, 17, 23, 125, 24, 35, 17, 121, 53, 23, 24, 17, 24, 48] 832 (by decide +kernel)

private theorem checked_4_896 : Covered 58662846743 4 896 960 :=
  block_sound [24, 96, 17, 48, 24, 41, 24, 17, 24, 23, 95, 53, 17, 35, 24, 40,
    23, 17, 41, 40, 24, 220, 17, 23, 35, 40, 24, 17, 53, 121, 23, 41,
    17, 179, 24, 35, 24, 17, 24, 40, 89, 71, 17, 40, 23, 53, 35, 17,
    24, 40, 24, 23, 17, 364, 59, 48, 24, 17, 23, 48, 24, 192, 17, 40] 896 (by decide +kernel)

private theorem checked_4_960 : Covered 58662846743 4 960 1024 :=
  block_sound [71, 23, 24, 17, 35, 89, 41, 48, 17, 59, 24, 40, 24, 17, 24, 23,
    24, 96, 17, 41, 24, 329, 23, 17, 24, 96, 35, 48, 17, 23, 24, 48,
    41, 17, 89, 48, 23, 35, 17, 95, 24, 40, 24, 17, 24, 41, 71, 59,
    17, 53, 23, 48, 24, 17, 24, 48, 24, 23, 17, 35, 24, 192, 24, 17] 960 (by decide +kernel)

private theorem checked_4_1024 : Covered 58662846743 4 1024 1088 :=
  block_sound [23, 96, 53, 48, 17, 71, 35, 23, 24, 17, 24, 113, 24, 192, 17, 48,
    24, 35, 24, 17, 41, 23, 24, 48, 17, 40, 24, 48, 23, 17, 24, 40,
    24, 41, 17, 23, 53, 95, 24, 17, 59, 40, 23, 48, 17, 192, 41, 40,
    113, 17, 35, 71, 24, 53, 17, 40, 23, 89, 24, 17, 24, 35, 24, 23] 1024 (by decide +kernel)

private theorem checked_4_1088 : Covered 58662846743 4 1088 1152 :=
  block_sound [17, 40, 24, 40, 95, 17, 23, 48, 35, 96, 17, 48, 24, 23, 59, 17,
    24, 96, 24, 35, 17, 41, 89, 53, 24, 17, 24, 23, 24, 192, 17, 40,
    24, 59, 23, 17, 24, 40, 24, 48, 17, 23, 24, 40, 24, 17, 24, 41,
    23, 96, 17, 89, 35, 121, 24, 17, 71, 53, 113, 48, 17, 192, 23, 35] 1088 (by decide +kernel)

private theorem checked_4_1152 : Covered 58662846743 4 1152 1216 :=
  block_sound [24, 17, 95, 40, 24, 23, 17, 59, 24, 41, 35, 17, 23, 179, 24, 71,
    17, 40, 24, 23, 24, 17, 41, 40, 24, 96, 17, 53, 24, 40, 24, 17,
    35, 23, 24, 41, 17, 384, 71, 40, 23, 17, 24, 35, 53, 59, 17, 23,
    41, 8909, 24, 17, 24, 40, 23, 48, 17, 40, 24, 40, 24, 17, 24, 48] 1152 (by decide +kernel)

private theorem checked_4_1216 : Covered 58662846743 4 1216 1280 :=
  block_sound [59, 35, 17, 48, 23, 292, 24, 17, 24, 96, 41, 23, 17, 40, 53, 48,
    24, 17, 23, 59, 71, 215, 17, 35, 24, 23, 24, 17, 24, 40, 24, 53,
    17, 96, 35, 40, 41, 17, 59, 23, 24, 113, 17, 71, 24, 35, 23, 17,
    53, 41, 24, 48, 17, 23, 24, 40, 35, 17, 24, 40, 23, 192, 17, 48] 1216 (by decide +kernel)

private theorem checked_4_1280 : Covered 58662846743 4 1280 1344 :=
  block_sound [24, 53, 71, 17, 89, 121, 24, 48, 17, 40, 23, 41, 59, 17, 35, 40,
    24, 23, 17, 40, 24, 40, 24, 17, 23, 35, 24, 48, 17, 95, 24, 23,
    24, 17, 24, 53, 35, 41, 17, 48, 24, 96, 24, 17, 24, 23, 24, 35,
    17, 40, 41, 113, 23, 17, 24, 40, 24, 15929, 17, 23, 95, 40, 89, 17] 1280 (by decide +kernel)

private theorem checked_4_1344 : Covered 58662846743 4 1344 1408 :=
  block_sound [24, 96, 23, 48, 17, 35, 24, 71, 24, 17, 24, 40, 41, 192, 17, 40,
    23, 96, 24, 17, 24, 40, 53, 23, 17, 41, 24, 35, 24, 17, 23, 48,
    24, 96, 17, 40, 24, 23, 35, 17, 24, 40, 24, 59, 17, 192, 24, 48,
    24, 17, 24, 23, 24, 71, 17, 48, 53, 40, 23, 17, 35, 113, 59, 48] 1344 (by decide +kernel)

private theorem checked_4_1408 : Covered 58662846743 4 1408 1472 :=
  block_sound [17, 23, 24, 48, 24, 17, 24, 35, 23, 53, 17, 40, 71, 41, 24, 17,
    24, 59, 35, 48, 17, 89, 23, 48, 24, 17, 41, 48, 24, 23, 17, 40,
    24, 413, 113, 17, 23, 384, 24, 41, 17, 96, 24, 23, 24, 17, 24, 40,
    24, 96, 17, 35, 41, 40, 24, 17, 95, 23, 71, 48, 17, 40, 35, 48] 1408 (by decide +kernel)

private theorem checked_4_1472 : Covered 58662846743 4 1472 1536 :=
  block_sound [23, 17, 24, 48, 24, 384, 17, 23, 24, 35, 59, 17, 24, 53, 23, 89,
    17, 71, 24, 40, 35, 17, 24, 95, 24, 96, 17, 41, 23, 59, 53, 17,
    24, 40, 24, 23, 17, 40, 24, 40, 41, 17, 23, 48, 89, 192, 17, 53,
    59, 23, 24, 17, 24, 35, 95, 48, 17, 251, 24, 48, 24, 17, 24, 23] 1472 (by decide +kernel)

private theorem checked_4_1536 : Covered 58662846743 4 1536 1600 :=
  block_sound [35, 96, 17, 59, 24, 40, 23, 17, 24, 89, 24, 35, 17, 23, 24, 41,
    24, 17, 24, 48, 23, 95, 17, 40, 24, 96, 24, 17, 41, 40, 24, 48,
    17, 35, 23, 48, 24, 17, 89, 40, 24, 23, 17, 48, 35, 71, 24, 17,
    23, 995, 24, 53, 17, 19085, 41, 23, 24, 17, 24, 40, 59, 192, 17, 48] 1536 (by decide +kernel)

private theorem checked_4_1600 : Covered 58662846743 4 1600 1664 :=
  block_sound [24, 40, 35, 17, 53, 23, 24, 48, 17, 475583, 24, 48, 23, 17, 24, 59,
    41, 96, 17, 23, 24, 53, 24, 17, 35, 40, 23, 71, 17, 41, 24, 48,
    89, 17, 59, 35, 24, 384, 17, 48, 23, 96, 41, 17, 24, 121, 35, 23,
    17, 40, 71, 48, 24, 17, 23, 41, 24, 35, 17, 40, 24, 23, 24, 17] 1600 (by decide +kernel)

private theorem checked_4_1664 : Covered 58662846743 4 1664 1728 :=
  block_sound [113, 40, 24, 48, 17, 384, 24, 40, 53, 17, 24, 23, 24, 4739, 17, 35,
    24, 41, 23, 17, 24, 40, 24, 48, 17, 23, 35, 59, 24, 17, 41, 40,
    23, 473, 17, 48, 24, 35, 24, 17, 24, 96, 53, 41, 17, 192, 23, 48,
    35, 17, 24, 40, 24, 23, 17, 71, 41, 96, 24, 17, 23, 192, 24, 48] 1664 (by decide +kernel)

private theorem checked_4_1728 : Covered 58662846743 4 1728 1792 :=
  block_sound [17, 59, 24, 23, 24, 17, 35, 48, 24, 96, 17, 48, 53, 192, 71, 17,
    24, 23, 41, 48, 17, 40, 24, 40, 23, 17, 24, 40, 35, 53, 17, 23,
    24, 96, 24, 17, 24, 71, 23, 35, 17, 40, 24, 48, 41, 17, 53, 113,
    24, 89, 17, 40, 23, 292, 24, 17, 24, 41, 59, 23, 17, 35, 24, 53] 1728 (by decide +kernel)

private theorem checked_4_1792 : Covered 58662846743 4 1792 1856 :=
  block_sound [24, 17, 23, 48, 24, 220, 17, 40, 35, 23, 24, 17, 24, 59, 89, 48,
    17, 1301, 24, 35, 113, 17, 24, 23, 24, 220, 17, 48, 24, 40, 23, 17,
    41, 53, 24, 48, 17, 23, 24, 48, 24, 17, 71, 89, 23, 41, 17, 48,
    24, 40, 53, 17, 35, 40, 24, 48, 17, 113, 23, 48, 24, 17, 24, 35] 1792 (by decide +kernel)

private theorem checked_4_1856 : Covered 58662846743 4 1856 1920 :=
  block_sound [24, 23, 17, 53, 24, 384, 59, 17, 23, 96, 35, 95, 17, 40, 24, 23,
    24, 17, 24, 48, 41, 35, 17, 48, 71, 59, 24, 17, 24, 23, 113, 48,
    17, 41, 24, 48, 23, 17, 24, 40, 24, 96, 17, 23, 59, 40, 41, 17,
    24, 40, 23, 48, 17, 6269, 35, 40, 24, 17, 24, 41, 24, 192, 17, 59] 1856 (by decide +kernel)

private theorem checked_4_1920 : Covered 58662846743 4 1920 1984 :=
  block_sound [23, 35, 89, 17, 24, 40, 71, 23, 17, 95, 24, 40, 35, 17, 23, 48,
    24, 96, 17, 48, 24, 23, 24, 17, 53, 96, 24, 48, 17, 71, 24, 89,
    24, 17, 35, 23, 24, 59, 17, 40, 95, 53, 23, 17, 24, 35, 24, 41,
    17, 23, 24, 40, 71, 17, 24, 48, 23, 96, 17, 40, 41, 121, 24, 17] 1920 (by decide +kernel)

private theorem checked_4_1984 : Covered 58662846743 4 1984 2048 :=
  block_sound [24, 96, 24, 35, 17, 40, 23, 95, 24, 17, 24, 53, 24, 23, 17, 48,
    24, 40, 24, 17, 23, 222305, 41, 48, 17, 35, 24, 23, 53, 17, 59, 40,
    24, 706, 17, 41, 35, 384, 95, 17, 24, 23, 24, 48, 17, 53, 24, 35,
    23, 17, 113, 48, 24, 339449, 17, 23, 24, 71, 35, 17, 24, 41, 23, 48] 1984 (by decide +kernel)

private theorem checked_4_2048 : Covered 58662846743 4 2048 2112 :=
  block_sound [17, 40, 24, 48, 59, 17, 24, 40, 24, 96, 17, 48, 23, 192, 24, 17,
    35, 96, 24, 23, 17, 40, 24, 41, 24, 17, 23, 35, 24, 706, 17, 40,
    53, 23, 24, 17, 41, 40, 35, 71, 17, 96, 59, 40, 24, 17, 24, 23,
    89, 35, 17, 48, 24, 364, 23, 17, 24, 40, 24, 48, 17, 23, 41, 40] 2048 (by decide +kernel)

private theorem checked_4_2112 : Covered 58662846743 4 2112 2176 :=
  block_sound [24, 17, 53, 95, 23, 384, 17, 35, 24, 40, 24, 17, 24, 89, 24, 48,
    17, 40, 23, 53, 24, 17, 24, 40, 41, 23, 17, 48, 24, 35, 24, 17,
    23, 113, 95, 59, 17, 41, 24, 23, 35, 17, 89, 48, 71, 192, 17, 48,
    24, 96, 41, 17, 24, 23, 59, 48, 17, 40, 24, 40, 23, 17, 35, 41] 2112 (by decide +kernel)

private theorem checked_4_2176 : Covered 58662846743 4 2176 2240 :=
  block_sound [24, 95, 17, 23, 24, 40, 53, 17, 24, 35, 23, 48, 17, 40, 24, 48,
    24, 17, 24, 40, 35, 706, 17, 53, 23, 41, 71, 17, 59, 192, 24, 23,
    17, 96, 24, 40, 89, 17, 23, 48, 53, 96, 17, 113, 24, 23, 24, 17,
    24, 71, 24, 41, 17, 35, 24, 40, 24, 17, 24, 23, 24, 192, 17, 95] 2176 (by decide +kernel)

private theorem checked_4_2240 : Covered 58662846743 4 2240 2304 :=
  block_sound [35, 89, 23, 17, 24, 364, 24, 48, 17, 23, 53, 35, 24, 17, 24, 48,
    23, 96, 17, 40, 24, 59, 35, 17, 24, 40, 41, 53, 17, 110303, 23, 71,
    24, 17, 24, 48, 24, 23, 17, 41, 59, 131, 24, 17, 23, 192, 24, 48,
    17, 40, 24, 23, 41, 17, 71, 35, 24, 96, 17, 59, 24, 53, 24, 17] 2240 (by decide +kernel)

private theorem checked_4_2304 : Covered 58662846743 4 2304 2368 :=
  block_sound [24, 23, 35, 48, 17, 40, 24, 48, 23, 17, 24, 48, 24, 35, 17, 23,
    24, 40, 24, 17, 24, 40, 23, 48, 17, 96, 113, 41, 95, 17, 24, 53,
    24, 59, 17, 35, 23, 384, 24, 17, 41, 40, 24, 23, 17, 40, 35, 40,
    53, 17, 23, 48, 59, 41, 17, 48, 24, 23, 24, 17, 24, 192, 24, 113] 2304 (by decide +kernel)

private theorem checked_4_2368 : Covered 58662846743 4 2368 2432 :=
  block_sound [17, 53, 41, 48, 35, 17, 24, 23, 24, 96, 17, 40, 24, 436, 23, 17,
    24, 96, 53, 48, 17, 23, 24, 40, 24, 17, 35, 48, 23, 20339, 17, 40,
    24, 96, 24, 17, 113, 35, 24, 48, 17, 41, 23, 48, 24, 17, 24, 89,
    35, 23, 17, 48, 53, 40, 41, 17, 23, 95, 24, 35, 17, 40, 24, 23] 2368 (by decide +kernel)

private theorem checked_4_2432 : Covered 58662846743 4 2432 2496 :=
  block_sound [59, 17, 24, 41, 24, 53, 17, 48, 24, 113, 24, 17, 89, 23, 24, 48,
    17, 35, 24, 59, 23, 17, 53, 71, 95, 220, 17, 23, 35, 41, 24, 17,
    24, 40, 23, 48, 17, 384, 59, 35, 24, 17, 41, 40, 24, 192, 17, 48,
    23, 96, 35, 17, 24, 121, 24, 23, 17, 59, 24, 48, 24, 17, 23, 48] 2432 (by decide +kernel)

private theorem checked_4_2496 : Covered 58662846743 4 2496 2560 :=
  block_sound [24, 96, 17, 40, 41, 23, 89, 17, 35, 53, 24, 48, 17, 192, 24, 40,
    24, 17, 24, 23, 24, 2309, 17, 40, 24, 121, 23, 17, 71, 40, 35, 59,
    17, 23, 24, 89, 24, 17, 24, 48, 23, 35, 17, 41, 24, 192, 24, 17,
    24, 121, 59, 71, 17, 95, 23, 48, 41, 17, 24, 40, 53, 23, 17, 35] 2496 (by decide +kernel)

private theorem checked_4_2560 : Covered 58662846743 4 2560 2624 :=
  block_sound [89, 40, 24, 17, 23, 41, 24, 48, 17, 96, 35, 23, 24, 17, 24, 48,
    24, 96, 17, 48, 95, 35, 24, 17, 59, 23, 24, 48, 17, 89, 53, 41,
    23, 17, 24, 40, 24, 220, 17, 23, 24, 96, 24, 17, 41, 192, 23, 53,
    17, 40, 24, 95, 24, 17, 35, 40, 71, 41, 17, 48, 23, 192, 59, 17] 2560 (by decide +kernel)

private theorem checked_4_2624 : Covered 58662846743 4 2624 2688 :=
  block_sound [53, 35, 113, 23, 17, 121, 41, 40, 24, 17, 23, 48, 35, 2519, 17, 71,
    24, 23, 95, 17, 24, 3059, 24, 35, 17, 96, 24, 40, 24, 17, 24, 23,
    41, 96, 17, 48, 59, 40, 23, 17, 24, 96, 24, 48, 17, 23, 24, 48,
    24, 17, 24, 53, 23, 341, 17, 59, 35, 40, 41, 17, 24, 71, 24, 48] 2624 (by decide +kernel)

private theorem checked_4_2688 : Covered 58662846743 4 2688 2752 :=
  block_sound [17, 96, 23, 35, 53, 17, 24, 41, 24, 23, 17, 40, 113, 121, 35, 17,
    23, 89, 24, 48, 17, 53, 24, 23, 24, 17, 24, 40, 24, 59, 17, 48,
    24, 41, 24, 17, 35, 23, 53, 48, 17, 40, 24, 71, 23, 17, 41, 35,
    59, 113, 17, 23, 24, 40, 24, 17, 24, 40, 23, 41, 17, 192, 24, 40] 2688 (by decide +kernel)

private theorem checked_4_2752 : Covered 58662846743 4 2752 2816 :=
  block_sound [24, 17, 71, 59, 24, 35, 17, 40, 23, 4865, 24, 17, 24, 40, 95, 23,
    17, 40, 24, 40, 24, 17, 23, 48, 24, 53, 17, 35, 24, 23, 24, 17,
    24, 96, 41, 48, 17, 292, 35, 48, 89, 17, 53, 23, 24, 95, 17, 41,
    71, 35, 23, 17, 24, 40, 24, 48, 17, 23, 24, 53, 35, 17, 24, 48] 2752 (by decide +kernel)

private theorem checked_4_2816 : Covered 58662846743 4 2816 2880 :=
  block_sound [23, 96, 17, 40, 24, 89, 24, 17, 24, 41, 24, 48, 17, 40, 23, 59,
    24, 17, 35, 40, 24, 23, 17, 48, 24, 40, 24, 17, 23, 35, 71, 48,
    17, 40, 59, 23, 24, 17, 24, 40, 35, 96, 17, 95, 24, 40, 53, 17,
    41, 23, 24, 35, 17, 59, 24, 40, 23, 17, 24, 48, 24, 41, 17, 23] 2816 (by decide +kernel)

private theorem checked_4_2880 : Covered 58662846743 4 2880 2944 :=
  block_sound [24, 96, 24, 17, 24, 113, 23, 48, 17, 35, 41, 40, 71, 17, 24, 40,
    53, 96, 17, 48, 23, 292, 24, 17, 24, 96, 24, 23, 17, 192, 24, 35,
    24, 17, 23, 71, 41, 384, 17, 40, 24, 23, 35, 17, 24, 40, 59, 48,
    17, 41, 53, 48, 24, 17, 24, 23, 24, 89, 17, 40, 24, 192, 23, 17] 2880 (by decide +kernel)

private theorem checked_4_2944 : Covered 58662846743 4 2944 3008 :=
  block_sound [35, 59, 24, 53, 17, 23, 24, 40, 95, 17, 24, 35, 23, 192, 17, 113,
    24, 71, 24, 17, 53, 364, 35, 48, 17, 40, 23, 48, 24, 17, 24, 48,
    24, 23, 17, 40, 24, 41, 24, 17, 23, 96, 24, 48, 17, 121, 24, 23,
    24, 17, 41, 89, 113, 768, 17, 35, 24, 96, 59, 17, 24, 23, 24, 41] 2944 (by decide +kernel)

private theorem checked_4_3008 : Covered 58662846743 4 3008 3072 :=
  block_sound [17, 96, 35, 40, 23, 17, 95, 53, 24, 125, 17, 23, 41, 35, 24, 17,
    89, 96, 23, 48, 17, 40, 71, 48, 35, 17, 24, 48, 24, 1763, 17, 40,
    23, 96, 24, 17, 24, 95, 41, 23, 17, 53, 24, 40, 24, 17, 23, 48,
    24, 96, 17, 41, 24, 23, 24, 17, 24, 35, 53, 48, 17, 192, 113, 40] 3008 (by decide +kernel)

private theorem checked_4_3072 : Covered 58662846743 4 3072 3136 :=
  block_sound [41, 17, 24, 23, 35, 220, 17, 48, 24, 40, 23, 17, 24, 41, 24, 35,
    17, 23, 24, 48, 24, 17, 24, 40, 23, 59, 17, 71, 53, 40, 24, 17,
    24, 40, 24, 95, 17, 35, 23, 41, 24, 17, 24, 48, 59, 23, 17, 40,
    35, 96, 71, 17, 23, 768, 24, 48, 17, 96, 24, 23, 24, 17, 53, 59] 3072 (by decide +kernel)

private theorem checked_4_3136 : Covered 58662846743 4 3136 3200 :=
  block_sound [24, 41, 17, 48, 89, 40, 35, 17, 113, 23, 24, 48, 17, 40, 41, 53,
    23, 17, 59, 40, 24, 706, 17, 23, 24, 40, 24, 17, 35, 192, 23, 48,
    17, 89, 24, 40, 24, 17, 24, 35, 41, 96, 17, 40, 23, 113, 24, 17,
    24, 53, 35, 23, 17, 41, 24, 71, 59, 17, 23, 48, 24, 35, 17, 48] 3136 (by decide +kernel)

private theorem checked_4_3200 : Covered 58662846743 4 3200 3264 :=
  block_sound [95, 23, 41, 17, 24, 121, 24, 48, 17, 185, 24, 59, 24, 17, 71, 23,
    24, 6191, 17, 35, 24, 40, 23, 17, 24, 40, 24, 89, 17, 23, 35, 95,
    24, 17, 24, 48, 23, 71, 17, 48, 24, 35, 24, 17, 24, 40, 24, 48,
    17, 59, 23, 48, 35, 17, 41, 113, 89, 23, 17, 48, 71, 192, 95, 17] 3200 (by decide +kernel)

private theorem checked_4_3264 : Covered 58662846743 4 3264 3328 :=
  block_sound [23, 1709, 24, 41, 17, 384, 53, 23, 24, 17, 35, 40, 24, 192, 17, 48,
    41, 40, 24, 17, 24, 23, 24, 53, 17, 96, 24, 40, 23, 17, 24, 48,
    35, 96, 17, 23, 24, 384, 24, 17, 53, 96, 23, 35, 17, 40, 24, 40,
    24, 17, 89, 40, 24, 220, 17, 41, 23, 53, 24, 17, 95, 59, 24, 23] 3264 (by decide +kernel)

private theorem checked_4_3328 : Covered 58662846743 4 3328 3392 :=
  block_sound [17, 35, 24, 48, 41, 17, 23, 48, 24, 96, 17, 40, 35, 23, 24, 17,
    59, 41, 24, 48, 17, 1049, 24, 35, 71, 17, 24, 23, 24, 192, 17, 40,
    24, 96, 23, 17, 24, 40, 113, 48, 17, 23, 24, 41, 53, 17, 24, 71,
    23, 851, 17, 48, 24, 40, 59, 17, 35, 96, 95, 48, 17, 53, 23, 48] 3328 (by decide +kernel)

private theorem checked_4_3392 : Covered 58662846743 4 3392 3456 :=
  block_sound [24, 17, 24, 35, 24, 23, 17, 48, 24, 59, 24, 17, 23, 192, 35, 48,
    17, 96, 41, 23, 24, 17, 24, 48, 24, 35, 17, 48, 59, 71, 24, 17,
    24, 23, 24, 48, 17, 40, 89, 40, 23, 17, 24, 40, 41, 192, 17, 23,
    53, 40, 24, 17, 71, 121, 23, 48, 17, 41, 35, 48, 24, 17, 24, 40] 3392 (by decide +kernel)

private theorem checked_4_3456 : Covered 58662846743 4 3456 3520 :=
  block_sound [24, 53, 17, 89, 23, 35, 41, 17, 24, 40, 24, 23, 17, 192, 24, 40,
    35, 17, 23, 41, 24, 59, 17, 95, 24, 23, 24, 17, 24, 40, 24, 48,
    17, 96, 71, 53, 24, 17, 35, 23, 59, 96, 17, 48, 24, 41, 23, 17,
    24, 35, 24, 48, 17, 23, 95, 48, 24, 17, 41, 59, 23, 89, 17, 40] 3456 (by decide +kernel)

private theorem checked_4_3520 : Covered 58662846743 4 3520 3584 :=
  block_sound [24, 40, 24, 17, 24, 53, 24, 35, 17, 96, 23, 48, 24, 17, 59, 48,
    71, 23, 17, 40, 41, 95, 53, 17, 23, 96, 89, 48, 17, 35, 24, 23,
    24, 17, 24, 48, 24, 220, 17, 53, 35, 40, 24, 17, 24, 23, 41, 48,
    17, 96, 24, 35, 23, 17, 24, 89, 53, 96, 17, 23, 24, 341, 35, 17] 3520 (by decide +kernel)

private theorem checked_4_3584 : Covered 58662846743 4 3584 3648 :=
  block_sound [24, 40, 23, 48, 17, 121, 24, 59, 41, 17, 24, 48, 24, 220, 17, 40,
    23, 96, 24, 17, 35, 41, 24, 23, 17, 40, 53, 40, 24, 17, 23, 35,
    24, 96, 17, 48, 24, 23, 24, 17, 24, 113, 35, 53, 17, 59, 24, 41,
    24, 17, 95, 23, 24, 35, 17, 40, 24, 40, 23, 17, 41, 40, 24, 48] 3584 (by decide +kernel)

private theorem checked_4_3648 : Covered 58662846743 4 3648 3712 :=
  block_sound [17, 23, 24, 71, 24, 17, 24, 48, 23, 41, 17, 35, 24, 53, 89, 17,
    24, 95, 24, 59, 17, 40, 23, 48, 24, 17, 71, 40, 24, 23, 17, 48,
    24, 35, 24, 17, 23, 384, 59, 48, 17, 40, 24, 23, 35, 17, 24, 53,
    41, 71, 17, 113, 24, 436, 24, 17, 24, 23, 24, 48, 17, 41, 24, 48] 3648 (by decide +kernel)

private theorem checked_4_3712 : Covered 58662846743 4 3712 3776 :=
  block_sound [23, 17, 35, 48, 24, 220, 17, 23, 71, 96, 41, 17, 59, 35, 23, 95,
    17, 53, 24, 40, 24, 17, 24, 41, 35, 96, 17, 48, 23, 292, 24, 17,
    24, 96, 53, 23, 17, 89, 24, 48, 24, 17, 23, 48, 24, 192, 17, 40,
    24, 23, 59, 17, 24, 40, 71, 48, 17, 35, 24, 40, 24, 17, 41, 23] 3712 (by decide +kernel)

private theorem checked_4_3776 : Covered 58662846743 4 3776 3840 :=
  block_sound [24, 96, 17, 40, 35, 59, 23, 17, 24, 40, 24, 41, 17, 23, 24, 35,
    24, 17, 24, 40, 23, 53, 17, 48, 41, 40, 35, 17, 24, 121, 24, 89,
    17, 40, 23, 48, 71, 17, 53, 48, 24, 23, 17, 59, 95, 40, 24, 17,
    23, 292, 41, 48, 17, 768, 24, 23, 24, 17, 24, 35, 89, 192, 17, 41] 3776 (by decide +kernel)

private theorem checked_4_3840 : Covered 58662846743 4 3840 3904 :=
  block_sound [24, 96, 24, 17, 24, 23, 35, 113, 17, 40, 24, 95, 23, 17, 24, 48,
    24, 35, 17, 23, 24, 40, 24, 17, 24, 41, 23, 48, 17, 40, 24, 48,
    24, 17, 24, 40, 59, 384, 17, 35, 23, 71, 53, 17, 113, 40, 24, 23,
    17, 96, 35, 41, 24, 17, 23, 59, 24, 96, 17, 53, 24, 23, 24, 17] 3840 (by decide +kernel)

private theorem checked_4_3904 : Covered 58662846743 4 3904 3968 :=
  block_sound [41, 40, 24, 48, 17, 292, 24, 40, 35, 17, 59, 23, 53, 41, 17, 48,
    24, 113, 23, 17, 24, 121, 24, 71, 17, 23, 41, 48, 24, 17, 35, 40,
    23, 96, 17, 40, 24, 40, 24, 17, 95, 35, 24, 48, 17, 121, 23, 48,
    59, 17, 24, 48, 35, 23, 17, 40, 24, 96, 24, 17, 23, 192, 24, 35] 3904 (by decide +kernel)

private theorem checked_4_3968 : Covered 58662846743 4 3968 4032 :=
  block_sound [17, 41, 24, 23, 24, 17, 24, 95, 24, 305, 17, 48, 24, 89, 41, 17,
    53, 23, 24, 48, 17, 35, 59, 48, 23, 17, 24, 41, 71, 192, 17, 23,
    35, 53, 24, 17, 24, 40, 23, 48, 17, 59, 89, 35, 24, 17, 24, 48,
    24, 220, 17, 71, 23, 41, 35, 17, 24, 40, 24, 23, 17, 40, 24, 48] 3968 (by decide +kernel)

private theorem checked_4_4032 : Covered 58662846743 4 4032 4045 :=
  block_sound [113, 17, 23, 53, 24, 95, 17, 89, 24, 23, 71, 17, 35] 4032 (by decide +kernel)

private theorem coverage_4 : Covered 58662846743 4 0 4045 := (covered_join (covered_join (covered_join (covered_join (covered_join (covered_join checked_4_0 checked_4_64) (covered_join checked_4_128 checked_4_192)) (covered_join (covered_join checked_4_256 checked_4_320) (covered_join checked_4_384 checked_4_448))) (covered_join (covered_join (covered_join checked_4_512 checked_4_576) (covered_join checked_4_640 checked_4_704)) (covered_join (covered_join checked_4_768 checked_4_832) (covered_join checked_4_896 checked_4_960)))) (covered_join (covered_join (covered_join (covered_join checked_4_1024 checked_4_1088) (covered_join checked_4_1152 checked_4_1216)) (covered_join (covered_join checked_4_1280 checked_4_1344) (covered_join checked_4_1408 checked_4_1472))) (covered_join (covered_join (covered_join checked_4_1536 checked_4_1600) (covered_join checked_4_1664 checked_4_1728)) (covered_join (covered_join checked_4_1792 checked_4_1856) (covered_join checked_4_1920 checked_4_1984))))) (covered_join (covered_join (covered_join (covered_join (covered_join checked_4_2048 checked_4_2112) (covered_join checked_4_2176 checked_4_2240)) (covered_join (covered_join checked_4_2304 checked_4_2368) (covered_join checked_4_2432 checked_4_2496))) (covered_join (covered_join (covered_join checked_4_2560 checked_4_2624) (covered_join checked_4_2688 checked_4_2752)) (covered_join (covered_join checked_4_2816 checked_4_2880) (covered_join checked_4_2944 checked_4_3008)))) (covered_join (covered_join (covered_join (covered_join checked_4_3072 checked_4_3136) (covered_join checked_4_3200 checked_4_3264)) (covered_join (covered_join checked_4_3328 checked_4_3392) (covered_join checked_4_3456 checked_4_3520))) (covered_join (covered_join (covered_join checked_4_3584 checked_4_3648) (covered_join checked_4_3712 checked_4_3776)) (covered_join (covered_join checked_4_3840 checked_4_3904) (covered_join checked_4_3968 checked_4_4032))))))

private theorem checked_6_0 : Covered 58662846743 6 0 64 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 0 (by decide +kernel)

private theorem checked_6_64 : Covered 58662846743 6 64 128 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 64 (by decide +kernel)

private theorem checked_6_128 : Covered 58662846743 6 128 192 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 128 (by decide +kernel)

private theorem checked_6_192 : Covered 58662846743 6 192 256 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 192 (by decide +kernel)

private theorem checked_6_256 : Covered 58662846743 6 256 320 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 256 (by decide +kernel)

private theorem checked_6_320 : Covered 58662846743 6 320 384 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 320 (by decide +kernel)

private theorem checked_6_384 : Covered 58662846743 6 384 448 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 384 (by decide +kernel)

private theorem checked_6_448 : Covered 58662846743 6 448 512 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 448 (by decide +kernel)

private theorem checked_6_512 : Covered 58662846743 6 512 576 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 512 (by decide +kernel)

private theorem checked_6_576 : Covered 58662846743 6 576 640 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 576 (by decide +kernel)

private theorem checked_6_640 : Covered 58662846743 6 640 704 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 640 (by decide +kernel)

private theorem checked_6_704 : Covered 58662846743 6 704 768 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 704 (by decide +kernel)

private theorem checked_6_768 : Covered 58662846743 6 768 832 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 768 (by decide +kernel)

private theorem checked_6_832 : Covered 58662846743 6 832 896 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 832 (by decide +kernel)

private theorem checked_6_896 : Covered 58662846743 6 896 960 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 896 (by decide +kernel)

private theorem checked_6_960 : Covered 58662846743 6 960 1024 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 960 (by decide +kernel)

private theorem checked_6_1024 : Covered 58662846743 6 1024 1088 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 1024 (by decide +kernel)

private theorem checked_6_1088 : Covered 58662846743 6 1088 1152 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 1088 (by decide +kernel)

private theorem checked_6_1152 : Covered 58662846743 6 1152 1216 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 1152 (by decide +kernel)

private theorem checked_6_1216 : Covered 58662846743 6 1216 1280 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 1216 (by decide +kernel)

private theorem checked_6_1280 : Covered 58662846743 6 1280 1344 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 1280 (by decide +kernel)

private theorem checked_6_1344 : Covered 58662846743 6 1344 1408 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 1344 (by decide +kernel)

private theorem checked_6_1408 : Covered 58662846743 6 1408 1472 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 1408 (by decide +kernel)

private theorem checked_6_1472 : Covered 58662846743 6 1472 1536 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 1472 (by decide +kernel)

private theorem checked_6_1536 : Covered 58662846743 6 1536 1600 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 1536 (by decide +kernel)

private theorem checked_6_1600 : Covered 58662846743 6 1600 1664 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 1600 (by decide +kernel)

private theorem checked_6_1664 : Covered 58662846743 6 1664 1728 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 1664 (by decide +kernel)

private theorem checked_6_1728 : Covered 58662846743 6 1728 1792 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 1728 (by decide +kernel)

private theorem checked_6_1792 : Covered 58662846743 6 1792 1856 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 1792 (by decide +kernel)

private theorem checked_6_1856 : Covered 58662846743 6 1856 1920 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 1856 (by decide +kernel)

private theorem checked_6_1920 : Covered 58662846743 6 1920 1984 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 1920 (by decide +kernel)

private theorem checked_6_1984 : Covered 58662846743 6 1984 2048 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 1984 (by decide +kernel)

private theorem checked_6_2048 : Covered 58662846743 6 2048 2112 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 2048 (by decide +kernel)

private theorem checked_6_2112 : Covered 58662846743 6 2112 2176 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 2112 (by decide +kernel)

private theorem checked_6_2176 : Covered 58662846743 6 2176 2240 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 2176 (by decide +kernel)

private theorem checked_6_2240 : Covered 58662846743 6 2240 2304 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 2240 (by decide +kernel)

private theorem checked_6_2304 : Covered 58662846743 6 2304 2368 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 2304 (by decide +kernel)

private theorem checked_6_2368 : Covered 58662846743 6 2368 2432 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 2368 (by decide +kernel)

private theorem checked_6_2432 : Covered 58662846743 6 2432 2496 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 2432 (by decide +kernel)

private theorem checked_6_2496 : Covered 58662846743 6 2496 2560 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 2496 (by decide +kernel)

private theorem checked_6_2560 : Covered 58662846743 6 2560 2624 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 2560 (by decide +kernel)

private theorem checked_6_2624 : Covered 58662846743 6 2624 2688 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 2624 (by decide +kernel)

private theorem checked_6_2688 : Covered 58662846743 6 2688 2752 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 2688 (by decide +kernel)

private theorem checked_6_2752 : Covered 58662846743 6 2752 2816 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 2752 (by decide +kernel)

private theorem checked_6_2816 : Covered 58662846743 6 2816 2880 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 2816 (by decide +kernel)

private theorem checked_6_2880 : Covered 58662846743 6 2880 2944 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 2880 (by decide +kernel)

private theorem checked_6_2944 : Covered 58662846743 6 2944 3008 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 2944 (by decide +kernel)

private theorem checked_6_3008 : Covered 58662846743 6 3008 3072 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 3008 (by decide +kernel)

private theorem checked_6_3072 : Covered 58662846743 6 3072 3136 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 3072 (by decide +kernel)

private theorem checked_6_3136 : Covered 58662846743 6 3136 3200 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 3136 (by decide +kernel)

private theorem checked_6_3200 : Covered 58662846743 6 3200 3264 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 3200 (by decide +kernel)

private theorem checked_6_3264 : Covered 58662846743 6 3264 3328 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 3264 (by decide +kernel)

private theorem checked_6_3328 : Covered 58662846743 6 3328 3392 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 3328 (by decide +kernel)

private theorem checked_6_3392 : Covered 58662846743 6 3392 3456 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 3392 (by decide +kernel)

private theorem checked_6_3456 : Covered 58662846743 6 3456 3520 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 3456 (by decide +kernel)

private theorem checked_6_3520 : Covered 58662846743 6 3520 3584 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 3520 (by decide +kernel)

private theorem checked_6_3584 : Covered 58662846743 6 3584 3648 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 3584 (by decide +kernel)

private theorem checked_6_3648 : Covered 58662846743 6 3648 3712 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 3648 (by decide +kernel)

private theorem checked_6_3712 : Covered 58662846743 6 3712 3776 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 3712 (by decide +kernel)

private theorem checked_6_3776 : Covered 58662846743 6 3776 3840 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 3776 (by decide +kernel)

private theorem checked_6_3840 : Covered 58662846743 6 3840 3904 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 3840 (by decide +kernel)

private theorem checked_6_3904 : Covered 58662846743 6 3904 3968 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 3904 (by decide +kernel)

private theorem checked_6_3968 : Covered 58662846743 6 3968 4032 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 3968 (by decide +kernel)

private theorem checked_6_4032 : Covered 58662846743 6 4032 4045 :=
  block_sound [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] 4032 (by decide +kernel)

private theorem coverage_6 : Covered 58662846743 6 0 4045 := (covered_join (covered_join (covered_join (covered_join (covered_join (covered_join checked_6_0 checked_6_64) (covered_join checked_6_128 checked_6_192)) (covered_join (covered_join checked_6_256 checked_6_320) (covered_join checked_6_384 checked_6_448))) (covered_join (covered_join (covered_join checked_6_512 checked_6_576) (covered_join checked_6_640 checked_6_704)) (covered_join (covered_join checked_6_768 checked_6_832) (covered_join checked_6_896 checked_6_960)))) (covered_join (covered_join (covered_join (covered_join checked_6_1024 checked_6_1088) (covered_join checked_6_1152 checked_6_1216)) (covered_join (covered_join checked_6_1280 checked_6_1344) (covered_join checked_6_1408 checked_6_1472))) (covered_join (covered_join (covered_join checked_6_1536 checked_6_1600) (covered_join checked_6_1664 checked_6_1728)) (covered_join (covered_join checked_6_1792 checked_6_1856) (covered_join checked_6_1920 checked_6_1984))))) (covered_join (covered_join (covered_join (covered_join (covered_join checked_6_2048 checked_6_2112) (covered_join checked_6_2176 checked_6_2240)) (covered_join (covered_join checked_6_2304 checked_6_2368) (covered_join checked_6_2432 checked_6_2496))) (covered_join (covered_join (covered_join checked_6_2560 checked_6_2624) (covered_join checked_6_2688 checked_6_2752)) (covered_join (covered_join checked_6_2816 checked_6_2880) (covered_join checked_6_2944 checked_6_3008)))) (covered_join (covered_join (covered_join (covered_join checked_6_3072 checked_6_3136) (covered_join checked_6_3200 checked_6_3264)) (covered_join (covered_join checked_6_3328 checked_6_3392) (covered_join checked_6_3456 checked_6_3520))) (covered_join (covered_join (covered_join checked_6_3584 checked_6_3648) (covered_join checked_6_3712 checked_6_3776)) (covered_join (covered_join checked_6_3840 checked_6_3904) (covered_join checked_6_3968 checked_6_4032))))))

theorem witness_58662846743 : Represents 58662846743 48544 := by
  refine ⟨coveringDivisors 48544 (by decide) [48544, 24272, 12136, 6068, 3034, 1517, 1312, 1184, 656, 592, 328, 296, 164, 148, 82, 74, 41, 37, 32, 16, 8, 4, 2, 1] ?_ (by decide +kernel),
    coveringDivisors 48546 (by decide) [48546, 24273, 16182, 8091, 5394, 2697, 1798, 1674, 1566, 899, 837, 783, 558, 522, 279, 261, 186, 174, 93, 87, 62, 58, 54, 31, 29, 27, 18, 9, 6, 3, 2, 1] ?_ (by decide +kernel), ?_⟩
  · rw [← ArithmeticFunction.sigma_one_apply, sigma_0]; decide +kernel
  · rw [← ArithmeticFunction.sigma_one_apply, sigma_1]; decide +kernel
  · exact prime_117325644941

theorem minimal_58662846743 : ∀ q < 48544, ¬ Represents 58662846743 q :=
  no_less coverage_4 coverage_6 (by decide) (by decide)
    (checkRow_sound (n := 58662846743) (q := 2) (code := 4121) (by decide +kernel))

theorem least_58662846743 : IsLeast {q : ℕ | Represents 58662846743 q} 48544 := by
  refine ⟨witness_58662846743, ?_⟩
  intro a ha
  exact le_of_not_gt (fun hlt => minimal_58662846743 a hlt ha)

end A208243Least

#print axioms A208243Least.least_58662846743
