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
