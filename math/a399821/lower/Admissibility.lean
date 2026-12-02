import Mathlib

/-!
# Admissible patterns with bounded gaps

A certificate checks every small modulus using a prime residue or a proper
factorization. A common shift converts all the residue checks into coprimality
checks of modular products, with inverses as the finite evidence. Moduli larger
than the list omit a residue by the cardinality of the reduction image.
-/

namespace Admissibility

/-- Every prime has a residue class absent from the finite set. -/
def OmitsEveryPrime (S : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r < p, ∀ x ∈ S, x % p ≠ r

/-- A finite set of k distinct natural numbers, enumerated in increasing order,
with consecutive differences at most g and a missing class at every prime. -/
def HasWitness (k g : ℕ) : Prop :=
  ∃ xs : List ℕ,
    xs.toFinset.card = k ∧
    xs.IsChain (fun a b => a < b ∧ b - a ≤ g) ∧
    OmitsEveryPrime xs.toFinset

/-- A direct one-pass check of order and consecutive differences. -/
def checkGaps (g : ℕ) : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: xs => decide (a < b ∧ b - a ≤ g) && checkGaps g (b :: xs)

private theorem gaps_sound (g : ℕ) : ∀ xs : List ℕ, checkGaps g xs = true →
    xs.IsChain (fun a b => a < b ∧ b - a ≤ g) ∧ xs.Pairwise (· < ·)
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: xs, h => by
    simp only [checkGaps, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hchain, hpair⟩ := gaps_sound g (b :: xs) h.2
    refine ⟨List.isChain_cons_cons.mpr ⟨h.1, hchain⟩, List.pairwise_cons.mpr ⟨?_, hpair⟩⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1.1
    · exact lt_trans h.1.1 ((List.pairwise_cons.mp hpair).1 y hy)

/-- The product of the shifted entries, reduced after each multiplication. -/
def shiftedProduct (modulus shift : ℕ) : List ℕ → ℕ
  | [] => 1
  | x :: xs => ((shift+x)*shiftedProduct modulus shift xs) % modulus

private theorem dvd_shiftedProduct {p modulus shift x : ℕ} (hp : p ∣ modulus)
    (hd : p ∣ shift+x) : ∀ {xs : List ℕ}, x ∈ xs → p ∣ shiftedProduct modulus shift xs
  | [], h => (List.not_mem_nil h).elim
  | y :: ys, h => by
    apply (Nat.dvd_mod_iff hp).2
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.dvd_mul_right_of_dvd hd _
    · exact Nat.dvd_mul_left_of_dvd (dvd_shiftedProduct hp hd h) _

/-- Every entry in a block avoids every prime dividing the modulus whenever
the shifted product has a multiplicative inverse modulo the modulus. -/
theorem inverse_sound {modulus shift inv : ℕ} {xs : List ℕ}
    (h : (shiftedProduct modulus shift xs * inv) % modulus = 1) :
    ∀ p : ℕ, p.Prime → p ∣ modulus → ∀ x ∈ xs, ¬ p ∣ shift+x := by
  intro p hp hm x hx hd
  have hproduct := dvd_shiftedProduct hm hd hx
  have hmod := (Nat.dvd_mod_iff hm).2 (Nat.dvd_mul_right_of_dvd hproduct inv)
  rw [h, Nat.dvd_one] at hmod
  exact hp.ne_one hmod

/-- Starting at index p, a row (0,r) provides an omitted class, and (a,b)
with a ≠ 0 gives the proper factorization p = a*b. Rows 0 and 1 are trivial. -/
def checkCoverage (modulus shift : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | p, (a,b) :: rows =>
    (decide (p < 2) ||
      if a = 0 then decide (b < p ∧ modulus % p = 0 ∧ (shift+b) % p = 0)
      else decide (1 < a ∧ 1 < b ∧ a*b = p)) &&
    checkCoverage modulus shift (p+1) rows

/-- Check successive groups of rows without one large reduction of the table. -/
def checkCoverageBlocks (modulus shift : ℕ) : ℕ → List (List (ℕ × ℕ)) → Bool
  | _, [] => true
  | p, rows :: blocks =>
    checkCoverage modulus shift p rows &&
    checkCoverageBlocks modulus shift (p+rows.length) blocks

theorem coverageCons {modulus shift p : ℕ} {rows : List (ℕ × ℕ)}
    {blocks : List (List (ℕ × ℕ))}
    (hrows : checkCoverage modulus shift p rows = true)
    (hrest : checkCoverageBlocks modulus shift (p+rows.length) blocks = true) :
    checkCoverageBlocks modulus shift p (rows :: blocks) = true := by
  simp only [checkCoverageBlocks, Bool.and_eq_true]
  exact ⟨hrows,hrest⟩

private theorem coverage_sound {modulus shift p : ℕ} (hp : p.Prime) :
    ∀ (rows : List (ℕ × ℕ)) (start : ℕ),
      checkCoverage modulus shift start rows = true →
      start ≤ p → p < start+rows.length →
      ∃ r < p, p ∣ modulus ∧ (shift+r) % p = 0
  | [], _, _, _, hlt => by simp at hlt; omega
  | (a,b) :: rows, start, h, hlo, hhi => by
    simp only [checkCoverage, Bool.and_eq_true] at h
    by_cases heq : start = p
    · subst start
      have hrow := h.1
      have hsmall : ¬p < 2 := not_lt_of_ge hp.two_le
      simp only [decide_eq_false hsmall, Bool.false_or] at hrow
      by_cases ha : a = 0
      · rw [if_pos ha] at hrow
        obtain ⟨hr,hm,hs⟩ := of_decide_eq_true hrow
        exact ⟨b,hr,Nat.dvd_iff_mod_eq_zero.mpr hm,hs⟩
      · rw [if_neg ha] at hrow
        obtain ⟨hA,hB,hab⟩ := of_decide_eq_true hrow
        have hd : a ∣ p := ⟨b,hab.symm⟩
        rcases hp.eq_one_or_self_of_dvd a hd with h₁ | h₂
        · omega
        · have hlarge : 2*a ≤ b*a := Nat.mul_le_mul_right a (by omega)
          rw [mul_comm b a,hab] at hlarge
          omega
    · exact coverage_sound hp rows (start+1) h.2 (by omega) (by simp at hhi; omega)

private theorem coverage_blocks_sound {modulus shift p : ℕ} (hp : p.Prime) :
    ∀ (blocks : List (List (ℕ × ℕ))) (start : ℕ),
      checkCoverageBlocks modulus shift start blocks = true →
      start ≤ p → p < start+blocks.flatten.length →
      ∃ r < p, p ∣ modulus ∧ (shift+r) % p = 0
  | [], _, _, _, hlt => by simp at hlt; omega
  | rows :: blocks, start, h, hlo, hhi => by
    simp only [checkCoverageBlocks, Bool.and_eq_true] at h
    by_cases hlt : p < start+rows.length
    · exact coverage_sound hp rows start h.1 hlo hlt
    · exact coverage_blocks_sound hp blocks (start+rows.length) h.2 (by omega) (by
        simp only [List.flatten_cons, List.length_append] at hhi
        omega)

/-- This applies to any positive modulus exceeding the set's cardinality. -/
theorem misses_large_modulus (S : Finset ℕ) {p : ℕ} (hp : S.card < p) :
    ∃ r < p, ∀ x ∈ S, x % p ≠ r := by
  classical
  by_contra! h
  have hsub : Finset.range p ⊆ S.image (fun x => x % p) := by
    intro r hr
    obtain ⟨x,hx,hres⟩ := h r (Finset.mem_range.mp hr)
    exact Finset.mem_image.mpr ⟨x,hx,hres⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_range] at hle
  exact (not_le_of_gt hp) (hle.trans Finset.card_image_le)

theorem prependCheck {modulus shift : ℕ} {block : List ℕ} {blocks : List (List ℕ)}
    (h : ∀ p : ℕ, p.Prime → p ∣ modulus → ∀ x ∈ block, ¬ p ∣ shift+x)
    (ht : ∀ xs ∈ blocks, ∀ p : ℕ, p.Prime → p ∣ modulus → ∀ x ∈ xs, ¬ p ∣ shift+x) :
    ∀ xs ∈ block :: blocks, ∀ p : ℕ, p.Prime → p ∣ modulus → ∀ x ∈ xs, ¬ p ∣ shift+x := by
  intro xs hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact ht xs hx

/-- Soundness of the block-based certificate, including the unbounded prime case. -/
theorem certify (k g modulus shift : ℕ) (blocks : List (List ℕ)) (rowBlocks : List (List (ℕ × ℕ)))
    (hsize : blocks.flatten.length = k) (hgaps : checkGaps g blocks.flatten = true)
    (hcoverageSize : k+1 ≤ rowBlocks.flatten.length)
    (hcoverage : checkCoverageBlocks modulus shift 0 rowBlocks = true)
    (hmisses : ∀ xs ∈ blocks, ∀ p : ℕ, p.Prime → p ∣ modulus → ∀ x ∈ xs, ¬ p ∣ shift+x) :
    HasWitness k g := by
  obtain ⟨hchain,hpair⟩ := gaps_sound g blocks.flatten hgaps
  have hnodup : blocks.flatten.Nodup := hpair.imp (fun h => ne_of_lt h)
  have hcard : blocks.flatten.toFinset.card = k := (List.toFinset_card_of_nodup hnodup).trans hsize
  refine ⟨blocks.flatten,hcard,hchain,?_⟩
  intro p hp
  by_cases hpk : p ≤ k
  · obtain ⟨r,hrp,hm,hr⟩ := coverage_blocks_sound hp rowBlocks 0 hcoverage (by omega) (by omega)
    refine ⟨r,hrp,?_⟩
    intro x hx
    have hx' : x ∈ blocks.flatten := List.mem_toFinset.mp hx
    obtain ⟨xs,hxs,hx''⟩ := List.mem_flatten.mp hx'
    intro heq
    have hmod := Nat.add_mod_eq_add_mod_left shift (heq.trans (Nat.mod_eq_of_lt hrp).symm)
    exact hmisses xs hxs p hp hm x hx'' (Nat.dvd_iff_mod_eq_zero.mpr (hmod.trans hr))
  · apply misses_large_modulus
    rw [hcard]
    omega

#print axioms Admissibility.certify

end Admissibility
