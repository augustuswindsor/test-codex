import Mathlib

/-! Any menu of fewer than logarithmically many offsets covers a vanishing
proportion of the A208243 indices. The menu may change completely at each N. -/

namespace A208243Menus

open Filter Topology

noncomputable def coveredBy (N : ℕ) (S : Finset ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N + 1)).filter
    (fun n => ∃ p q : ℕ, p.Prime ∧ q ∈ S ∧ 2*n - 1 = p + q)

theorem count_pairs (N : ℕ) (S : Finset ℕ) :
    (coveredBy N S).card ≤ S.card * Nat.primeCounting (2*N) := by
  classical
  let pairs := (Nat.primesLE (2*N)).product S
  let recover : ℕ × ℕ → ℕ := fun t => (t.1 + t.2 + 1) / 2
  have incl : coveredBy N S ⊆ pairs.image recover := by
    intro n hn
    rw [coveredBy, Finset.mem_filter] at hn
    have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn.1)
    obtain ⟨p, q, hp, hq, heq⟩ := hn.2
    have hp' := hp.two_le
    refine Finset.mem_image.mpr ⟨(p,q), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, hp⟩, hq⟩
    · dsimp [recover]
      omega
  calc
    (coveredBy N S).card ≤ (pairs.image recover).card := Finset.card_le_card incl
    _ ≤ pairs.card := Finset.card_image_le
    _ = S.card * Nat.primeCounting (2*N) := by simp [pairs, Nat.mul_comm]

/-- The same threshold for "sufficiently large N" works for every offset set S. -/
theorem uniform_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ,
      ((coveredBy N S).card : ℝ) / (N : ℝ) ≤
      (2 * (Real.log 4 + ε)) * ((S.card : ℝ) / Real.log (2 * (N : ℝ))) := by
  have harg : Tendsto (fun N : ℕ => (2 : ℝ) * (N : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  have hbound := harg.eventually (Chebyshev.eventually_primeCounting_le hε)
  filter_upwards [hbound, eventually_gt_atTop (1 : ℕ)] with N hpc hN
  intro S
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos (by
    have : (1 : ℝ) < N := by exact_mod_cast hN
    linarith)
  have hf : ⌊(2 : ℝ) * (N : ℝ)⌋₊ = 2*N := by
    rw [show (2 : ℝ) * (N : ℝ) = ((2*N : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
  change (Nat.primeCounting ⌊(2 : ℝ) * (N : ℝ)⌋₊ : ℝ) ≤
    (Real.log 4 + ε) * (2 * (N : ℝ)) / Real.log (2 * (N : ℝ)) at hpc
  rw [hf] at hpc
  have hc : ((coveredBy N S).card : ℝ) ≤ (S.card : ℝ) * (Nat.primeCounting (2*N) : ℝ) := by
    exact_mod_cast count_pairs N S
  calc
    ((coveredBy N S).card : ℝ) / (N : ℝ) ≤
        ((S.card : ℝ) * (Nat.primeCounting (2*N) : ℝ)) / (N : ℝ) :=
      div_le_div_of_nonneg_right hc hpos.le
    _ ≤ ((S.card : ℝ) * ((Real.log 4 + ε) * (2 * (N : ℝ)) /
           Real.log (2 * (N : ℝ)))) / (N : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpc (Nat.cast_nonneg _)) hpos.le
    _ = (2 * (Real.log 4 + ε)) * ((S.card : ℝ) / Real.log (2 * (N : ℝ))) := by
      field_simp [hpos.ne', hlog.ne']

/-- The menu can be chosen separately for every N, with no bound on its largest entry. -/
theorem sublogarithmic_menus (S : ℕ → Finset ℕ)
    (h : Tendsto (fun N : ℕ => ((S N).card : ℝ) / Real.log (2 * (N : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ((coveredBy N (S N)).card : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have hu : Tendsto (fun N : ℕ =>
      (2 * (Real.log 4 + 1)) * (((S N).card : ℝ) / Real.log (2 * (N : ℝ)))) atTop (𝓝 0) := by
    simpa using Filter.Tendsto.const_mul (2 * (Real.log 4 + 1)) h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · exact Filter.Eventually.of_forall fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [uniform_bound 1 (by norm_num)] with N hn
    exact hn (S N)

#print axioms count_pairs
#print axioms uniform_bound
#print axioms sublogarithmic_menus

end A208243Menus
