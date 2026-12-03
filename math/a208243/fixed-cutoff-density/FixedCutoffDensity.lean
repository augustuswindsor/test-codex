import Mathlib

/-!
# A counting obstruction to a fixed upper bound on q in A208243

Only the equality and the primality of p are used. The practical-number
requirements would produce a subset of the indices counted here.
-/

namespace A208243FixedCutoff

noncomputable def covered (N Q : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N + 1)).filter
    (fun n => ∃ p q : ℕ, p.Prime ∧ q ≤ Q ∧ 2*n - 1 = p + q)

/-- Each covered index is recovered from a prime at most 2N and an offset at most Q. -/
theorem covered_card_le (N Q : ℕ) :
    (covered N Q).card ≤ (Q+1) * Nat.primeCounting (2*N) := by
  classical
  let pairs := (Nat.primesLE (2*N)).product (Finset.range (Q+1))
  let recover : ℕ × ℕ → ℕ := fun t => (t.1 + t.2 + 1) / 2
  have hsub : covered N Q ⊆ pairs.image recover := by
    intro n hn
    rw [covered, Finset.mem_filter] at hn
    have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn.1)
    obtain ⟨p, q, hp, hq, heq⟩ := hn.2
    have hp' : 2 ≤ p := hp.two_le
    refine Finset.mem_image.mpr ⟨(p,q), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, hp⟩,
        Finset.mem_range.mpr (by omega)⟩
    · dsimp [recover]
      omega
  calc
    (covered N Q).card ≤ (pairs.image recover).card := Finset.card_le_card hsub
    _ ≤ pairs.card := Finset.card_image_le
    _ = (Q+1) * Nat.primeCounting (2*N) := by simp [pairs, Nat.mul_comm]

#print axioms covered_card_le

end A208243FixedCutoff

namespace A208243FixedCutoff

open Filter Topology

private theorem prime_density_real :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / x) atTop (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hh : Tendsto (fun x : ℝ => (Real.log 4 + 1) * (Real.log x)⁻¹) atTop (𝓝 0) := by
    simpa using Filter.Tendsto.const_mul (Real.log 4 + 1) hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact div_nonneg (Nat.cast_nonneg _) hx
  · filter_upwards [Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num),
      eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hpos : 0 < x := by linarith
    have hlog : 0 < Real.log x := Real.log_pos hx1
    calc
      (Nat.primeCounting ⌊x⌋₊ : ℝ) / x ≤ ((Real.log 4 + 1) * x / Real.log x) / x :=
        div_le_div_of_nonneg_right hx hpos.le
      _ = (Real.log 4 + 1) * (Real.log x)⁻¹ := by
        field_simp [hpos.ne', hlog.ne']

/-- A fixed offset cutoff covers a set of indices of natural density zero. -/
theorem covered_density_zero (Q : ℕ) :
    Tendsto (fun N : ℕ => ((covered N Q).card : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have harg : Tendsto (fun N : ℕ => (2 : ℝ) * (N : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  have hpc : Tendsto (fun N : ℕ => (Nat.primeCounting (2*N) : ℝ) / (2*(N : ℝ)))
      atTop (𝓝 0) := by
    convert prime_density_real.comp harg using 1
    funext N
    have hf : ⌊(2 : ℝ) * (N : ℝ)⌋₊ = 2*N := by
      rw [show (2 : ℝ) * (N : ℝ) = ((2 * N : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
    simp only [Function.comp_apply, hf]
  have hu : Tendsto (fun N : ℕ =>
      (2*((Q : ℝ)+1)) * ((Nat.primeCounting (2*N) : ℝ) / (2*(N : ℝ)))) atTop (𝓝 0) := by
    simpa using Filter.Tendsto.const_mul (2*((Q : ℝ)+1)) hpc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · exact Filter.Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hcast : ((covered N Q).card : ℝ) ≤ ((Q : ℝ)+1) * (Nat.primeCounting (2*N) : ℝ) := by
      exact_mod_cast covered_card_le N Q
    have hpos : 0 < (N : ℝ) := by exact_mod_cast hN
    calc
      ((covered N Q).card : ℝ) / (N : ℝ)
          ≤ (((Q : ℝ)+1) * (Nat.primeCounting (2*N) : ℝ)) / (N : ℝ) :=
        div_le_div_of_nonneg_right hcast hpos.le
      _ = (2*((Q : ℝ)+1)) * ((Nat.primeCounting (2*N) : ℝ) / (2*(N : ℝ))) := by
        field_simp [hpos.ne']

#print axioms covered_density_zero

end A208243FixedCutoff
