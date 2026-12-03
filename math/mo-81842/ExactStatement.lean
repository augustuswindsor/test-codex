import Mathlib

open MeasureTheory

namespace OMA.S_mo_81842

/-- https://mathoverflow.net/questions/81842
If an occupation time lies between 0 and t and a weight is nonnegative, its
exponential damping is between e^(−t) and 1 times the undamped integral.
This is the conditional Feynman–Kac bound for the displayed heat equation;
the representation and Brownian occupation time are not formalized here.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (t : ℝ) (a w : Ω → ℝ), 0 ≤ t →
    (∀ᵐ x ∂μ, 0 ≤ a x ∧ a x ≤ t ∧ 0 ≤ w x) →
    Integrable w μ → Integrable (fun x => Real.exp (-a x) * w x) μ →
    Real.exp (-t) * (∫ x, w x ∂μ) ≤ ∫ x, Real.exp (-a x) * w x ∂μ ∧
    (∫ x, Real.exp (-a x) * w x ∂μ) ≤ ∫ x, w x ∂μ := by
  intro Ω _ μ t a w _ ha hw hd
  constructor
  · rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_mono_ae (hw.const_mul (Real.exp (-t))) hd
    filter_upwards [ha] with x hx
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hx.2.1)) hx.2.2
  · apply MeasureTheory.integral_mono_ae hd hw
    filter_upwards [ha] with x hx
    calc
      Real.exp (-a x) * w x ≤ 1 * w x :=
        mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.1)) hx.2.2
      _ = w x := one_mul _

end OMA.S_mo_81842
#print axioms OMA.S_mo_81842.main
