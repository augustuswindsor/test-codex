import Mathlib

namespace Damping
open MeasureTheory

private theorem integral_equal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hle : f ≤ᵐ[μ] g) :
    (∫ x, f x ∂μ) = (∫ x, g x ∂μ) ↔ f =ᵐ[μ] g := by
  constructor
  · intro h
    have hpos : 0 ≤ᵐ[μ] (g - f) := by
      filter_upwards [hle] with x hx
      exact sub_nonneg.mpr hx
    have hzero : (∫ x, (g-f) x ∂μ) = 0 := by
      change (∫ x, g x - f x ∂μ) = 0
      rw [integral_sub hg hf, h, sub_self]
    have hpoint := (integral_eq_zero_iff_of_nonneg_ae hpos (hg.sub hf)).mp hzero
    filter_upwards [hpoint] with x hx
    change g x - f x = 0 at hx
    exact (sub_eq_zero.mp hx).symm
  · exact integral_congr_ae

private theorem weight_eq (a b w : ℝ) :
    Real.exp (-a)*w = Real.exp (-b)*w ↔ w=0 ∨ a=b := by
  constructor
  · intro h
    have hprod : (Real.exp (-a) - Real.exp (-b)) * w = 0 := by
      rw [sub_mul, h, sub_self]
    rcases mul_eq_zero.mp hprod with e | e
    · exact Or.inr (neg_inj.mp (Real.exp_injective (sub_eq_zero.mp e)))
    · exact Or.inl e
  · rintro (rfl | rfl) <;> simp

/-- Both equality cases, without requiring the weight to be positive everywhere. -/
theorem equality_cases {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (t : ℝ) (a w : Ω → ℝ) (ha : ∀ᵐ x ∂μ, 0 ≤ a x ∧ a x ≤ t ∧ 0 ≤ w x)
    (hw : Integrable w μ) (hd : Integrable (fun x => Real.exp (-a x)*w x) μ) :
    ((Real.exp (-t)*(∫ x,w x ∂μ) = (∫ x, Real.exp (-a x)*w x ∂μ)) ↔
      ∀ᵐ x ∂μ, w x=0 ∨ a x=t) ∧
    (((∫ x, Real.exp (-a x)*w x ∂μ) = (∫ x,w x ∂μ)) ↔
      ∀ᵐ x ∂μ, w x=0 ∨ a x=0) := by
  have lower : (fun x => Real.exp (-t)*w x) ≤ᵐ[μ] (fun x => Real.exp (-a x)*w x) := by
    filter_upwards [ha] with x hx
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hx.2.1)) hx.2.2
  have upper : (fun x => Real.exp (-a x)*w x) ≤ᵐ[μ] w := by
    filter_upwards [ha] with x hx
    simpa using mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.1)) hx.2.2
  constructor
  · rw [← integral_const_mul, integral_equal (hw.const_mul _) hd lower]
    constructor
    · intro h
      filter_upwards [h] with x hx
      exact ((weight_eq t (a x) (w x)).mp hx).imp_right Eq.symm
    · intro h
      filter_upwards [h] with x hx
      exact (weight_eq t (a x) (w x)).mpr (hx.imp_right Eq.symm)
  · rw [integral_equal hd hw upper]
    constructor
    · intro h
      filter_upwards [h] with x hx
      apply (weight_eq (a x) 0 (w x)).mp
      simpa using hx
    · intro h
      filter_upwards [h] with x hx
      simpa using (weight_eq (a x) 0 (w x)).mpr hx

#print axioms equality_cases

end Damping
