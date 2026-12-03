import OMAStatements.S_mo_81842

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_81842.main := by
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
