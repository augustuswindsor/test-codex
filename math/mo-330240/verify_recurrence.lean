import Mathlib

set_option autoImplicit false

namespace OMA.S_mo_330240

open Polynomial

/-- The sequence A(n) of Example 2. -/
noncomputable def A : ℕ → (ZMod 2)[X]
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => X
  | n + 4 => X ^ 4 * A n + X ^ 2 * A (n + 1) + X * A (n + 2)

theorem cubic (n : ℕ) :
    A (n + 3) = X * A (n + 2) + (X ^ 2 + X) * A (n + 1) + X ^ 3 * A n := by
  induction n with
  | zero => simp [A]
  | succ n ih =>
    change A (n + 4) = X * A (n + 3) + (X ^ 2 + X) * A (n + 2) + X ^ 3 * A (n + 1)
    rw [A.eq_5, ih]
    have hTwo : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
    linear_combination -(X ^ 2 * A (n + 2) + X ^ 3 * A (n + 1)) * hTwo

end OMA.S_mo_330240

#print axioms OMA.S_mo_330240.cubic
