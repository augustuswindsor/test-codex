import Mathlib

namespace OMA.R_Erdos406_erdos_406_variants_one_two_R1_H2_R1_H2_R1
def H1 : Prop := ∀ k : ℕ, 4096 ≤ k → k < 164572 →
  ∃ i < 64, (2^k / 3^i)%3 = 0
end OMA.R_Erdos406_erdos_406_variants_one_two_R1_H2_R1_H2_R1

-- The doubling scan follows the merged proof. List.any supplies the digit witness.

private def hasZeroDigit (x : ℕ) : Bool :=
  (List.range 64).any fun i => x / 3 ^ i % 3 == 0

private def scan : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, x => hasZeroDigit x && scan n (2 * x % 3 ^ 64)

private theorem scan_spec : ∀ n k, scan n (2 ^ k % 3 ^ 64) = true →
    ∀ j < n, hasZeroDigit (2 ^ (k + j) % 3 ^ 64) = true
  | 0, _, _, _, hj => (Nat.not_lt_zero _ hj).elim
  | n + 1, k, h, j, hj => by
    simp only [scan, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have hnext : 2 * (2 ^ k % 3 ^ 64) % 3 ^ 64 = 2 ^ (k + 1) % 3 ^ 64 := by
        rw [Nat.mul_mod_mod, pow_succ' (2 : ℕ) k]
      rw [hnext] at h
      rw [show k + (j + 1) = k + 1 + j by omega]
      exact scan_spec n (k + 1) h.2 j (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunks : ∀ c : Fin 40, scan 4096 (2 ^ (4096 + 4096 * c.val) % 3 ^ 64) = true := by
  intro c
  fin_cases c <;> decide +kernel

theorem OMA.solution : OMA.R_Erdos406_erdos_406_variants_one_two_R1_H2_R1_H2_R1.H1 := by
  intro k hlo hhi
  have hc : (k - 4096) / 4096 < 40 := by omega
  have hz := scan_spec 4096 (4096 + 4096 * ((k - 4096) / 4096)) (chunks ⟨_, hc⟩)
    ((k - 4096) % 4096) (Nat.mod_lt _ (by norm_num))
  rw [show 4096 + 4096 * ((k - 4096) / 4096) + (k - 4096) % 4096 = k by omega] at hz
  obtain ⟨i, hi, hd⟩ := List.any_eq_true.mp hz
  have hi' := List.mem_range.mp hi
  have he : 2 ^ k / 3 ^ i % 3 = (2 ^ k % 3 ^ 64) / 3 ^ i % 3 := by
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (2 ^ k % 3 ^ 64), ← pow_succ,
      Nat.mod_mod_of_dvd]
    exact pow_dvd_pow 3 (by omega)
  exact ⟨i, hi', he.trans (beq_iff_eq.mp hd)⟩

#print axioms OMA.solution


