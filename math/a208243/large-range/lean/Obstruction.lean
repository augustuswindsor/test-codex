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

theorem no_fixed_cutoff (Q bound : ℕ) :
    ∃ n > bound, ∀ q ≤ Q, ¬Nat.Prime (2*n-1-q) := by
  let D := 2*Q+3
  let M := (bound+1)*D.factorial
  have hF : 0 < D.factorial := Nat.factorial_pos D
  have hM : bound+1 ≤ M := by
    dsimp [M]
    calc
      bound+1 = (bound+1)*1 := by omega
      _ ≤ (bound+1)*D.factorial := Nat.mul_le_mul_left _ hF
  refine ⟨M+Q+2, by omega, ?_⟩
  intro q hq hp
  let k := D-q
  have hkpos : 1 < k := by dsimp [k, D]; omega
  have hkmax : k ≤ D := Nat.sub_le _ _
  have hkfac : k ∣ D.factorial := Nat.dvd_factorial (by omega) hkmax
  have hkM : k ∣ M := dvd_mul_of_dvd_right hkfac _
  have hdvd : k ∣ 2*M+k := dvd_add (dvd_mul_of_dvd_right hkM _) dvd_rfl
  have heq : 2*(M+Q+2)-1-q = 2*M+k := by dsimp [k, D]; omega
  rw [heq] at hp
  rcases (Nat.dvd_prime hp).mp hdvd with hk | hk <;> omega

end PracticalCutoff
