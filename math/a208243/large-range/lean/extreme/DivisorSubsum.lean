private def admissibleDivisors (q : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (d ∣ q) && decide (d ∉ ds) &&
      decide (d ≤ ds.sum + 1) && admissibleDivisors q ds

private theorem divisorSubsum {q : ℕ} (ds : List ℕ) (hds : admissibleDivisors q ds = true) :
    ∀ m ≤ ds.sum, ∃ S : Finset ℕ, S ⊆ ds.toFinset ∧ (∀ d ∈ S, d ∣ q) ∧
      (∑ d ∈ S, d) = m := by
  induction ds with
  | nil =>
      intro m hm
      have hz : m = 0 := by simpa using hm
      subst m
      exact ⟨∅, by simp, by simp, by simp⟩
  | cons d ds ih =>
      simp only [admissibleDivisors, Bool.and_eq_true, decide_eq_true_eq] at hds
      obtain ⟨⟨⟨hd, hnd⟩, hfit⟩, htail⟩ := hds
      intro m hm
      simp only [List.sum_cons] at hm
      by_cases hsmall : m ≤ ds.sum
      · obtain ⟨S, hS, hdvd, hsum⟩ := ih htail m hsmall
        refine ⟨S, ?_, hdvd, hsum⟩
        intro x hx
        rw [List.toFinset_cons, Finset.mem_insert]
        exact Or.inr (hS hx)
      · have hdm : d ≤ m := by omega
        obtain ⟨S, hS, hdvd, hsum⟩ := ih htail (m - d) (by omega)
        have fresh : d ∉ S := fun h => hnd (List.mem_toFinset.mp (hS h))
        refine ⟨insert d S, ?_, ?_, ?_⟩
        · intro x hx
          rw [List.toFinset_cons, Finset.mem_insert]
          exact (Finset.mem_insert.mp hx).imp_right (fun h => hS h)
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hd
          · exact hdvd x hx
        · rw [Finset.sum_insert fresh, hsum]
          omega

private theorem coveringDivisors (q : ℕ) (hq : 0 < q) (ds : List ℕ)
    (hsize : (∑ d ∈ q.divisors, d) ≤ ds.sum)
    (hvalid : admissibleDivisors q ds = true) : IsPractical q := by
  refine ⟨hq, ?_⟩
  intro m hm
  rw [ArithmeticFunction.sigma_one_apply] at hm
  obtain ⟨S, _, hd, hs⟩ := divisorSubsum ds hvalid m (hm.trans hsize)
  exact ⟨S, fun d h => Nat.mem_divisors.mpr ⟨hd d h, ne_of_gt hq⟩, hs⟩
