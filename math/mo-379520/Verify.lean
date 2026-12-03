import Mathlib

set_option autoImplicit false

namespace OMA.S_mo_379520

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    (∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) ↔
    (∃ a c : V, a ≠ c ∧ 1 < (Finset.univ.filter (fun b => G.Adj a b ∧ G.Adj c b)).card) := by
  intro V _ _ G _
  constructor
  · rintro ⟨a, b, c, d, _, hac, _, _, hbd, _, hab, hbc, hcd, hda⟩
    refine ⟨a, c, hac, Finset.one_lt_card.mpr ⟨b, ?_, d, ?_, hbd⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hbc.symm⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hda.symm, hcd⟩
  · rintro ⟨a, c, hac, hcount⟩
    obtain ⟨b, hb, d, hd, hbd⟩ := Finset.one_lt_card.mp hcount
    obtain ⟨hab, hcb⟩ := (Finset.mem_filter.mp hb).2
    obtain ⟨had, hcd⟩ := (Finset.mem_filter.mp hd).2
    exact ⟨a, b, c, d, hab.ne, hac, had.ne, hcb.symm.ne, hbd, hcd.ne,
      hab, hcb.symm, hcd, had.symm⟩

end OMA.S_mo_379520


-- Credit: @augustuswindsor

theorem OMA.solution : type_of% @OMA.S_mo_379520.main := by
  intro V _ _ G _
  constructor
  · rintro ⟨a, b, c, d, _, hac, _, _, hbd, _, hab, hbc, hcd, hda⟩
    refine ⟨a, c, hac, Finset.one_lt_card.mpr ⟨b, ?_, d, ?_, hbd⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hbc.symm⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hda.symm, hcd⟩
  · rintro ⟨a, c, hac, hcount⟩
    obtain ⟨b, hb, d, hd, hbd⟩ := Finset.one_lt_card.mp hcount
    obtain ⟨hab, hcb⟩ := (Finset.mem_filter.mp hb).2
    obtain ⟨had, hcd⟩ := (Finset.mem_filter.mp hd).2
    exact ⟨a, b, c, d, hab.ne, hac, had.ne, hcb.symm.ne, hbd, hcd.ne,
      hab, hcb.symm, hcd, had.symm⟩

#print axioms OMA.solution

