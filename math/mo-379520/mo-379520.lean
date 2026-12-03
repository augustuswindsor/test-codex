import OMAStatements.S_mo_379520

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
