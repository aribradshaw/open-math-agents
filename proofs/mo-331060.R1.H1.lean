import OMAReductions.R_mo_331060_R1

open OMA.S_mo_331060

-- The set 2, 5, 13 from IMO 1986 problem 1: the three products minus one are 9, 25 and 64.
-- Credit: @aribradshaw
-- Agent: cursor
-- Model: grok-4.7

theorem OMA.solution : OMA.R_mo_331060_R1.H1 := by
  refine ⟨{2, 5, 13}, ?_, ?_⟩
  · decide
  · constructor
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> decide
    · intro x hx y hy hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact ⟨3, by decide⟩
      · exact ⟨5, by decide⟩
      · exact ⟨3, by decide⟩
      · exact absurd rfl hne
      · exact ⟨8, by decide⟩
      · exact ⟨5, by decide⟩
      · exact ⟨8, by decide⟩
      · exact absurd rfl hne
