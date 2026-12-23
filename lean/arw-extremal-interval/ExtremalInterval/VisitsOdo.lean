/-
A site of a finite set is visited exactly if an instruction is used there in some legal run.
-/
import ExtremalInterval.Pieces
import ArwDensity.Conservation

namespace ArwExtremal

open ArwDensity ArwMonotonicity

/-- A site is visited if and only if the number of instructions used there is not zero. -/
theorem pVisitsOdo_holds : pVisitsOdo := by
  intro V I z x hx
  have hodo : odoV 1 V (z, I) x ≠ 0 ↔ ∃ l, Legal 1 V (z, I) l ∧ x ∈ l := by
    simp [odoV, List.count_eq_zero]
  rw [hodo]
  constructor
  · rintro ⟨l, hl, ha⟩
    exact ⟨l ++ [x], (legal_snoc _ _ _ _).2 ⟨hl, hx, ha⟩, by simp⟩
  · rintro ⟨l, hl, hxl⟩
    obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hxl
    refine ⟨l.take k, fun j hj => ?_, ?_⟩
    · have hj' : j < l.length := lt_of_lt_of_le hj (List.length_take_le' _ _)
      have hjk : j ≤ k := (lt_of_lt_of_le hj (List.length_take_le _ _)).le
      rw [List.getElem_take, List.take_take, min_eq_left hjk]
      exact hl j hj'
    · rw [← hkx]
      exact (hl k hk).2

end ArwExtremal
