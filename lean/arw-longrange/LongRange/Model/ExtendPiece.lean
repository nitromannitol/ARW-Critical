/-
`ExtendPiece` (line 93 of the text): a legal list of the larger system extends to one which uses
every site at least as often as a given legal list of the smaller one.
-/
import LongRange.ModelPieces

open ArwMonotonicity ArwDensity

namespace ArwLongrange

theorem ExtendPiece_holds : ExtendPiece := by
  intro hR hC V _ θ θ' s s' η η' l l' h1 hθ hs hη hl hl'
  have legal := (hR V s η).2.2.1
  have legal' := (hR V s' η').2.2.1
  induction l using List.reverseRecOn with
  | nil => exact ⟨[], by simpa using hl', by simp, by simp⟩
  | append_singleton l a ih =>
    obtain ⟨hl, ha⟩ := (legal θ l a).mp hl
    obtain ⟨m, hm, hmem, hcount⟩ := ih hl
    by_cases h : (l ++ [a]).count a ≤ (l' ++ m).count a
    · refine ⟨m, hm, fun x hx => List.mem_append_left _ (hmem x hx), fun x => ?_⟩
      by_cases hx : x = a
      · subst hx
        exact h
      · have : (l ++ [a]).count x = l.count x := by
          simp [List.count_append, Ne.symm hx]
        rw [this]
        exact hcount x
    · have heq : (l' ++ m).count a = l.count a := by
        rw [List.count_append (l₁ := l), List.count_singleton_self] at h
        have := hcount a
        omega
      have hcmp := hC hR V θ s s' η η' l (l' ++ m) (fun x => (h1 x).trans (hθ x)) hs hη hl
        hcount a heq
      refine ⟨m ++ [a], ?_, fun x hx => ?_, fun x => ?_⟩
      · rw [← List.append_assoc, legal' θ' (l' ++ m) a]
        exact ⟨hm, (hθ a).trans (ha.trans (by exact_mod_cast hcmp))⟩
      · rcases List.mem_append.mp hx with hx | hx
        · exact List.mem_append_left _ (hmem x hx)
        · exact List.mem_append_right _ hx
      · rw [← List.append_assoc, List.count_append (l₁ := l), List.count_append (l₁ := l' ++ m)]
        exact Nat.add_le_add_right (hcount x) _

end ArwLongrange
