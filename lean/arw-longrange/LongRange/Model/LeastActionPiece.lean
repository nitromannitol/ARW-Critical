/-
`LeastActionPiece` (line 93 of the text): least action, for two systems of which one has more
deliveries, a larger configuration or a smaller threshold. At the first toppling of the legal list
which exceeds the counts of the stabilizing one, `ComparisonPiece` gives a contradiction.
-/
import LongRange.ModelPieces

open ArwMonotonicity ArwDensity

namespace ArwLongrange

theorem LeastActionPiece_holds : LeastActionPiece := by
  intro hR hC V _ θ θ' s s' η η' l l' h1 hθ hs hη hl hst
  have legal := (hR V s η).2.2.1
  have key : ∀ p : List V, TLegal θ s η p →
      (∀ x ∈ p, (actives ((mrun s' η' l').1 x) : ℕ∞) < θ' x) → ∀ x, p.count x ≤ l'.count x := by
    intro p
    induction p using List.reverseRecOn with
    | nil => simp
    | append_singleton p a ih =>
      intro hp hstab x
      obtain ⟨hp', ha⟩ := (legal θ p a).mp hp
      have hle := ih hp' fun y hy => hstab y (List.mem_append_left _ hy)
      by_cases hx : x = a
      · subst hx
        rw [List.count_append, List.count_singleton_self]
        by_contra h
        have heq : l'.count x = p.count x := by
          have := hle x
          omega
        have hcmp := hC hR V θ s s' η η' p l' (fun y => (h1 y).trans (hθ y)) hs hη hp' hle x heq
        have h2 : θ' x ≤ (actives ((mrun s' η' l').1 x) : ℕ∞) :=
          (hθ x).trans (ha.trans (by exact_mod_cast hcmp))
        exact absurd (hstab x (by simp)) (not_lt.mpr h2)
      · have : (p ++ [a]).count x = p.count x := by
          simp [List.count_append, Ne.symm hx]
        rw [this]
        exact hle x
  exact key l hl fun x hx => hst x hx

end ArwLongrange
