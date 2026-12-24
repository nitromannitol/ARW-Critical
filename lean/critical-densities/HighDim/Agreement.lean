/-
A11: the coefficients of the mean count up to order `ℓ` are those of the derivative of
`log P(G_ℓ)`, on a finite subset of `ℤ^d` (driven.tex, l.303-305).
-/
import HighDim.CutAgree

open ArwMonotonicity
open scoped Classical

namespace ArwHighDim

theorem Agreement_holds : Agreement := by
  intro hT _ lam hlam ℓ d _ V n hn s
  have h0 : ∀ i j, 0 ≤ walkM d V i j := by
    intro i j
    show 0 ≤ (if Adj (i : Site d) (j : Site d) then 1 / (2 * (d : ℝ)) else 0)
    split_ifs
    · positivity
    · exact le_rfl
  have hdiag : ∀ i, walkM d V i i = 0 := by
    intro i
    show (if Adj (i : Site d) (i : Site d) then 1 / (2 * (d : ℝ)) else 0) = 0
    rw [ite_eq_right]
    simp [Adj]
  have h := cutAgree_holds hT lam hlam V (walkM d V) h0 hdiag ℓ n hn
  rw [Fintype.card_coe] at h
  refine ⟨h.2.1, fun _ => h.2.2⟩

end ArwHighDim
