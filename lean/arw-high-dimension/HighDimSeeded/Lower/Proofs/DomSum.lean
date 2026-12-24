/-
The row `DomSumStmt` (o.386-387): summing over the root puts each vertex of a labelled tree under
counting measure.
-/
import HighDimSeeded.Lower.Cuts.Expand
import HighDimSeeded.Lower.Proofs.Shared.Dom

set_option autoImplicit false

namespace ArwHighDim.Seeded.Lower.LowerCut

theorem DomSumStmt_holds : DomSumStmt := by
  intro Ts
  refine ⟨(Ts.map fun T => (T.k : ℝ) + 1).sum, List.sum_nonneg fun x hx => ?_,
    fun d n hd C Φ f hC hf hdom => ?_⟩
  · obtain ⟨T, -, rfl⟩ := List.mem_map.1 hx
    positivity
  have h2d : (0 : ℝ) < 2 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  set W : Term d n → ℝ := fun t => ∑ i ∈ t.1, f i with hW
  have hW0 : ∀ t, 0 ≤ W t := fun t => Finset.sum_nonneg fun i _ => hf i
  change (∑ v : Torus d n, ∑ t : Term d n, |Φ v t| * W t) ≤ _
  rw [show (Ts.map fun T => (T.k : ℝ) + 1).sum * C * ∑ x, f x
    = C * ((Ts.map fun T => (T.k : ℝ) + 1).sum * ∑ x, f x) by ring]
  refine dom_total hC hdom W hW0 _ _ fun T _ => ?_
  have hpt : ∀ (v : Torus d n) (e : Fin T.k → Fin d × Bool),
      W (T.term v e) ≤ ∑ a : Fin (T.k + 1), f (T.pos v e a.val) := fun v e =>
    sum_le_sum_pos T v e (Finset.image_subset_image (Finset.subset_univ _)) f hf
  have h1 : (∑ v : Torus d n, ∑ e : Fin T.k → Fin d × Bool, W (T.term v e))
      ≤ ((T.k : ℝ) + 1) * (∑ x, f x) * (2 * d : ℝ) ^ T.k := by
    refine (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun e _ => hpt v e).trans
      (le_of_eq ?_)
    rw [Finset.sum_comm,
      Finset.sum_congr rfl fun e _ => Finset.sum_comm (s := Finset.univ (α := Torus d n))
        (t := Finset.univ (α := Fin (T.k + 1)))]
    simp only [sum_pos, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    ring
  rw [div_le_iff₀ (pow_pos h2d _)]
  exact h1

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.DomSumStmt_holds
