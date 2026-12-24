/-
Line 305: exhaustion by boxes. The boxes which contain the added particles are cofinal, and the
number of visited sites increases with the box.
-/
import LongRange.StageBLimitPieces

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

theorem BoxStepPiece_holds : BoxStepPiece := by
  intro hF hX hB d lam α r hd hlam hα hr β c a b hc hev
  obtain ⟨hR, hC, hE, hM, hMeas, hBr, hW, -⟩ := hF
  rw [hX hR hC hE hM hMeas hBr hW d lam α r hd hlam hα hr β, ENNReal.mul_iSup]
  refine iSup_le fun Λ => ?_
  refine le_trans (mul_le_mul' le_rfl (lintegral_mono fun ω => ?_))
    (hB d lam α r hd hlam hα hr β (Λ ∪ β.support) Finset.subset_union_right c a b hc hev)
  refine ENat.toENNReal_mono (Set.encard_le_encard (Set.inter_subset_inter ?_
    (Finset.coe_subset.2 Finset.subset_union_left)))
  have one_le : ∀ (W : Set (Site d)) x, (1 : ℕ∞) ≤ inside W (fun _ => 1) x := by
    intro W x
    unfold inside
    split
    · exact le_rfl
    · exact le_top
  exact ((hM hR hC hE (Site d)).1 _ _ _ _ _ _ (one_le _)
    ((hM hR hC hE (Site d)).2.2 _ _ _ (Finset.coe_subset.2 Finset.subset_union_left))
    (fun _ _ => Or.inl rfl) (fun _ => le_rfl)).2

end StageB
end ArwLongrange
