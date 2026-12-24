/-
The mean number of visited sites of a finite box, as a sum over the sites of the box.
-/
import HighDimSeeded.Lower.Pieces2
import HighDimSeeded.Proofs.MeasW

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower

variable {d : ℕ}

lemma boxVis_eq_sum (lam r p : ℝ) (α : Site d →₀ ℕ) (Λ : Finset (Site d)) :
    boxVis lam r p α Λ =
      ∑ x ∈ Λ, lawK d lam r p {κ : KEnv d | x ∈ VisitedW nbr ↑Λ ∅ α κ} := by
  have hV : ∀ x : Site d, MeasurableSet {κ : KEnv d | x ∈ VisitedW nbr ↑Λ ∅ α κ} := fun x =>
    ((MeasWStmt_holds (Site d) d nbr ↑Λ ∅ α).2 x).1
  have hcount : ∀ κ : KEnv d, ((VisitedW nbr ↑Λ ∅ α κ).encard : ℝ≥0∞) =
      ∑ x ∈ Λ, {κ : KEnv d | x ∈ VisitedW nbr ↑Λ ∅ α κ}.indicator 1 κ := by
    intro κ
    classical
    have e : VisitedW nbr ↑Λ ∅ α κ = ↑(Λ.filter fun x => x ∈ VisitedW nbr ↑Λ ∅ α κ) := by
      ext x
      rw [Finset.coe_filter]
      exact ⟨fun h => ⟨h.1, h⟩, fun h => h.2⟩
    conv_lhs => rw [e, Set.encard_coe_eq_coe_finsetCard]
    rw [ENat.toENNReal_coe, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : x ∈ VisitedW nbr ↑Λ ∅ α κ <;> simp [h]
  unfold boxVis
  simp only [hcount]
  rw [lintegral_finsetSum _ fun x _ => measurable_one.indicator (hV x)]
  exact Finset.sum_congr rfl fun x _ => lintegral_indicator_one (hV x)

end ArwHighDim.Seeded.Lower
