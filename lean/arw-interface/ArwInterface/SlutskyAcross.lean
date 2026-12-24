/-
Slutsky's theorem for variables that live on a different probability space for each index.
All the spaces are put side by side in their infinite product with the product measure; there
the coordinate projections preserve the measures, so the laws do not change, and the version of
the theorem on a single space applies.
-/
import ArwInterface.Shared
import Mathlib.Probability.ProductMeasure

open MeasureTheory Filter
open scoped Topology

namespace ArwInterface

/-- A variable on the `n`-th space, read through the `n`-th coordinate of the product space, is
again almost everywhere measurable. -/
private lemma aemeasurable_eval {E : Type} [MeasurableSpace E] {Ω : ℕ → Type}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {W : ∀ n, Ω n → E} (hW : ∀ n, AEMeasurable (W n) (P n)) (n : ℕ) :
    AEMeasurable (fun ω : (∀ k, Ω k) => W n (ω n)) (Measure.infinitePi P) := by
  have h := measurePreserving_eval_infinitePi P n
  exact AEMeasurable.comp_measurable (f := Function.eval n) (g := W n)
    (by rw [h.map_eq]; exact hW n) h.measurable

/-- Convergence in distribution is the same for the variables on their own spaces and for the
variables read through the coordinates of the product space. -/
private lemma transfer {E : Type} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {W : ∀ n, Ω n → E}
    {Z : Ω' → E} (hW : ∀ n, AEMeasurable (W n) (P n)) (hZ : AEMeasurable Z P') :
    TendstoInDistribution (fun n (ω : ∀ k, Ω k) => W n (ω n)) atTop Z
        (fun _ => Measure.infinitePi P) P' ↔ TendstoInDistribution W atTop Z P P' := by
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ (aemeasurable_eval P hW) hZ,
    tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hW hZ]
  have key : ∀ n (f : BoundedContinuousFunction E ℝ),
      ∫ ω, f (W n (ω n)) ∂(Measure.infinitePi P) = ∫ x, f (W n x) ∂(P n) := by
    intro n f
    have h := measurePreserving_eval_infinitePi P n
    have hm : AEStronglyMeasurable (fun x => f (W n x))
        ((Measure.infinitePi P).map (Function.eval n)) := by
      rw [h.map_eq]
      exact (f.continuous.measurable.comp_aemeasurable (hW n)).aestronglyMeasurable
    exact (integral_map h.measurable.aemeasurable hm).symm.trans (by rw [h.map_eq])
  simp only [key]

/-- Slutsky's theorem when the `n`-th variables live on their own probability space. -/
theorem SlutskyAcross_holds : SlutskyAcross := by
  intro E _ _ _ _ Ω _ P _ Ω' _ P' _ X Y Z hXZ hY hXY
  have hX := hXZ.forall_aemeasurable
  have hZ := hXZ.aemeasurable_limit
  refine (transfer P hY hZ).1 ?_
  refine tendstoInDistribution_of_tendstoInMeasure_sub
    (X := fun n (ω : ∀ k, Ω k) => X n (ω n)) _ Z ((transfer P hX hZ).2 hXZ) ?_
    (aemeasurable_eval P hY)
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine Tendsto.congr (fun n => ?_) (hXY ε hε)
  have hS : NullMeasurableSet {ω | ε ≤ ‖Y n ω - X n ω‖} (P n) :=
    nullMeasurableSet_le aemeasurable_const
      (continuous_norm.measurable.comp_aemeasurable ((hY n).sub (hX n)))
  rw [← (measurePreserving_eval_infinitePi P n).measure_preimage hS]
  congr 1
  ext x
  simp

end ArwInterface
