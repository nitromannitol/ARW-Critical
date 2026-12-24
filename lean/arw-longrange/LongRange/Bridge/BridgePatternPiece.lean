/-
`BridgePatternPiece`: the three facts on the weight of a sleeper pattern. The product of coins on
a finite set is the sum of the point masses with the weights `patWeight`.
-/
import LongRange.StageBBridgeParts
import LongRange.MarkLaws

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace StageB

private lemma sum_prod_bool {V : Type} [Fintype V] [DecidableEq V] (f : V → Bool → ℝ) :
    ∑ a : V → Bool, ∏ x, f x (a x) = ∏ x, (f x true + f x false) := by
  rw [← Fintype.prod_sum]
  simp

private lemma coin_single (r : ℝ) (_hr0 : 0 ≤ r) (_hr1 : r ≤ 1) (b : Bool) :
    coin r {b} = ENNReal.ofReal (if b then r else 1 - r) := by
  cases b <;> simp [coin]

theorem BridgePatternPiece_holds : BridgePatternPiece := by
  intro V _ _ r hr0 hr1
  have hnn : ∀ b : Bool, 0 ≤ if b then r else 1 - r := fun b => by
    cases b <;> simp [hr0, hr1]
  refine ⟨?_, fun x => ?_, fun X _ μ _ f hf => ?_⟩
  · unfold patWeight
    rw [sum_prod_bool fun _ b => if b then r else 1 - r]
    simp
  · have h : ∀ a : V → Bool, patWeight r a * (if a x then 1 else 0)
        = ∏ y, (if a y then r else 1 - r) * (if y = x then (if a y then 1 else 0) else 1) :=
      fun a => by
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ x
          fun y => if a y then (1 : ℝ) else 0]
        simp [patWeight]
    simp only [h]
    rw [sum_prod_bool fun y b =>
      (if b then r else 1 - r) * (if y = x then (if b then 1 else 0) else 1)]
    refine (Finset.prod_congr rfl fun y _ => ?_).trans
      ((Finset.prod_ite_eq' Finset.univ x fun _ => r).trans (ite_eq_left (Finset.mem_univ x)))
    by_cases hy : y = x <;> simp [hy]
  · have : IsProbabilityMeasure (coin r) := Short.MarkLaws.coin_prob hr0 hr1
    set ν := Measure.infinitePi fun _ : V => coin r with hν
    have hpt : ∀ a : V → Bool, ν {a} = ENNReal.ofReal (patWeight r a) := fun a => by
      rw [hν, Measure.infinitePi_singleton_of_fintype, patWeight,
        ENNReal.ofReal_prod_of_nonneg fun x _ => hnn (a x)]
      exact Finset.prod_congr rfl fun x _ => coin_single r hr0 hr1 (a x)
    have hdec : ν.prod μ = ∑ a : V → Bool, ν {a} • μ.map (Prod.mk a) := by
      conv_lhs => rw [← Measure.sum_smul_dirac ν, Measure.sum_fintype]
      rw [← Measure.sum_fintype, Measure.prod_sum_left, Measure.sum_fintype]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Measure.prod_smul_left, Measure.dirac_prod]
    have hi : ∀ a : V → Bool, Integrable f (ν {a} • μ.map (Prod.mk a)) := fun a =>
      (((measurableEmbedding_prodMk_left a).integrable_map_iff).2 (hf a)).smul_measure
        (measure_ne_top _ _)
    rw [hdec]
    refine ⟨integrable_finsetSum_measure.2 fun a _ => hi a, ?_⟩
    rw [integral_finsetSum_measure fun a _ => hi a]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h0 : 0 ≤ patWeight r a := Finset.prod_nonneg fun x _ => hnn (a x)
    rw [integral_smul_measure, (measurableEmbedding_prodMk_left a).integral_map, hpt,
      ENNReal.toReal_ofReal h0, smul_eq_mul]

end StageB
end ArwLongrange
