/-
The torus model is a probability space: there is a point other than `0`, so the sum of the weights
is positive.
-/
import LongRange.StageBModelPieces
import LongRange.MarkLaws

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange

theorem TorusLawPiece_holds : TorusLawPiece := by
  intro d N _ lam α r p hd hN hlam _ hr hp
  have : Fact (1 < N) := ⟨hN⟩
  have hw : ∀ x : Torus d N, 0 ≤ torusWeight α x := by
    intro x
    unfold torusWeight weight
    split
    · exact le_rfl
    · exact Real.rpow_nonneg (Real.sqrt_nonneg _) _
  set x₀ : Torus d N := fun _ => 1 with hx₀
  have hlift : torusLift x₀ ≠ 0 := by
    intro h
    have h' : (x₀ ⟨0, hd⟩).valMinAbs = 0 := congrFun h ⟨0, hd⟩
    exact one_ne_zero ((ZMod.valMinAbs_eq_zero _).1 h')
  have hpos : 0 < torusWeight α x₀ := by
    unfold torusWeight weight
    rw [ite_eq_right hlift]
    refine Real.rpow_pos_of_pos (Real.sqrt_pos.2 ?_) _
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hlift
    have : ((torusLift x₀ i : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hi
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by positivity⟩
  have hZ : 0 < ∑ x : Torus d N, torusWeight α x :=
    hpos.trans_le (Finset.single_le_sum (fun x _ => hw x) (Finset.mem_univ x₀))
  have hstep : IsProbabilityMeasure (torusStepLaw d N α) := by
    refine ⟨?_⟩
    have h0 : ∀ x : Torus d N, 0 ≤ torusStep α x := fun x =>
      mul_nonneg (inv_nonneg.2 hZ.le) (hw x)
    have h1 : ∑ x : Torus d N, torusStep α x = 1 := by
      unfold torusStep torusEps
      rw [← Finset.mul_sum, inv_mul_cancel₀ hZ.ne']
    rw [torusStepLaw, Measure.finsetSum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => h0 x, h1, ENNReal.ofReal_one]
  refine ⟨hstep, ?_⟩
  have : IsProbabilityMeasure (sleepLaw (torusStepLaw d N α) lam) := by
    have hs : Measurable (some : Torus d N → Option (Torus d N)) := .of_discrete
    have : IsProbabilityMeasure ((torusStepLaw d N α).map some) :=
      (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 hstep
    refine ⟨?_⟩
    have h0 := Short.MarkLaws.sOf_nonneg hlam
    have h1 := Short.MarkLaws.sOf_lt_one hlam
    simp only [sleepLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add h0 (by unfold uOf; linarith)]
    simp [uOf]
  have : IsProbabilityMeasure (coin r) := Short.MarkLaws.coin_prob hr.1 hr.2
  have : IsProbabilityMeasure (coin p) := Short.MarkLaws.coin_prob hp.1 hp.2
  unfold torusLaw keepLaw
  infer_instance

end ArwLongrange
