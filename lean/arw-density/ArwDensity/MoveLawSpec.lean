import ArwDensity.MissPieces

/-!
The law of one instruction of a finite network is a probability, and `topple` is the mean over it.
-/

open MeasureTheory ArwMonotonicity
open scoped NNReal ENNReal

namespace ArwDensity

section

variable {V : Type} [Fintype V] {N : Data V}

instance instMeasurableSingletonMove : MeasurableSingletonClass (Move V) :=
  ⟨fun _ => trivial⟩

variable [DecidableEq V]

theorem moveLaw_apply (i : V) (m : Move V) :
    moveLaw N i {m} =
      match m with
      | none => ENNReal.ofReal (sleepProb N i)
      | some none => ENNReal.ofReal ((1 - sleepProb N i) * (1 - ∑ j, N.P i j))
      | some (some j) => ENNReal.ofReal ((1 - sleepProb N i) * N.P i j) := by
  unfold moveLaw
  simp only [Measure.add_apply, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply, smul_eq_mul]
  rcases m with _ | _ | j <;>
    simp [Set.indicator_apply]

theorem moveLaw_real (hN : Admissible N) (i : V) (m : Move V) :
    (moveLaw N i).real {m} =
      match m with
      | none => sleepProb N i
      | some none => (1 - sleepProb N i) * (1 - ∑ j, N.P i j)
      | some (some j) => (1 - sleepProb N i) * N.P i j := by
  have h1 := (sleepProb_pos hN i).le
  have h2 : 0 ≤ 1 - sleepProb N i := sub_nonneg.mpr (sleepProb_lt_one hN i).le
  have h3 := sink_nonneg hN i
  rw [measureReal_def, moveLaw_apply]
  rcases m with _ | _ | j
  · exact ENNReal.toReal_ofReal h1
  · exact ENNReal.toReal_ofReal (mul_nonneg h2 h3)
  · exact ENNReal.toReal_ofReal (mul_nonneg h2 (hN.nonneg i j))

theorem isProbabilityMeasure_moveLaw (hN : Admissible N) (i : V) :
    IsProbabilityMeasure (moveLaw N i) := by
  have h1 := (sleepProb_pos hN i).le
  have h2 : 0 ≤ 1 - sleepProb N i := sub_nonneg.mpr (sleepProb_lt_one hN i).le
  have h3 := sink_nonneg hN i
  have h4 : ∀ j, 0 ≤ (1 - sleepProb N i) * N.P i j := fun j => mul_nonneg h2 (hN.nonneg i j)
  constructor
  unfold moveLaw
  simp only [Measure.add_apply, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => h4 j),
    ← ENNReal.ofReal_add h1 (mul_nonneg h2 h3),
    ← ENNReal.ofReal_add (add_nonneg h1 (mul_nonneg h2 h3)) (Finset.sum_nonneg fun j _ => h4 j),
    ← ENNReal.ofReal_one, ← Finset.mul_sum]
  congr 1
  ring

end

theorem moveLawSpec_holds : MoveLawSpec := by
  intro V _ _ N hN i
  refine ⟨isProbabilityMeasure_moveLaw hN i, fun f η => ?_⟩
  simp only [Fintype.sum_option, moveLaw_real hN]
  unfold topple
  simp only [move, mul_add, Finset.mul_sum, mul_assoc]
  ring

end ArwDensity
