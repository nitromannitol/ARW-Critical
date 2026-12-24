import Threshold.Gap

/-!
The letter after `c` jumps of a stack is a jump with probability `u`, whatever the jumps are, and
hence `GapPiece`.
-/

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold

variable {d : ℕ}

/-- The first letter of a stack of independent letters splits off. -/
private lemma first_step (lam : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam) (S : Set (ℕ → Instr d))
    (hS : MeasurableSet S) :
    (stackLaw d lam).real S
      = sOf lam * (stackLaw d lam).real (consSeq none ⁻¹' S)
        + ∑ p : Fin d × Bool,
          uOf lam / (2 * d) * (stackLaw d lam).real (consSeq (some p) ⁻¹' S) := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (stackLaw d lam) := by unfold stackLaw; infer_instance
  have hsing : ∀ s : Set (Instr d), MeasurableSet s := fun _ => trivial
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 ≤ sOf lam := by unfold sOf; positivity
  have hu : uOf lam = 1 / (1 + lam) := by
    have : (1 + lam) ≠ 0 := by positivity
    unfold uOf sOf
    field_simp
    ring
  have ht : uOf lam / (2 * d) = 1 / ((1 + lam) * (2 * d)) := by rw [hu, div_div]
  have h0 : (instrLaw d lam).real {none} = sOf lam := by
    have e : instrLaw d lam {none} = ENNReal.ofReal (sOf lam) := by
      unfold instrLaw sOf
      simp only [Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
        Measure.dirac_apply' _ (hsing _)]
      simp
    rw [measureReal_def, e, ENNReal.toReal_ofReal hs]
  have h1 : ∀ p : Fin d × Bool, (instrLaw d lam).real {some p} = uOf lam / (2 * d) := by
    intro p
    have e : instrLaw d lam {some p} = ENNReal.ofReal (1 / ((1 + lam) * (2 * d))) := by
      unfold instrLaw
      simp only [Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
        Measure.dirac_apply' _ (hsing _)]
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hq
        simp [hq]
      · simp
    rw [measureReal_def, e, ht, ENNReal.toReal_ofReal (by positivity)]
  have hm : Measurable fun q : Instr d × (ℕ → Instr d) => consSeq q.1 q.2 := measurable_consSeq
  have hmap : ((instrLaw d lam).prod (stackLaw d lam)).map (fun q => consSeq q.1 q.2)
      = stackLaw d lam := map_consSeq (instrLaw d lam)
  have e : stackLaw d lam S
      = ∑ x : Instr d, stackLaw d lam (consSeq x ⁻¹' S) * instrLaw d lam {x} := by
    conv_lhs => rw [← hmap]
    rw [Measure.map_apply hm hS, Measure.prod_apply (hm hS), lintegral_fintype]
    rfl
  rw [measureReal_def, e,
    ENNReal.toReal_sum fun x _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _),
    Fintype.sum_option]
  simp only [ENNReal.toReal_mul, ← measureReal_def, h0, h1, mul_comm]

theorem GapStackStep_holds : GapStackStep := by
  intro hJ hC d lam hd hlam c B hB
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (stackLaw d lam) := by unfold stackLaw; infer_instance
  have hlam1 : (1 + lam) ≠ 0 := by positivity
  have hu : 0 < uOf lam := by
    unfold uOf sOf
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  have hsu : sOf lam = 1 - uOf lam := by unfold uOf; ring
  set J : Set (ℕ → Instr d) → Set (ℕ → Instr d) := fun B => {a | stackJumps a ∈ B} with hJdef
  set M : ℕ → Set (ℕ → Instr d) → Set (ℕ → Instr d) :=
    fun c B => {a | stackJumps a ∈ B ∧ stackAfter a c ≠ none} with hMdef
  have hJm : ∀ B : Set (ℕ → Instr d), MeasurableSet B → MeasurableSet (J B) := fun B hB =>
    measurable_stackJumps hB
  have hMm : ∀ c (B : Set (ℕ → Instr d)), MeasurableSet B → MeasurableSet (M c B) :=
    fun c B hB => (hJm B hB).inter ((measurable_stackAfter c
      (show MeasurableSet ({none} : Set (Instr d)) from trivial)).compl)
  have hBp : ∀ (p : Fin d × Bool) (B : Set (ℕ → Instr d)), MeasurableSet B →
      MeasurableSet (consSeq (some p) ⁻¹' B) := fun p B hB =>
    (measurable_consSeq.comp (measurable_const.prodMk measurable_id)) hB
  have hinf := hJ d lam hd hlam
  have hJ0 : ∀ B, (stackLaw d lam).real (consSeq none ⁻¹' J B) = (stackLaw d lam).real (J B) := by
    intro B
    refine measureReal_congr (Filter.eventuallyEqSet_iff.2 (hinf.mono fun w hw => ?_))
    simp only [hJdef, Set.mem_preimage, Set.mem_ofPred_eq, (hC d w hw).1.1]
  have hJ1 : ∀ p B, (stackLaw d lam).real (consSeq (some p) ⁻¹' J B)
      = (stackLaw d lam).real (J (consSeq (some p) ⁻¹' B)) := by
    intro p B
    refine measureReal_congr (Filter.eventuallyEqSet_iff.2 (hinf.mono fun w hw => ?_))
    simp only [hJdef, Set.mem_preimage, Set.mem_ofPred_eq, ((hC d w hw).2 p).1]
  have hsum : ∀ B, MeasurableSet B →
      ∑ p : Fin d × Bool, uOf lam / (2 * d)
          * (stackLaw d lam).real (J (consSeq (some p) ⁻¹' B))
        = uOf lam * (stackLaw d lam).real (J B) := by
    intro B hB
    have h := first_step lam hd hlam (J B) (hJm B hB)
    simp only [hJ0, hJ1] at h
    rw [hsu] at h
    linear_combination -h
  have key : ∀ c B, MeasurableSet B →
      (stackLaw d lam).real (M c B) = uOf lam * (stackLaw d lam).real (J B) := by
    intro c
    induction c with
    | zero =>
      intro B hB
      have h0 : (stackLaw d lam).real (consSeq none ⁻¹' M 0 B) = 0 := by
        have e : (consSeq none ⁻¹' M 0 B) =ᵐ[stackLaw d lam] (∅ : Set (ℕ → Instr d)) := by
          refine Filter.eventuallyEqSet_iff.2 (hinf.mono fun w hw => ?_)
          simp only [hMdef, Set.mem_preimage, Set.mem_ofPred_eq, (hC d w hw).1.2.1, ne_eq,
            not_true_eq_false, and_false, Set.mem_empty_iff_false]
        rw [measureReal_congr e, measureReal_empty]
      have h1 : ∀ p, (stackLaw d lam).real (consSeq (some p) ⁻¹' M 0 B)
          = (stackLaw d lam).real (J (consSeq (some p) ⁻¹' B)) := by
        intro p
        refine measureReal_congr (Filter.eventuallyEqSet_iff.2 (hinf.mono fun w hw => ?_))
        simp only [hMdef, hJdef, Set.mem_preimage, Set.mem_ofPred_eq, ((hC d w hw).2 p).1,
          ((hC d w hw).2 p).2.1, ne_eq, reduceCtorEq, not_false_eq_true, and_true]
      rw [first_step lam hd hlam _ (hMm 0 B hB), h0, mul_zero, zero_add]
      simp only [h1]
      exact hsum B hB
    | succ c ih =>
      intro B hB
      have h0 : (stackLaw d lam).real (consSeq none ⁻¹' M (c + 1) B)
          = (stackLaw d lam).real (M (c + 1) B) := by
        refine measureReal_congr (Filter.eventuallyEqSet_iff.2 (hinf.mono fun w hw => ?_))
        simp only [hMdef, Set.mem_preimage, Set.mem_ofPred_eq, (hC d w hw).1.1,
          (hC d w hw).1.2.2]
      have h1 : ∀ p, (stackLaw d lam).real (consSeq (some p) ⁻¹' M (c + 1) B)
          = (stackLaw d lam).real (M c (consSeq (some p) ⁻¹' B)) := by
        intro p
        refine measureReal_congr (Filter.eventuallyEqSet_iff.2 (hinf.mono fun w hw => ?_))
        simp only [hMdef, Set.mem_preimage, Set.mem_ofPred_eq, ((hC d w hw).2 p).1,
          ((hC d w hw).2 p).2.2]
      have h := first_step lam hd hlam _ (hMm (c + 1) B hB)
      simp only [h0, h1, ih _ (hBp _ B hB)] at h
      have e : ∑ p : Fin d × Bool, uOf lam / (2 * d)
            * (uOf lam * (stackLaw d lam).real (J (consSeq (some p) ⁻¹' B)))
          = uOf lam * (uOf lam * (stackLaw d lam).real (J B)) := by
        rw [← hsum B hB, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
      rw [e, hsu] at h
      refine mul_left_cancel₀ hu.ne' ?_
      linear_combination h
  change stackLaw d lam (M c B) = ENNReal.ofReal (uOf lam) * stackLaw d lam (J B)
  rw [← ofReal_measureReal, ← ofReal_measureReal, key c B hB, ENNReal.ofReal_mul hu.le]

theorem GapPiece_holds : GapPiece :=
  gap_of_parts StackJumpsPiece_holds StackConsPiece_holds GapStackStep_holds

end ArwThreshold
