/-
Two sites: with probability at least the chance that the first instruction at the left site is a jump
to the right, one particle visits both sites. So the mean of the first quantity on two sites is below
two.
-/
import ExtremalInterval.Pieces
import ArwDensity.Conservation
import ArwDensity.StackProb

open MeasureTheory
open scoped ENNReal

namespace ArwExtremal

open ArwDensity ArwMonotonicity

/-- If the first instruction at the left site is a jump to the right, one particle there is enough. -/
private lemma Xn_two_le_one {I : Instrs} (hI : I (site 0) 0 = some (0, true)) : Xn 2 I ≤ 1 := by
  set z : Site 1 → ℕ := fun x => if x = site 0 then 1 else 0 with hz
  have h01 : (site 1 : Site 1) ≠ site 0 := fun h => one_ne_zero (congrFun h 0)
  have hmem : (site 0 : Site 1) ∈ cube 1 2 := by simp [cube, site]
  have hnbr : nbr (site 0 : Site 1) (0, true) = site 1 := by
    funext k
    rw [Subsingleton.elim k 0]
    simp [nbr, site]
  have hsum : mass (cube 1 2) z = 1 := by
    simp only [mass, hz, Finset.sum_ite_eq', hmem, ite_true]
  have hsupp : Supported (cube 1 2) z := fun x hx => by
    simp only [hz, ite_eq_right_iff]
    exact fun h => absurd (h ▸ hmem) hx
  have h0 : Visits (cube 1 2) I z (site 0) :=
    ⟨[], legal_nil _ _, by simp [runList, actives, hz]⟩
  have h1 : Visits (cube 1 2) I z (site 1) := by
    refine ⟨[] ++ [site 0], (legal_snoc _ _ _ _).2 ⟨legal_nil _ _, hmem, ?_⟩, ?_⟩
    · simp [runList, actives, hz]
    · simp only [List.nil_append, runList, List.foldl_cons, List.foldl_nil, toppleAt, hI]
      simp [useInstr, hnbr, h01, actives, arrive, hz]
  refine Nat.sInf_le ⟨z, hsupp, hsum, fun x hx => ?_⟩
  have hx0 := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hx 0)
  have hx' : x = site 0 ∨ x = site 1 := by
    rcases (show x 0 = 0 ∨ x 0 = 1 by omega) with h | h
    · exact Or.inl (funext fun k => by rw [Subsingleton.elim k 0]; exact h)
    · exact Or.inr (funext fun k => by rw [Subsingleton.elim k 0]; exact h)
  rcases hx' with rfl | rfl
  exacts [h0, h1]

private lemma instrLaw_right {lam : ℝ} (hlam : 0 < lam) :
    (instrLaw 1 lam).real {some (0, true)} = 1 / (2 * (1 + lam)) := by
  have h : instrLaw 1 lam {some (0, true)} = ENNReal.ofReal (1 / ((1 + lam) * 2)) := by
    simp [instrLaw, Fintype.sum_prod_type]
  rw [measureReal_def, h, ENNReal.toReal_ofReal (by positivity), mul_comm 2]

/-- The mean of the first quantity on two sites is at most `2 - 1 / (2 (1 + lam))`. -/
theorem pTwoSite_holds : pTwoSite := by
  intro hM hG hL lam hlam
  have := isProbabilityMeasure_instrLaw 1 lam le_rfl hlam
  have := (hL lam hlam).1
  have hmp : MeasurePreserving (fun I : Instrs => I (site 0) 0) (instrMeasure lam)
      (instrLaw 1 lam) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => instrLaw 1 lam) 0).comp
      (measurePreserving_eval_infinitePi
        (fun _ : Site 1 => Measure.infinitePi fun _ : ℕ => instrLaw 1 lam) (site 0))
  set E : Set Instrs := (fun I : Instrs => I (site 0) 0) ⁻¹' {some (0, true)} with hE
  have hmE : MeasurableSet E := hmp.measurable MeasurableSpace.measurableSet_top
  have hμE : (instrMeasure lam).real E = 1 / (2 * (1 + lam)) := by
    rw [← instrLaw_right hlam]
    exact congrArg ENNReal.toReal
      (hmp.measure_preimage MeasurableSpace.measurableSet_top.nullMeasurableSet)
  have hle : ∀ I, (Xn 2 I : ℝ) ≤ 2 - E.indicator 1 I := by
    intro I
    by_cases h : I ∈ E
    · have : (Xn 2 I : ℝ) ≤ 1 := by exact_mod_cast Xn_two_le_one h
      rw [Set.indicator_of_mem h, Pi.one_apply]
      linarith
    · have : (Xn 2 I : ℝ) ≤ 2 := by exact_mod_cast (hG.1 2 I)
      rw [Set.indicator_of_notMem h]
      linarith
  have hi1 : Integrable (E.indicator (1 : Instrs → ℝ)) (instrMeasure lam) :=
    (integrable_const 1).indicator hmE
  have hi : Integrable (fun I => (Xn 2 I : ℝ)) (instrMeasure lam) := by
    refine Integrable.of_bound
      (measurable_from_nat.comp (hM 2).1).aestronglyMeasurable 2 (Filter.Eventually.of_forall
        fun I => ?_)
    rw [Real.norm_natCast]
    exact_mod_cast (hG.1 2 I)
  calc ∫ I, (Xn 2 I : ℝ) ∂instrMeasure lam
      ≤ ∫ I, (2 - E.indicator 1 I) ∂instrMeasure lam :=
        integral_mono hi ((integrable_const 2).sub hi1) hle
    _ = 2 - 1 / (2 * (1 + lam)) := by
        rw [integral_sub (integrable_const 2) hi1, integral_indicator_one hmE, hμE,
          integral_const, probReal_univ, one_smul]

end ArwExtremal
