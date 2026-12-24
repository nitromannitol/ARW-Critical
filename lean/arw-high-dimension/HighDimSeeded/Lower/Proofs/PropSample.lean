/-
The first instruction and retention at `y` are independent of an event which does not read them.
-/
import HighDimSeeded.Lower.Cuts.Propag
import HighDimSeeded.Proofs.Shared.Counts
import ArwPoint.CapStab

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

theorem PropSampleStmt_holds : PropSampleStmt := by
  intro d n lam r p hd hlam hr hp y e A hA hinv
  have : IsProbabilityMeasure (instrLaw d lam) := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (coin r) := by
    have e : coin01 r = coin r := by simp [coin01, min_eq_left hr.2, max_eq_right hr.1]
    exact e ▸ inferInstance
  set μa := Measure.infinitePi fun _ : Torus d n => coin r with hμa
  set μI := Measure.infinitePi fun _ : Torus d n => Measure.infinitePi fun _ : ℕ => instrLaw d lam
    with hμI
  set μR := Measure.infinitePi fun _ : Torus d n => Measure.infinitePi fun _ : ℕ => coin01 p
    with hμR
  have hμ : lawT d n lam r p = (μa.prod μI).prod μR := rfl
  set B : Set (KEnvV (Torus d n) d) := {κ | κ.1.2 y 0 = some e} with hBdef
  have hBm : Measurable fun κ : KEnvV (Torus d n) d => κ.1.2 y 0 :=
    (measurable_pi_apply 0).comp ((measurable_pi_apply y).comp
      (measurable_snd.comp measurable_fst))
  have hB : MeasurableSet B := hBm (MeasurableSet.of_discrete (s := {some e}))
  have hAB := hA.inter hB
  -- the retention
  have hR : lawT d n lam r p (A ∩ {κ | κ.1.2 y 0 = some e ∧ κ.2 y 0 = true})
      = ENNReal.ofReal p * lawT d n lam r p (A ∩ B) := by
    have hcoin : coin01 p {true} = ENNReal.ofReal p := by
      simp [coin01, coin, min_eq_left hp.2, max_eq_right hp.1]
    have hCm : Measurable fun κ : KEnvV (Torus d n) d => κ.2 y 0 :=
      (measurable_pi_apply 0).comp ((measurable_pi_apply y).comp measurable_snd)
    have hC : MeasurableSet {κ : KEnvV (Torus d n) d | κ.2 y 0 = true} :=
      hCm (measurableSet_singleton true)
    rw [show A ∩ {κ | κ.1.2 y 0 = some e ∧ κ.2 y 0 = true} = A ∩ B ∩ {κ | κ.2 y 0 = true} from
      (Set.inter_assoc _ _ _).symm, hμ, Measure.prod_apply (hAB.inter hC), Measure.prod_apply hAB,
      ← lintegral_const_mul _ (measurable_measure_prodMk_left hAB)]
    refine lintegral_congr fun x => ?_
    rw [← hcoin]
    refine Counts.indep_entry (coin01 p) y 0 (Prod.mk x ⁻¹' (A ∩ B))
      (measurable_prodMk_left hAB) (fun g b => ?_) {true} (measurableSet_singleton _)
    have h := hinv (x, g) (x.2 y 0) b
    simp only [propSet, Function.update_eq_self, Prod.mk.eta] at h
    exact and_congr h Iff.rfl
  -- the instruction
  have hI : lawT d n lam r p (A ∩ B) = instrLaw d lam {some e} * lawT d n lam r p A := by
    rw [hμ, Measure.prod_apply_symm hAB, Measure.prod_apply_symm hA,
      ← lintegral_const_mul _ (measurable_measure_prodMk_right hA)]
    refine lintegral_congr fun g => ?_
    have hA' := measurable_prodMk_right (y := g) hA
    have hAB' := measurable_prodMk_right (y := g) hAB
    rw [Measure.prod_apply hAB', Measure.prod_apply hA',
      ← lintegral_const_mul _ (measurable_measure_prodMk_left hA')]
    refine lintegral_congr fun a => ?_
    refine Counts.indep_entry (instrLaw d lam) y 0 (Prod.mk a ⁻¹' ((fun x => (x, g)) ⁻¹' A))
      (measurable_prodMk_left hA') (fun I b => ?_) {some e} (MeasurableSet.of_discrete)
    have h := hinv ((a, I), g) b (g y 0)
    simp only [propSet, Function.update_eq_self] at h
    exact h
  rw [measureReal_def, measureReal_def, hR, hI, ArwPoint.instrLaw_some, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.1, ENNReal.toReal_ofReal (by positivity)]
  have hu : uOf lam = 1 / (1 + lam) := by
    have : (1 : ℝ) + lam ≠ 0 := by positivity
    unfold uOf sOf
    field_simp
    ring
  rw [hu]
  have : (1 : ℝ) + lam ≠ 0 := by positivity
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.PropSampleStmt_holds
