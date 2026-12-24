import Threshold.WJDefs
import Threshold.Measure

/-!
The first instruction at a site is independent of everything which remains.
-/

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwThreshold

variable {d : ℕ}

/-- An event which reads the stacks only has the probability given by the law of the stacks. -/
private lemma law_snd (lam ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    [IsProbabilityMeasure (stacksLaw d lam)] (E : Set (Site d → ℕ → Instr d)) :
    (law d lam ρ).real (Prod.snd ⁻¹' E) = (stacksLaw d lam).real E := by
  have := isProbabilityMeasure_coin hρ
  have h : law d lam ρ
      = (Measure.infinitePi fun _ : Site d => coin ρ).prod (stacksLaw d lam) := rfl
  rw [h, show (Prod.snd ⁻¹' E : Set (Env d)) = Set.univ ×ˢ E from Set.univ_prod.symm,
    measureReal_prod_prod, probReal_univ, one_mul]

theorem WJSplitPiece_holds : WJSplitPiece := by
  intro hFresh d lam hd hlam x i A hA
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (stacksLaw d lam) := by unfold stacksLaw; infer_instance
  have hρ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hsing : MeasurableSet ({i} : Set (Instr d)) := trivial
  set C : Set (Site d → ℕ → Instr d) := {ξ | ξ x 0 = i} with hC
  have hcoord : MeasurePreserving (fun ξ : Site d → ℕ → Instr d => ξ x 0)
      (stacksLaw d lam) (instrLaw d lam) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => instrLaw d lam) 0).comp
      (measurePreserving_eval_infinitePi
        (fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam) x)
  have hCm : MeasurableSet C := hcoord.measurable hsing
  have hCr : (stacksLaw d lam).real C = (instrLaw d lam).real {i} :=
    congrArg ENNReal.toReal (hcoord.measure_preimage hsing.nullMeasurableSet)
  set h : Site d → ℕ := Pi.single x 1 with hh
  have hshift : ∀ ξ : Site d → ℕ → Instr d, (fun y j => ξ y (h y + j)) = shiftAt x ξ := by
    intro ξ
    funext y j
    rcases eq_or_ne y x with rfl | hy
    · simp [hh, shiftAt, add_comm]
    · simp [hh, shiftAt, hy]
  have key := hFresh d lam 0 hd hlam hρ h (Prod.snd ⁻¹' C) A (measurable_snd hCm) hA
    (fun ω ω' _ h' => by
      have := h' x 0 (by simp [hh])
      simp only [hC, Set.mem_preimage, Set.mem_ofPred_eq, this])
  have e : (Prod.snd ⁻¹' C : Set (Env d)) ∩ {ω | (fun y j => ω.2 y (h y + j)) ∈ A}
      = Prod.snd ⁻¹' {ξ | ξ x 0 = i ∧ shiftAt x ξ ∈ A} := by
    ext ω
    simp only [hC, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, hshift]
  unfold Pr at key
  rw [e, law_snd lam 0 hρ, law_snd lam 0 hρ, hCr] at key
  exact key

end ArwThreshold
