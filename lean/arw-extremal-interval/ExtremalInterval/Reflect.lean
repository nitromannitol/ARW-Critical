/-
Reflecting the interval, and the direction of every instruction, preserves the law of the stacks.
-/
import ExtremalInterval.Pieces
import ArwDensity.StackProb
import LatticeProb.Prob.ErgodicTheorems.ZeroOne

open MeasureTheory

namespace ArwExtremal

open ArwDensity ArwMonotonicity

private lemma measurePreserving_flipI (lam : ℝ) :
    MeasurePreserving flipI (instrLaw 1 lam) (instrLaw 1 lam) := by
  have hm : Measurable flipI := measurable_of_countable _
  refine ⟨hm, Measure.ext fun s _ => ?_⟩
  rw [Measure.map_apply hm MeasurableSet.of_discrete]
  simp only [instrLaw, Measure.add_apply, Measure.smul_apply, Measure.coe_finsetSum,
    Finset.sum_apply, Measure.dirac_apply]
  refine congrArg₂ (· + ·) rfl ?_
  have e : Function.Bijective fun p : Fin 1 × Bool => (p.1, !p.2) :=
    Function.Involutive.bijective fun p => by simp
  exact Fintype.sum_bijective _ e _ _ fun p => rfl

private def mirror (n : ℕ) (x : Site 1) : Site 1 := site ((n : ℤ) - 1 - x 0)

private lemma mirror_injective (n : ℕ) : Function.Injective (mirror n) := fun x y h => by
  have h0 : (n : ℤ) - 1 - x 0 = (n : ℤ) - 1 - y 0 := congrFun h 0
  funext k
  rw [Subsingleton.elim k 0]
  omega

theorem pReflect_holds : pReflect := by
  intro lam hlam n
  have : IsProbabilityMeasure (instrLaw 1 lam) := isProbabilityMeasure_instrLaw 1 lam le_rfl hlam
  have hflip := measurePreserving_flipI lam
  have hstack : MeasurePreserving (fun (s : ℕ → Instr 1) i => flipI (s i))
      (Measure.infinitePi fun _ : ℕ => instrLaw 1 lam)
      (Measure.infinitePi fun _ : ℕ => instrLaw 1 lam) := by
    refine ⟨Measurable.of_eval fun i => hflip.measurable.comp (measurable_pi_apply i), ?_⟩
    rw [Measure.infinitePi_map_pi _ fun _ => hflip.measurable]
    exact congrArg _ (funext fun _ => hflip.map_eq)
  have hall : MeasurePreserving (fun (I : Instrs) x i => flipI (I x i))
      (instrMeasure lam) (instrMeasure lam) := by
    unfold instrMeasure
    refine ⟨Measurable.of_eval fun x => hstack.measurable.comp (measurable_pi_apply x), ?_⟩
    rw [Measure.infinitePi_map_pi (f := fun _ (s : ℕ → Instr 1) i => flipI (s i)) _
      fun _ => hstack.measurable]
    exact congrArg _ (funext fun _ => hstack.map_eq)
  have hsite : MeasurePreserving (LatticeProb.coordShift (X := ℕ → Instr 1) (mirror n))
      (instrMeasure lam) (instrMeasure lam) := by
    unfold instrMeasure
    exact LatticeProb.measurePreserving_coordShift _ (mirror_injective n) fun _ => rfl
  exact hall.comp hsite

end ArwExtremal
