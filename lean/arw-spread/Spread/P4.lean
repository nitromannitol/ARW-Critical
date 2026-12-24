/-
Translating the numbers of particles, the instructions and the domain translates the number of
jumps, and translating the sites preserves the law (`spread.tex`, l.52).
-/
import Spread.Pieces
import ArwDensity.StackProb
import ArwPoint.ShiftInv

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped NNReal ENNReal Classical

namespace ArwSpread

variable {d : ℕ}

private lemma shift_preserving {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (z : Site d) :
    MeasurePreserving (fun w : Site d → α => fun y => w (y + z))
      (Measure.infinitePi fun _ => μ) (Measure.infinitePi fun _ => μ) := by
  refine ⟨Measurable.of_eval fun y => measurable_pi_apply (y + z), ?_⟩
  have h := Measure.infinitePi_map_piCongrLeft (μ := fun _ : Site d => μ) (Equiv.subRight z)
  have e : (MeasurableEquiv.piCongrLeft (fun _ : Site d => α) (Equiv.subRight z) :
        (Site d → α) → Site d → α) = fun w y => w (y + z) := by
    funext w y
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Site d => α)
      (Equiv.subRight z) w (y + z)
    simpa using this
  rw [e] at h
  exact h

theorem ShiftCov_holds : ShiftCov := by
  refine ⟨fun d V ω z x => ?_, fun d lam p z hd hlam => ?_⟩
  · have hV : ArwDensity.shift d (-z) V = V.image fun y => y - z := by
      ext w
      simp [ArwDensity.shift, Finset.mem_map_equiv, sub_eq_add_neg]
    have ho : odoV d (ArwDensity.shift d (-z) V) (shiftStacks z ω) x = odoV d V ω (x + z) := by
      rw [hV]
      exact odoV_image z V ω.1 ω.2 x
    unfold jumpsV
    rw [ho]
    rfl
  · have := isProbabilityMeasure_instrLaw d lam hd hlam
    have : NeZero d := ⟨by omega⟩
    have : IsProbabilityMeasure (instrMeasure d lam) := by
      unfold instrMeasure
      infer_instance
    exact (shift_preserving (poissonMeasure p) z).prod (ShiftInv_holds d lam hlam z).1

end ArwSpread
