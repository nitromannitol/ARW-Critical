/-
The facts about a model which the growth of the odometer uses (l.904-925), for activated random walk
on the woven lists.
-/
import SandpilePoint.Pieces
import ArwPoint.EventMeas
import ArwPoint.T5Cover

open MeasureTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim
open scoped NNReal ENNReal

namespace SandpilePoint

/-- The woven model has a probability law with uniform directions, its jumps and occupation
are measurable and local in the particles. -/
theorem ModelFactsPiece_holds : ModelFactsPiece := by
  intro hfacts hpush d _ _
  have hin : ∀ h : Site d → ℕ, Measurable fun ω : Site d → ℕ → Instr d => (h, ω) :=
    fun _ => measurable_const.prodMk measurable_id
  refine ⟨(hfacts d).1, ⟨(hpush d).1, (hpush d).2⟩, fun Q h x => ?_, fun Q h x => ?_,
    fun Q h h' ω hh x hx => jumps_occ_congr 1 Q hh ω hx⟩
  · have := (measurable_jumps (lam := 1) Q x).comp (hin h)
    exact this
  · refine measurable_to_countable' fun b => ?_
    have e : (fun ω : Site d → ℕ → Instr d => (arwModel d 1).occ Q h ω x) ⁻¹' {b}
        = (fun ω => (h, ω)) ⁻¹' {ω : Stacks d | b = (arwModel d 1).occ Q ω.1 ω.2 x} := by
      ext ω
      exact eq_comm
    change MeasurableSet ((fun ω : Site d → ℕ → Instr d => (arwModel d 1).occ Q h ω x) ⁻¹' {b})
    rw [e]
    have := hin h (measurableSet_occ (lam := 1) Q x b)
    exact this

end SandpilePoint
