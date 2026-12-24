/-
What the growth argument uses of the walk as a model, in every dimension `d ≥ 1`: the law of the
stacks is a probability measure, the arrows read from it are the free arrows, the numbers of jumps
and the occupation are measurable and see only the particles inside the set which is stabilized.
-/
import HighDim.Ident.Pieces
import ArwDensity.StackProb
import ArwPoint.ArrowPush
import ArwPoint.EventMeas
import ArwPoint.StabCongr

open MeasureTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim
open scoped NNReal ENNReal Classical

namespace SpreadLine

theorem walkModelFacts (d : ℕ) [NeZero d] (lam : ℝ) (hlam : 0 < lam) :
    ModelFacts (arwModel d lam) := by
  have hin : ∀ h : Site d → ℕ, Measurable fun ω : Site d → ℕ → Instr d => (h, ω) :=
    fun _ => measurable_const.prodMk measurable_id
  have hprob : IsProbabilityMeasure (instrMeasure d lam) := by
    have := isProbabilityMeasure_instrLaw d lam (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)) hlam
    unfold instrMeasure
    infer_instance
  have hpush := ArrowPush_holds d lam hlam
  refine ⟨hprob, ⟨hpush.1, hpush.2⟩, fun Q h x => ?_, fun Q h x => ?_,
    fun Q h h' ω hh x _ => ⟨jumps_congr_on lam Q h h' ω ω (fun y hy => ⟨hh y hy, rfl⟩) x,
      occ_congr_on lam Q h h' ω ω (fun y hy => ⟨hh y hy, rfl⟩) x⟩⟩
  · have := (measurable_jumps (lam := lam) Q x).comp (hin h)
    exact this
  · refine measurable_to_countable' fun b => ?_
    have e : (fun ω : Site d → ℕ → Instr d => (arwModel d lam).occ Q h ω x) ⁻¹' {b}
        = (fun ω => (h, ω)) ⁻¹' {ω : Stacks d | b = (arwModel d lam).occ Q ω.1 ω.2 x} := by
      ext ω
      exact eq_comm
    change MeasurableSet ((fun ω : Site d → ℕ → Instr d => (arwModel d lam).occ Q h ω x) ⁻¹' {b})
    rw [e]
    exact (measurableSet_occ (lam := lam) Q x b).preimage (hin h)

end SpreadLine
