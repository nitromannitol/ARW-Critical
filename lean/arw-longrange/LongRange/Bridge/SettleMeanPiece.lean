/-
`SettleMeanPiece` (line 93 of the text): the final state of the random stacks has the law given
by the stabilization of the network. The probability of `{settled ∈ A}`, as a function of the
starting state, is harmonic: the first instruction at an active site is independent of the rest
of the stacks. It has the right values on stable states, and these two facts determine it.
-/
import LongRange.StageBBridgeParts
import ArwDensity.FirstStep

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB

theorem SettleMeanPiece_holds : SettleMeanPiece := by
  intro hsink hset hmeas V _ _ N hN hlt W A η
  have := fun i => isProbabilityMeasure_moveLaw hN i
  have : IsProbabilityMeasure (moveMeasure N) := by
    unfold moveMeasure
    infer_instance
  set H : Conf V → ℝ := fun ζ => (moveMeasure N).real {s | settled W s ζ ∈ A} with hH
  have harm : HarmonicOn N W H := by
    intro ζ z hz ha
    have hae : H ζ = (moveMeasure N).real
        {s | shiftAt z s ∈ (fun m => {t | settled W t (move z m ζ) ∈ A}) (s z 0)} := by
      refine measureReal_congr ?_
      filter_upwards [hsink V N hN hlt] with s hs
      refine propext ?_
      rw [(hset V W s ζ).2.2.2 z hz ha fun x _ => hs x (Finset.mem_univ x)]
    rw [(moveLawSpec_holds V N hN z).2 H ζ, hae,
      firstStep_holds V N hN z _ fun m => hmeas hset V W (move z m ζ) A]
  have hstab : ∀ ζ, StableOn W ζ → H ζ = A.indicator (fun _ => 1) ζ := by
    intro ζ hζ
    have h : ∀ s : MStacks V, settled W s ζ = ζ := fun s => (hset V W s ζ).2.2.1 hζ
    simp only [hH, h]
    by_cases hA : ζ ∈ A <;> simp [hA]
  exact congrFun (eq_stab_of_harmonic hN harm hstab) η

end StageB
end ArwLongrange
