/-
`SinkOftenPiece` (line 93 of the text): where every row of a finite network loses mass, every
site jumps to the sink infinitely often.
-/
import LongRange.StageBBridgeParts
import LongRange.Forest.LinkPiece

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace StageB

theorem SinkOftenPiece_holds : SinkOftenPiece := by
  intro V _ _ N hN hlt
  have : ∀ i, IsProbabilityMeasure (moveLaw N i) := fun i => (moveLawSpec_holds V N hN i).1
  have h : ∀ x : V, ∀ᵐ s ∂moveMeasure N, {j : ℕ | s x j = some none}.Infinite := by
    intro x
    have hpos : moveLaw N x {some none} ≠ 0 := by
      rw [moveLaw_apply]
      exact (ENNReal.ofReal_pos.2
        (mul_pos (sub_pos.2 (sleepProb_lt_one hN x)) (sub_pos.2 (hlt x)))).ne'
    have h1 : ∀ᵐ w ∂Measure.infinitePi fun _ : ℕ => moveLaw N x,
        {j : ℕ | w j = some none}.Infinite := by
      have h2 : ∀ᵐ w ∂Measure.infinitePi fun _ : ℕ => moveLaw N x,
          ∀ n : ℕ, ∃ j ∈ Set.Ioi n, w j ∈ ({some none} : Set (Move V)) :=
        ae_all_iff.2 fun n => Forest.hit_often (moveLaw N x) (measurableSet_singleton _) hpos
          (Set.Ioi_infinite n)
      filter_upwards [h2] with w hw
      refine Set.infinite_of_forall_exists_gt fun n => ?_
      obtain ⟨j, hj, e⟩ := hw n
      exact ⟨j, e, hj⟩
    have hmp : MeasurePreserving (fun s : MStacks V => s x) (moveMeasure N)
        (Measure.infinitePi fun _ : ℕ => moveLaw N x) :=
      measurePreserving_eval_infinitePi
        (fun i : V => Measure.infinitePi fun _ : ℕ => moveLaw N i) x
    rw [← hmp.map_eq] at h1
    exact ae_of_ae_map hmp.measurable.aemeasurable h1
  filter_upwards [ae_all_iff.2 h] with s hs x _
  exact hs x

end StageB
end ArwLongrange
