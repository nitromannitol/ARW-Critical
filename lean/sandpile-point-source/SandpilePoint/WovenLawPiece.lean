/-
`WovenLawPiece`: the woven lists have a probability law, their directions are independent and
uniform, and the law does not change under a translation.

The translation of independent sequences follows `translate_measurePreserving` of
arw-point-source, `ArwPoint/ShiftInv.lean`, and the proof that the law of a direction is a
probability is copied from `ArwPoint/ArrowPush.lean` (commit ad3ed2e); both are private there.
-/
import SandpilePoint.Pieces

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim
open scoped Topology NNReal ENNReal Classical

namespace SandpilePoint

variable {d : ℕ}

private lemma probability_direction [NeZero d] : IsProbabilityMeasure (arrowLaw d) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  refine ⟨?_⟩
  unfold arrowLaw
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  congr 1
  push_cast
  field_simp

/-- A woven list has a jump at every index `3 m + 1`. -/
private lemma infinitely_many_jumps (a : Site d → ℕ → Fin d × Bool) (y : Site d) :
    {j | woven a y j ≠ none}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => 3 * m + 1)
    (fun m n e => by simpa using e) fun m => ?_
  change woven a y (3 * m + 1) ≠ none
  have h : (3 * m + 1) % 3 ≠ 0 := by omega
  simp [woven, weave, weaveSite]

/-- The directions of activated random walk, on instruction lists. -/
private noncomputable abbrev readArrows (d : ℕ) [NeZero d] :
    (Site d → ℕ → Instr d) → Site d → ℕ → Fin d × Bool :=
  (arwModel d 1).arrow

/-- Translating the sites does not change the law of the directions. -/
private lemma translate_directions [NeZero d] (z : Site d) :
    MeasurePreserving (fun a : Site d → ℕ → Fin d × Bool => fun y => a (y + z))
      (arrowMeasure d) (arrowMeasure d) := by
  have := probability_direction (d := d)
  have hm : Measurable (fun a : Site d → ℕ → Fin d × Bool => fun y => a (y + z)) :=
    Measurable.of_eval fun y => measurable_pi_apply (y + z)
  refine ⟨hm, ?_⟩
  have h := Measure.infinitePi_map_piCongrLeft
    (μ := fun _ : Site d => Measure.infinitePi fun _ : ℕ => arrowLaw d) (Equiv.subRight z)
  have e : (MeasurableEquiv.piCongrLeft (fun _ : Site d => ℕ → Fin d × Bool) (Equiv.subRight z) :
        (Site d → ℕ → Fin d × Bool) → Site d → ℕ → Fin d × Bool)
      = fun a y => a (y + z) := by
    funext a y
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Site d => ℕ → Fin d × Bool)
      (Equiv.subRight z) a (y + z)
    simpa using this
  unfold arrowMeasure
  rw [e] at h
  exact h

theorem WovenLawPiece_holds : WovenLawPiece := by
  intro WP AP WM
  have dirs : ∀ (d : ℕ) [NeZero d] (a : Site d → ℕ → Fin d × Bool),
      readArrows d (woven a) = a := by
    intro d _ a
    obtain ⟨-, harr, -, -⟩ := WP d 1 one_pos
    funext y k
    exact harr (fun _ => false) a y k
  have prob : ∀ (d : ℕ) [NeZero d], IsProbabilityMeasure (arrowMeasure d) := by
    intro d _
    have := probability_direction (d := d)
    unfold arrowMeasure
    infer_instance
  refine ⟨fun d _ => ?_, fun d _ => ?_, fun d _ z => ?_⟩
  · obtain ⟨hw, hmap⟩ := WM d
    have harrm : Measurable (readArrows d) := (AP d 1 one_pos).1
    have := prob d
    refine ⟨?_, ?_⟩
    · rw [← hmap]
      exact ⟨by rw [Measure.map_apply hw MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hS : MeasurableSet
        {ins : Site d → ℕ → Instr d | woven (readArrows d ins) = ins} := by
      have e : {ins : Site d → ℕ → Instr d | woven (readArrows d ins) = ins}
          = ⋂ y, ⋂ j, {ins | woven (readArrows d ins) y j = ins y j} := by
        ext ins
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun h y j => congrFun (congrFun h y) j, fun h => funext fun y => funext (h y)⟩
      rw [e]
      refine MeasurableSet.iInter fun y => MeasurableSet.iInter fun j => ?_
      exact measurableSet_eq_fun
        ((measurable_pi_apply j).comp ((measurable_pi_apply y).comp (hw.comp harrm)))
        ((measurable_pi_apply j).comp (measurable_pi_apply y))
    have hae : ∀ᵐ ins ∂wovenMeasure d, woven (readArrows d ins) = ins := by
      rw [← hmap, ae_map_iff hw.aemeasurable hS]
      exact Eventually.of_forall fun a => by rw [dirs d a]
    filter_upwards [hae] with ins h
    refine ⟨h, fun y => ?_⟩
    rw [← h]
    exact infinitely_many_jumps _ y
  · obtain ⟨hw, hmap⟩ := WM d
    have harrm : Measurable (readArrows d) := (AP d 1 one_pos).1
    refine ⟨harrm, ?_⟩
    change (wovenMeasure d).map (readArrows d) = arrowMeasure d
    have e : readArrows d ∘ woven = id := funext fun a => dirs d a
    rw [← hmap, Measure.map_map harrm hw, e, Measure.map_id]
  · obtain ⟨hw, hmap⟩ := WM d
    have ht := translate_directions (d := d) z
    have hT : Measurable (fun ins : Site d → ℕ → Instr d => fun y => ins (y + z)) :=
      Measurable.of_eval fun y => measurable_pi_apply (y + z)
    have e : (fun ins : Site d → ℕ → Instr d => fun y => ins (y + z)) ∘ woven
        = woven ∘ fun a : Site d → ℕ → Fin d × Bool => fun y => a (y + z) := rfl
    refine ⟨hT, ?_⟩
    rw [← hmap, Measure.map_map hT hw, e, ← Measure.map_map hw ht.measurable, ht.map_eq]

end SandpilePoint
