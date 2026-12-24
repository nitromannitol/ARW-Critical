import StoredChips.Network

/-
Taken from `lean/arw-stacks/ArwStacks/RestrictStationary.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
A stationary law of the bits stays stationary when the sites outside a set are forgotten.
-/

open MeasureTheory

open ArwStacks

namespace HeightStacks

universe u

variable {Ht : Type} [Alphabet Ht] [MeasurableSpace Ht] {V : Type u} [Fintype V] [DecidableEq V]

theorem RestrictStationary_holds : RestrictStationary Ht V := by
  intro ν hν S
  have := hν.prob
  have hb : Measurable fun (b : Bits Ht V) (i : S) => b i.1 := by fun_prop
  refine ⟨(Measure.isProbabilityMeasure_map_iff hb.aemeasurable).2 hν.prob, fun n => ?_⟩
  set m : V → ℤ := fun i => if h : i ∈ S then n ⟨i, h⟩ else 0 with hm
  have hs : Measurable (shiftBits n : Bits Ht S → Bits Ht S) := Measurable.of_eval fun i =>
    (measurable_comap_iff.2 (Measurable.of_eval fun k =>
      (measurable_pi_apply (n i + k)).comp (comap_measurable Seq.val))).comp (measurable_pi_apply i)
  have hcomm : shiftBits n ∘ (fun (b : Bits Ht V) (i : S) => b i.1)
      = (fun (b : Bits Ht V) (i : S) => b i.1) ∘ shiftBits m := by
    funext b i
    show (b i.1).move (n i) = (b i.1).move (m i.1)
    rw [show m i.1 = n i by simp [hm, i.2]]
  refine ⟨hs, ?_⟩
  unfold restrictBits
  rw [Measure.map_map hs hb, hcomm, ← Measure.map_map hb (hν.shift m).measurable,
    (hν.shift m).map_eq]

end HeightStacks
