/-
A stationary law of the bits stays stationary when the sites outside a set are forgotten.
-/
import ArwStacks.Statements

open MeasureTheory

namespace ArwStacks

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem RestrictStationary_holds : RestrictStationary (V := V) := by
  intro ν hν S
  have := hν.prob
  have hb : Measurable fun (b : Bits V) (i : S) => b i.1 := by fun_prop
  refine ⟨(Measure.isProbabilityMeasure_map_iff hb.aemeasurable).2 hν.prob, fun n => ?_⟩
  set m : V → ℤ := fun i => if h : i ∈ S then n ⟨i, h⟩ else 0 with hm
  have hs : Measurable (shiftBits n : Bits S → Bits S) := by unfold shiftBits; fun_prop
  have hcomm : shiftBits n ∘ (fun (b : Bits V) (i : S) => b i.1)
      = (fun (b : Bits V) (i : S) => b i.1) ∘ shiftBits m := by
    funext b i k
    simp [shiftBits, hm, i.2]
  refine ⟨hs, ?_⟩
  unfold restrictBits
  rw [Measure.map_map hs hb, hcomm, ← Measure.map_map hb (hν.shift m).measurable,
    (hν.shift m).map_eq]

end ArwStacks
