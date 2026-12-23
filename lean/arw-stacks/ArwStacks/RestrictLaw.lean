/-
Forgetting the sites outside a set sends the law to the law of the restricted network.
-/
import ArwStacks.Sampler
import Mathlib.Probability.ProductMeasure

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ArwStacks

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

omit [(i : V) → Fintype (A i)] [∀ (i : V), MeasurableSingletonClass (A i)] in
theorem RestrictLaw_holds : RestrictLaw (V := V) (A := A) := by
  intro net ν hν S
  have := hν.prob
  have hb : Measurable fun (b : Bits V) (i : S) => b i.1 := by fun_prop
  have he : Measurable fun (e : Dirs A) (i : S) => e i.1 := by fun_prop
  have h1 : MeasurePreserving (fun (e : Dirs A) (i : S) => e i.1) net.dirLaw
      (net.restrict S).dirLaw := by
    refine ⟨he, ?_⟩
    have h := Measure.infinitePi_map_restrict
      (μ := fun i => Measure.infinitePi fun _ : ℤ => (net.p i).toMeasure) (I := S)
    exact h.trans (Measure.infinitePi_eq_pi (μ := fun i : S =>
      Measure.infinitePi fun _ : ℤ => (net.p i.1).toMeasure)).symm
  have h2 : MeasurePreserving (fun (b : Bits V) (i : S) => b i.1) ν (restrictBits S ν) := ⟨hb, rfl⟩
  have : IsProbabilityMeasure (restrictBits S ν) := (Measure.isProbabilityMeasure_map_iff hb.aemeasurable).2 hν.prob
  have : IsProbabilityMeasure net.dirLaw := by unfold Net.dirLaw; infer_instance
  exact h1.prod h2

end ArwStacks
