import StoredChips.Network
import ArwStacks.ShiftsPreserve
import ArwStacks.Sampler

/-
Taken from `lean/arw-stacks/ArwStacks/ShiftsPreserve.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
The product law is invariant under deterministic shifts, and under the shift by `z` arrivals.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open ArwStacks

namespace HeightStacks

universe u v

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A) (ν : Measure (Bits Ht V))

/-- `ShiftsPreserve`. -/
theorem ShiftsPreserve_holds : ShiftsPreserve net ν := by
  intro hν
  have : IsProbabilityMeasure ν := hν.prob
  have : IsProbabilityMeasure net.dirLaw := by unfold Net.dirLaw; infer_instance
  refine ⟨fun m n => (Shifts.preserving_dshift net m).prod (hν.shift n), fun z => ?_⟩
  -- the letters are shifted by an amount which depends on the bits
  have hdL : Measurable fun b : Bits Ht V => dL b z := by
    have hdep : ∀ w : V → ℤ, Measurable fun b : Bits Ht V => dep b w := by
      intro w
      refine measurable_pi_iff.2 fun i => ?_
      have h1 : Measurable fun b : Bits Ht V => b i (w i) :=
        (measurable_pi_apply _).comp ((comap_measurable Seq.val).comp (measurable_pi_apply _))
      change Measurable fun b : Bits Ht V => w i - (hgt (b i (w i)) : ℤ)
      exact (measurable_of_finite fun c : Ht => w i - (hgt c : ℤ)).comp h1
    exact measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp (hdep z)).sub
      ((measurable_pi_apply i).comp (hdep 0))
  have hg : Measurable (Function.uncurry fun (b : Bits Ht V) (e : Dirs A) =>
      Shifts.dshift (dL b z) e) := by
    have h1 : Measurable fun p : (V → ℤ) × Dirs A => Shifts.dshift p.1 p.2 :=
      measurable_from_prod_countable_right fun m => (Shifts.preserving_dshift net m).measurable
    exact h1.comp ((hdL.comp measurable_fst).prodMk measurable_snd)
  have h := MeasurePreserving.skew_product (μc := net.dirLaw) (μd := net.dirLaw) (hν.shift z) hg
    (Filter.Eventually.of_forall fun b => (Shifts.preserving_dshift net (dL b z)).map_eq)
  have hsw1 : MeasurePreserving Prod.swap (net.law ν) (ν.prod net.dirLaw) :=
    Measure.measurePreserving_swap
  have hsw2 : MeasurePreserving Prod.swap (ν.prod net.dirLaw) (net.law ν) :=
    Measure.measurePreserving_swap
  exact hsw2.comp (h.comp hsw1)

end HeightStacks
