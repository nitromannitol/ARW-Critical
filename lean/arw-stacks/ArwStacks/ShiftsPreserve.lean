/-
The product law is invariant under deterministic shifts, and under the shift by `z` arrivals.
-/
import ArwStacks.Sampler

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ArwStacks

universe u v

namespace Shifts

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

/-- A product of copies of one law is invariant under translation of the index. -/
lemma shift_iid {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (n : ℤ) :
    Measure.map (fun (x : ℤ → X) k => x (n + k)) (Measure.infinitePi fun _ : ℤ => μ)
      = Measure.infinitePi fun _ : ℤ => μ := by
  have h := Measure.infinitePi_map_piCongrLeft (X := fun _ : ℤ => X) (fun _ : ℤ => μ)
    (Equiv.addLeft n).symm
  have e : (MeasurableEquiv.piCongrLeft (fun _ : ℤ => X) (Equiv.addLeft n).symm :
      (ℤ → X) → (ℤ → X)) = fun x k => x (n + k) := by
    funext x k
    have h1 := MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : ℤ => X) (Equiv.addLeft n).symm x (n + k)
    have h2 : (Equiv.addLeft n).symm (n + k) = k := by
      rw [Equiv.symm_apply_eq]
      rfl
    rwa [h2] at h1
  rwa [e] at h

/-- The letters shifted by `m`. -/
def dshift (m : V → ℤ) (e : Dirs A) : Dirs A := fun i k => e i (m i + k)

omit [Fintype V] [DecidableEq V] [(i : V) → Fintype (A i)]
  [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma preserving_dshift (m : V → ℤ) : MeasurePreserving (dshift (A := A) m) net.dirLaw net.dirLaw := by
  have h1 : ∀ i, Measurable fun (x : ℤ → A i) k => x (m i + k) := fun i =>
    measurable_pi_iff.2 fun k => measurable_pi_apply _
  refine ⟨measurable_pi_iff.2 fun i => (h1 i).comp (measurable_pi_apply i), ?_⟩
  unfold Net.dirLaw
  have h := Measure.infinitePi_map_pi
    (μ := fun i : V => Measure.infinitePi fun _ : ℤ => (net.p i).toMeasure)
    (f := fun i (x : ℤ → A i) k => x (m i + k)) h1
  exact h.trans (congrArg _ (funext fun i => shift_iid _ _))

end Shifts

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A) (ν : Measure (Bits V))

/-- `ShiftsPreserve`. -/
theorem ShiftsPreserve_holds : ShiftsPreserve net ν := by
  intro hν
  have : IsProbabilityMeasure ν := hν.prob
  have : IsProbabilityMeasure net.dirLaw := by unfold Net.dirLaw; infer_instance
  refine ⟨fun m n => (Shifts.preserving_dshift net m).prod (hν.shift n), fun z => ?_⟩
  -- the letters are shifted by an amount which depends on the bits
  have hdL : Measurable fun b : Bits V => dL b z := by
    have hdep : ∀ w : V → ℤ, Measurable fun b : Bits V => dep b w := by
      intro w
      refine measurable_pi_iff.2 fun i => ?_
      have h1 : Measurable fun b : Bits V => b i (w i) :=
        (measurable_pi_apply _).comp (measurable_pi_apply _)
      change Measurable fun b : Bits V => w i - if b i (w i) then 1 else 0
      exact (measurable_of_finite fun c : Bool => w i - if c then (1 : ℤ) else 0).comp h1
    exact measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp (hdep z)).sub
      ((measurable_pi_apply i).comp (hdep 0))
  have hg : Measurable (Function.uncurry fun (b : Bits V) (e : Dirs A) =>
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

end ArwStacks
