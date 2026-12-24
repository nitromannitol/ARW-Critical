/-
The nested cubes (lines 169-175): the splice of two independent samples of the open boxes, the
coarse steps and the coins, and the independence which it gives.
-/
import LongRange.StageBSeed
import LongRange.Forest.MarkovSplice

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Cube

variable {d : ℕ}

/-! ## Splicing two independent samples -/

/-- Coordinatewise maps of two independent samples of a product law. -/
lemma measurePreserving_zip {ι X : Type*} [MeasurableSpace X] (ν : ι → Measure X)
    [∀ i, IsProbabilityMeasure (ν i)] (f : ι → X × X → X)
    (hf : ∀ i, MeasurePreserving (f i) ((ν i).prod (ν i)) (ν i)) :
    MeasurePreserving (fun q : (ι → X) × (ι → X) => fun i => f i (q.1 i, q.2 i))
      ((Measure.infinitePi ν).prod (Measure.infinitePi ν)) (Measure.infinitePi ν) :=
  Forest.map_pairwise ν f (fun i => (hf i).measurable) fun i => (hf i).map_eq

lemma measurePreserving_pick {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (p : Prop) [Decidable p] :
    MeasurePreserving (fun q : X × X => if p then q.2 else q.1) (ν.prod ν) ν := by
  by_cases h : p
  · simp only [ite_eq_left h]
    exact measurePreserving_snd
  · simp only [ite_eq_right h]
    exact measurePreserving_fst

/-- The same for a pair of factors. -/
lemma measurePreserving_pair {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (g : α × α → α) (h : β × β → β) (hg : MeasurePreserving g (μ.prod μ) μ)
    (hh : MeasurePreserving h (ν.prod ν) ν) :
    MeasurePreserving (fun q : (α × β) × (α × β) => (g (q.1.1, q.2.1), h (q.1.2, q.2.2)))
      ((μ.prod ν).prod (μ.prod ν)) (μ.prod ν) := by
  have e1 := measurePreserving_prodAssoc μ ν (μ.prod ν)
  have e2 := (MeasurePreserving.id μ).prod
    ((measurePreserving_prodAssoc ν μ ν).symm MeasurableEquiv.prodAssoc)
  have e3 := (MeasurePreserving.id μ).prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).prod (MeasurePreserving.id ν))
  have e4 := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc μ ν ν)
  have e5 := (measurePreserving_prodAssoc μ μ (ν.prod ν)).symm MeasurableEquiv.prodAssoc
  exact (hg.prod hh).comp (e5.comp (e4.comp (e3.comp (e2.comp e1))))

/-- The coarse sample and the coins. -/
abbrev Om (d : ℕ) := Coarse d × (ℕ → Site d → Bool)

noncomputable abbrev law (d : ℕ) (α a : ℝ) : Measure (Om d) :=
  (coarseLaw d α a).prod (coinsLaw d)

/-- `x`, with the coordinates named by `p1`, `p2`, `p3` taken from `y`. -/
noncomputable def splice (p1 : Site d → Prop) (p2 : Site d → ℕ → Prop) (p3 : ℕ → Site d → Prop)
    (x y : Om d) : Om d :=
  open Classical in
  ((fun v => if p1 v then y.1.1 v else x.1.1 v,
    fun v j => if p2 v j then y.1.2 v j else x.1.2 v j),
   fun l v => if p3 l v then y.2 l v else x.2 l v)

variable {α a : ℝ} [IsProbabilityMeasure (coin a)] [IsProbabilityMeasure (stepLaw d α)]
  [IsProbabilityMeasure (coin (1 / 2))]

instance : IsProbabilityMeasure (coarseLaw d α a) := by unfold coarseLaw; infer_instance

instance : IsProbabilityMeasure (coinsLaw d) := by unfold coinsLaw; infer_instance

lemma measurePreserving_splice (p1 : Site d → Prop) (p2 : Site d → ℕ → Prop)
    (p3 : ℕ → Site d → Prop) :
    MeasurePreserving (fun q : Om d × Om d => splice p1 p2 p3 q.1 q.2)
      ((law d α a).prod (law d α a)) (law d α a) := by
  classical
  have h1 := measurePreserving_zip (fun _ : Site d => coin a)
    (fun v q => if p1 v then q.2 else q.1) fun v => measurePreserving_pick _ _
  have h2 := measurePreserving_zip
    (fun _ : Site d => Measure.infinitePi fun _ : ℕ => stepLaw d α)
    (fun v q j => if p2 v j then q.2 j else q.1 j) fun v =>
      measurePreserving_zip (fun _ : ℕ => stepLaw d α) _ fun j => measurePreserving_pick _ _
  have h3 := measurePreserving_zip
    (fun _ : ℕ => Measure.infinitePi fun _ : Site d => coin (1 / 2))
    (fun l q v => if p3 l v then q.2 v else q.1 v) fun l =>
      measurePreserving_zip (fun _ : Site d => coin (1 / 2)) _ fun v => measurePreserving_pick _ _
  exact measurePreserving_pair _ _ _ _ (measurePreserving_pair _ _ _ _ h1 h2) h3

/-- An event blind to the spliced coordinates is independent of an event which sees only them. -/
lemma real_inter (p1 : Site d → Prop) (p2 : Site d → ℕ → Prop) (p3 : ℕ → Site d → Prop)
    {D E : Set (Om d)} (hD : MeasurableSet D) (hE : MeasurableSet E)
    (hDi : ∀ x y, splice p1 p2 p3 x y ∈ D ↔ x ∈ D)
    (hEl : ∀ x y, splice p1 p2 p3 x y ∈ E ↔ y ∈ E) :
    (law d α a).real (D ∩ E) = (law d α a).real D * (law d α a).real E := by
  have h := (measurePreserving_splice (α := α) (a := a) p1 p2 p3).measure_preimage
    (hD.inter hE).nullMeasurableSet
  have e : (fun q : Om d × Om d => splice p1 p2 p3 q.1 q.2) ⁻¹' (D ∩ E) = D ×ˢ E := by
    ext q
    exact and_congr (hDi _ _) (hEl _ _)
  rw [e, Measure.prod_prod] at h
  rw [measureReal_def, ← h, ENNReal.toReal_mul]
  rfl

end Cube
end StageB
end ArwLongrange
