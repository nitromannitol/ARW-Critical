import StoredChipsThreshold.SecondStageVisits
import StoredChipsThreshold.ChainsCutInTime

/-!
`StageHeightsIndependent`: given the directions, and so both stages, the heights `b_x(l_x)` are
independent with the laws `K^(l_x)(0, ·)`. For fixed numbers of arrivals this is the law of
independent chains at fixed times (`heightLaw_eval`); the claim integrates it over the directions.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule)

namespace HeightStacks.Threshold

variable {d : ℕ}

/-! ### Measurability of the two stages -/

theorem measurable_entry {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {f : α → ℕ → β}
    {n : α → ℕ} (hf : Measurable f) (hn : Measurable n) : Measurable fun a => f a (n a) := by
  have h : Measurable fun p : (ℕ → β) × ℕ => p.1 p.2 :=
    measurable_from_prod_countable_left fun k => measurable_pi_apply k
  have h2 := h.comp (hf.prodMk hn)
  exact h2

theorem measurable_after_comp {α : Type*} {β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → Site d → ℕ → β} {u : α → Site d → ℕ} (hf : Measurable f) (hu : Measurable u) :
    Measurable fun a => after (f a) (u a) :=
  Measurable.of_eval fun x => Measurable.of_eval fun k =>
    measurable_entry (f := fun a => f a x) (n := fun a => u a x + k)
      ((measurable_pi_apply x).comp hf) (((measurable_pi_apply x).comp hu).add_const k)

theorem measurable_deliver {α : Type*} [MeasurableSpace α] (V : Finset (Site d))
    {f : α → DirSt d} {u : α → Site d → ℕ} (hf : Measurable f) (hu : Measurable u) (x : Site d) :
    Measurable fun a => deliver V (f a) (u a) x := by
  unfold deliver
  refine Finset.measurable_sum _ fun y _ => ?_
  have h : Measurable fun a => sentTo (f a) y x := by
    refine Measurable.of_eval fun n => ?_
    simp only [sentTo, Finset.card_filter]
    refine Finset.measurable_sum _ fun k _ => ?_
    exact (measurable_of_countable fun a : Fin d × Bool =>
      if nbr y a = x then (1 : ℕ) else 0).comp
        ((measurable_pi_apply k).comp ((measurable_pi_apply y).comp hf))
  exact measurable_entry h ((measurable_pi_apply y).comp hu)

theorem measurable_firstJ (B : ℕ) (V : Finset (Site d)) (h : Site d → ℕ) :
    Measurable fun e : DirSt d => firstJ B V h e := by
  refine Measurable.of_eval fun x => ?_
  have h1 := (measurable_of_countable ENat.toNat).comp
    (measurable_jumps_store V (fun y => h y / 2) B x)
  exact h1

theorem measurable_secondVisits (B : ℕ) (V : Finset (Site d)) (h : Site d → ℕ) (x : Site d) :
    Measurable fun e : DirSt d => secondVisits B V h e x := by
  have h1 := (measurable_jumps_store V (fun y => (h y + 1) / 2) 0 x).comp
    (measurable_after_comp measurable_id (measurable_firstJ B V h))
  exact h1

theorem measurable_bothJ (B : ℕ) (V : Finset (Site d)) (h : Site d → ℕ) :
    Measurable fun e : DirSt d => bothJ B V h e := by
  refine Measurable.of_eval fun x => ?_
  have h1 := ((measurable_pi_apply x).comp (measurable_firstJ B V h)).add
    ((measurable_of_countable ENat.toNat).comp (measurable_secondVisits B V h x))
  exact h1

theorem measurable_bothA (B : ℕ) (V : Finset (Site d)) (h : Site d → ℕ) :
    Measurable fun e : DirSt d => bothA B V h e := by
  refine Measurable.of_eval fun x => ?_
  unfold bothA
  split_ifs
  exacts [(measurable_deliver V measurable_id (measurable_bothJ B V h) x).const_add (h x),
    measurable_const]

theorem measurableSet_heights {α : Type*} [MeasurableSpace α] {R : Rule} (V : Finset (Site d))
    {b : α → HtSt R d} {a : α → Site d → ℕ} (hb : Measurable b) (ha : Measurable a)
    (y : Site d → Fin (R.B + 1)) : MeasurableSet {ω | ∀ x ∈ V, b ω x (a ω x) = y x} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ =>
    measurable_entry ((measurable_pi_apply x).comp hb) ((measurable_pi_apply x).comp ha)
      (measurableSet_singleton (y x))

/-! ### The claim -/

theorem stageHeightsIndependent_holds : StageHeightsIndependent := by
  intro R d _ V h S hS y
  have hp : IsProbabilityMeasure (heightLaw R d fun _ => 0) := by
    unfold heightLaw; infer_instance
  have hm : MeasurableSet {ω : DirSt d × HtSt R d |
      ω.1 ∈ S ∧ ∀ x ∈ V, ω.2 x (bothA R.B V h ω.1 x) = y x} :=
    (measurable_fst hS).inter (measurableSet_heights V measurable_snd
      ((measurable_bothA R.B V h).comp measurable_fst) y)
  unfold stackLaw
  rw [Measure.prod_apply hm, ← lintegral_indicator hS]
  refine lintegral_congr fun e => ?_
  by_cases he : e ∈ S
  · rw [Set.indicator_of_mem he, ← heightLaw_eval R (fun _ => 0) V _ y]
    exact congrArg _ (Set.ext fun b => ⟨fun hb => hb.2, fun hb => ⟨he, hb⟩⟩)
  · rw [Set.indicator_of_notMem he]
    exact measure_mono_null (fun b hb => he hb.1) measure_empty

end HeightStacks.Threshold
