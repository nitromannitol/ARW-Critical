import StoredChipsThreshold.PotentialFacts

/-!
The numbers of jumps of the two stages, the deliveries and the used directions are measurable
functions.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule State Heights)

namespace HeightStacks.Threshold.LargeJumps

variable {d : ℕ} {R : Rule}

/-! ### Measurability of the two stages -/

/-- The jump counts as a function of the input, the directions and the heights, along measurable
ones. -/
lemma measurable_jumps_comp {β : Type*} [MeasurableSpace β] {B : ℕ} (V : Finset (Site d))
    (x : Site d) {t : β → Site d → ℕ} {e : β → DirSt d} {b : β → Site d → ℕ → Fin (B + 1)}
    (ht : Measurable t) (he : Measurable e) (hb : Measurable b) :
    Measurable fun p => jumps V (t p) (e p) (b p) x :=
  Measurable.comp
    (g := fun ω : (Site d → ℕ) × DirSt d × (Site d → ℕ → Fin (B + 1)) =>
      jumps V ω.1 ω.2.1 ω.2.2 x)
    (f := fun p => (t p, e p, b p)) (measurable_jumps V x) (ht.prodMk (he.prodMk hb))

lemma measurable_madeJumps_const {B : ℕ} (V : Finset (Site d)) (t : Site d → ℕ)
    (b : Site d → ℕ → Fin (B + 1)) :
    Measurable fun e : DirSt d => madeJumps V t (e, b) := by
  refine Measurable.of_eval fun x => ?_
  have h : Measurable fun e : DirSt d => jumps V t e b x :=
    measurable_jumps_comp V x measurable_const measurable_id measurable_const
  exact Measurable.comp (g := ENat.toNat) (measurable_of_countable _) h

lemma measurable_after_rand {α : Type} [MeasurableSpace α] {β : Type*} [MeasurableSpace β]
    {f : β → Site d → ℕ → α} {u : β → Site d → ℕ} (hf : Measurable f) (hu : Measurable u) :
    Measurable fun p => after (f p) (u p) := by
  refine Measurable.of_eval fun x => Measurable.of_eval fun k => ?_
  have h1 : Measurable fun q : (ℕ → α) × ℕ => q.1 q.2 :=
    measurable_from_prod_countable_left fun n => measurable_pi_apply n
  exact h1.comp (((measurable_pi_apply x).comp hf).prodMk
    ((measurable_of_countable fun n => n + k).comp ((measurable_pi_apply x).comp hu)))

lemma measurable_firstJ (B : ℕ) (V : Finset (Site d)) (h : Site d → ℕ) :
    Measurable fun e : DirSt d => firstJ B V h e :=
  measurable_madeJumps_const V _ _

lemma measurable_secondN (B : ℕ) (V : Finset (Site d)) (h : Site d → ℕ) :
    Measurable fun e : DirSt d => fun x => (secondVisits B V h e x).toNat := by
  have h1 := measurable_after_rand (f := fun e : DirSt d => e) measurable_id
    (measurable_firstJ B V h)
  refine Measurable.of_eval fun x => ?_
  have h2 : Measurable fun e : DirSt d => jumps V (fun y => (h y + 1) / 2)
      (after e (firstJ B V h e)) (fun _ => store 0) x :=
    measurable_jumps_comp V x measurable_const h1 measurable_const
  exact Measurable.comp (g := ENat.toNat) (measurable_of_countable _) h2

lemma measurable_bothJ (B : ℕ) (V : Finset (Site d)) (h : Site d → ℕ) :
    Measurable fun e : DirSt d => bothJ B V h e := by
  refine Measurable.of_eval fun x => ?_
  exact ((measurable_pi_apply x).comp (measurable_firstJ B V h)).add
    ((measurable_pi_apply x).comp (measurable_secondN B V h))

lemma measurable_sentTo_rand {β : Type*} [MeasurableSpace β] {f : β → DirSt d}
    {n : β → ℕ} (hf : Measurable f) (hn : Measurable n) (y x : Site d) :
    Measurable fun p => sentTo (f p) y x (n p) := by
  have h1 : Measurable fun q : DirSt d × ℕ => sentTo q.1 y x q.2 := by
    refine measurable_from_prod_countable_left fun k => ?_
    simp only [sentTo, Finset.card_filter]
    refine Finset.measurable_sum _ fun j _ => ?_
    exact (measurable_of_countable fun a : Fin d × Bool => if nbr y a = x then 1 else 0).comp
      ((measurable_pi_apply j).comp (measurable_pi_apply y))
  exact Measurable.comp (g := fun q : DirSt d × ℕ => sentTo q.1 y x q.2)
    (f := fun p => (f p, n p)) h1 (hf.prodMk hn)

lemma measurable_deliver_rand {β : Type*} [MeasurableSpace β] {f : β → DirSt d}
    {u : β → Site d → ℕ} (hf : Measurable f) (hu : Measurable u) (V : Finset (Site d))
    (x : Site d) : Measurable fun p => deliver V (f p) (u p) x :=
  Finset.measurable_sum _ fun y _ =>
    measurable_sentTo_rand hf ((measurable_pi_apply y).comp hu) y x

lemma measurable_bothA (B : ℕ) (V : Finset (Site d)) (h : Site d → ℕ) :
    Measurable fun e : DirSt d => bothA B V h e := by
  refine Measurable.of_eval fun x => ?_
  unfold bothA
  split_ifs
  · exact (measurable_of_countable fun n => h x + n).comp
      (measurable_deliver_rand measurable_id (measurable_bothJ B V h) V x)
  · exact measurable_const

end HeightStacks.Threshold.LargeJumps
