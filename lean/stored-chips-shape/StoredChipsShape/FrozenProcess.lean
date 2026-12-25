import StoredChipsShape.FrozenJumpCounts

/-!
`FrozenProcessFacts` (S l.396): the jump counts of the frozen process. The counts are measurable as
the supremum over all lists of the counts of the legal ones, and the final numbers are bounded by
the input and the number of jumps that `V` can make.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule)
open HeightStacks.Threshold

namespace HeightStacks.Shape

variable {d B : ℕ}

/-! ### Measurability -/

theorem measurable_needed_prod :
    Measurable fun p : (ℕ → Fin (B + 1)) × ℕ => needed p.1 p.2 := by
  refine measurable_from_prod_countable_left fun n => ?_
  simp only [needed]
  refine Finset.measurable_sum _ fun j _ => ?_
  have h : ∀ i : ℕ, Measurable fun s : ℕ → Fin (B + 1) => (s i : ℕ) := fun i =>
    (measurable_of_countable (Fin.val : Fin (B + 1) → ℕ)).comp (measurable_pi_apply i)
  exact ((h j).add measurable_const).sub (h (j + 1))

theorem measurable_sentTo_prod (y x : Site d) :
    Measurable fun p : DirSt d × ℕ => sentTo p.1 y x p.2 := by
  refine measurable_from_prod_countable_left fun n => ?_
  simp only [sentTo, Finset.card_filter]
  refine Finset.measurable_sum _ fun j _ => ?_
  exact (measurable_of_countable fun a : Fin d × Bool => if nbr y a = x then (1 : ℕ) else 0).comp
    ((measurable_pi_apply j).comp (measurable_pi_apply y))

theorem measurable_sentTo_comp {α : Type*} [MeasurableSpace α] (y x : Site d)
    {f : α → DirSt d} {g : α → ℕ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => sentTo (f a) y x (g a) := by
  have h := (measurable_sentTo_prod y x).comp (hf.prodMk hg)
  exact h

private lemma measurable_needed_comp {α : Type*} [MeasurableSpace α]
    {f : α → ℕ → Fin (B + 1)} {g : α → ℕ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => needed (f a) (g a) := by
  have h := measurable_needed_prod.comp (hf.prodMk hg)
  exact h

/-- The event that the site `a` may jump after the list `l`. -/
theorem measurableSet_elig (k : ℕ) (V : Finset (Site d)) (t : Site d → ℕ) (l : List (Site d))
    (a : Site d) :
    MeasurableSet {ω : DirSt d × (Site d → ℕ → Fin (B + 1)) | Elig k V t ω.1 ω.2 l a} := by
  have harr : Measurable fun ω : DirSt d × (Site d → ℕ → Fin (B + 1)) =>
      arrAfter V t ω.1 l a := by
    simp only [arrAfter, HeightStacks.Threshold.deliver]
    refine measurable_const.add (Finset.measurable_sum _ fun y _ => ?_)
    exact measurable_sentTo_comp y a
      (f := fun ω : DirSt d × (Site d → ℕ → Fin (B + 1)) => ω.1) (g := fun _ => l.count y)
      measurable_fst measurable_const
  have hneed : Measurable fun ω : DirSt d × (Site d → ℕ → Fin (B + 1)) =>
      needed (ω.2 a) (arrAfter V t ω.1 l a) :=
    measurable_needed_comp
      (f := fun ω : DirSt d × (Site d → ℕ → Fin (B + 1)) => ω.2 a)
      (g := fun ω => arrAfter V t ω.1 l a)
      ((measurable_pi_apply a).comp measurable_snd) harr
  by_cases ha : a ∈ V
  · have h : {ω : DirSt d × (Site d → ℕ → Fin (B + 1)) | Elig k V t ω.1 ω.2 l a}
        = (fun ω => needed (ω.2 a) (arrAfter V t ω.1 l a)) ⁻¹' {m | l.count a < min m k} := by
      ext ω
      exact and_iff_right ha
    rw [h]
    exact hneed (MeasurableSet.of_discrete (s := {m : ℕ | l.count a < min m k}))
  · have h : {ω : DirSt d × (Site d → ℕ → Fin (B + 1)) | Elig k V t ω.1 ω.2 l a} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun ω hω => ha hω.1
    rw [h]
    exact MeasurableSet.empty

theorem measurableSet_frozenLegal (k : ℕ) (V : Finset (Site d)) (t : Site d → ℕ)
    (l : List (Site d)) :
    MeasurableSet {ω : DirSt d × (Site d → ℕ → Fin (B + 1)) | FrozenLegal k V t ω.1 ω.2 l} := by
  simp only [FrozenLegal, Set.ofPred_forall]
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => measurableSet_elig k V t _ _

theorem measurable_frozenJumps (k : ℕ) (V : Finset (Site d)) (t : Site d → ℕ) (x : Site d) :
    Measurable fun ω : DirSt d × (Site d → ℕ → Fin (B + 1)) => frozenJumps k V t ω.1 ω.2 x := by
  obtain ⟨g, hg⟩ := exists_surjective_nat (List (Site d))
  have h : (fun ω : DirSt d × (Site d → ℕ → Fin (B + 1)) => frozenJumps k V t ω.1 ω.2 x)
      = fun ω => ⨆ n : ℕ, if FrozenLegal k V t ω.1 ω.2 (g n) then ((g n).count x : ℕ∞) else 0 := by
    funext ω
    refine le_antisymm ?_ (iSup_le fun n => ?_)
    · obtain ⟨l, hl, hs⟩ := exists_frozenStable k V t ω.1 ω.2
      obtain ⟨n, hn⟩ := hg l
      refine le_iSup_of_le n ?_
      rw [hn, ite_eq_left hl]
      exact (frozenJumps_eq_count hl hs x).le
    · split_ifs with hl
      · exact frozen_count_le_frozenJumps hl x
      · exact zero_le
  rw [h]
  exact measurable_iSup_enat fun n =>
    Measurable.ite (measurableSet_frozenLegal k V t (g n)) measurable_const measurable_const

theorem measurable_frozenMade (k : ℕ) (V : Finset (Site d)) (t : Site d → ℕ) (x : Site d) :
    Measurable fun ω : DirSt d × (Site d → ℕ → Fin (B + 1)) => frozenMade k V t ω x :=
  (measurable_of_countable ENat.toNat).comp (measurable_frozenJumps k V t x)

theorem measurable_frozenArrived (k : ℕ) (V : Finset (Site d)) (t : Site d → ℕ) (x : Site d) :
    Measurable fun ω : DirSt d × (Site d → ℕ → Fin (B + 1)) => frozenArrived k V t ω x := by
  unfold frozenArrived HeightStacks.Threshold.deliver
  by_cases hx : x ∈ V
  · simp only [ite_eq_left hx]
    refine measurable_const.add (Finset.measurable_sum _ fun y _ => ?_)
    exact measurable_sentTo_comp y x
      (f := fun ω : DirSt d × (Site d → ℕ → Fin (B + 1)) => ω.1)
      (g := fun ω => frozenMade k V t ω y)
      measurable_fst (measurable_frozenMade k V t y)
  · simp only [ite_eq_right hx]
    exact measurable_const

theorem measurable_frozenFinal (k : ℕ) (V : Finset (Site d)) (t : Site d → ℕ) (x : Site d) :
    Measurable fun ω : DirSt d × (Site d → ℕ → Fin (B + 1)) => frozenFinal k V t ω x :=
  ((measurable_of_countable (Nat.cast : ℕ → ℤ)).comp (measurable_frozenArrived k V t x)).sub
    ((measurable_of_countable (Nat.cast : ℕ → ℤ)).comp (measurable_frozenMade k V t x))

/-! ### The bound -/

theorem frozenMade_le (k : ℕ) (V : Finset (Site d)) (t : Site d → ℕ)
    (ω : DirSt d × (Site d → ℕ → Fin (B + 1))) (x : Site d) : frozenMade k V t ω x ≤ k := by
  have h := ENat.toNat_le_toNat (frozenJumps_le_cap (k := k) (V := V) (t := t) (e := ω.1)
    (b := ω.2) x) (ENat.natCast_ne_top k)
  simpa [frozenMade] using h

theorem abs_frozenFinal_le (k : ℕ) (V : Finset (Site d)) (t : Site d → ℕ)
    (ω : DirSt d × (Site d → ℕ → Fin (B + 1))) (x : Site d) :
    |frozenFinal k V t ω x| ≤ ((t x + V.card * k + k : ℕ) : ℤ) := by
  have h1 : frozenArrived k V t ω x ≤ t x + V.card * k := by
    unfold frozenArrived
    split_ifs
    · refine Nat.add_le_add_left (le_trans (Finset.sum_le_sum fun y _ => ?_)
        (Finset.sum_le_card_nsmul V _ k fun y _ => frozenMade_le k V t ω y)) _
      exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le
    · exact Nat.zero_le _
  have h2 := frozenMade_le k V t ω x
  rw [abs_le]
  unfold frozenFinal
  omega

theorem integrable_frozenFinal (R : Rule) (d : ℕ) [NeZero d] (k : ℕ) (V : Finset (Site d))
    (t : Site d → ℕ) (x : Site d) :
    Integrable (fun ω => (frozenFinal k V t ω x : ℝ)) (stackLaw R d fun _ => 0) := by
  have hc : ∀ g, IsProbabilityMeasure (chainLaw R g) := fun g => by
    unfold chainLaw; infer_instance
  have hdir : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
  have hht : IsProbabilityMeasure (heightLaw R d fun _ => 0) := by
    unfold heightLaw; infer_instance
  have : IsProbabilityMeasure (stackLaw R d fun _ => 0) := by unfold stackLaw; infer_instance
  refine Integrable.of_bound (C := ((t x + V.card * k + k : ℕ) : ℝ))
    ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      (measurable_frozenFinal k V t x)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact_mod_cast abs_frozenFinal_le k V t ω x

/-! ### The proof -/

theorem frozenProcessFacts_holds : FrozenProcessFacts := by
  intro R d _ k
  refine ⟨fun V t e b => ?_, fun V W t t' e b hVW ht => frozenJumps_mono hVW ht, fun V t => ?_⟩
  · exact ⟨frozenReq_frozenJumps, fun _ hx => frozenJumps_of_notMem hx, frozenJumps_le_cap,
      fun _ hl x => frozen_count_le_frozenJumps hl x, exists_frozenStable k V t e b,
      fun _ hl hs x => frozenJumps_eq_count hl hs x, frozenJumps_le_jumps,
      frozenJumps_eq_jumps⟩
  · exact ⟨fun x => measurable_frozenJumps k V t x, fun x => measurable_frozenFinal k V t x,
      fun x => integrable_frozenFinal R d k V t x⟩

end HeightStacks.Shape
