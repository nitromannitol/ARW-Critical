/-
`FillFreshPiece`: the directions which the filling leaves unused in woven lists are fresh.

The lemmas up to `filled_local` are copied from arw-point-source, `ArwPoint/FillShift.lean` (commit
ad3ed2e), where they are private; the proof that the law of a direction is a probability is copied
from `ArwPoint/ArrowPush.lean`.
-/
import SandpilePoint.Pieces
import ArwPoint.FillAbelian

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim
open scoped Topology NNReal ENNReal Classical

namespace SandpilePoint

variable {d : ℕ}

/-! ### The filling reads finitely many instructions -/

private lemma runList_local (h : Site d → ℕ) (ins ins' : Site d → ℕ → Instr d) (l : List (Site d))
    (e : ∀ y k, k < l.count y → ins y k = ins' y k) :
    runList d (h, ins) l = runList d (h, ins') l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    have ih := ih fun y k hk => e y k (by rw [List.count_append]; omega)
    have ea : ins a (l.count a) = ins' a (l.count a) :=
      e a _ (by rw [List.count_append, List.count_singleton_self]; omega)
    rw [runList_snoc, runList_snoc, ← ih]
    unfold toppleAt
    rw [runList_snd]
    change (useInstr d a (ins a (l.count a)) _, _) = (useInstr d a (ins' a (l.count a)) _, _)
    rw [ea]

private lemma fillLegal_local (V : Finset (Site d)) (h : Site d → ℕ) (ins ins' : Site d → ℕ → Instr d)
    (l : List (Site d)) (e : ∀ y k, k < l.count y → ins y k = ins' y k)
    (hl : FillLegal d V (h, ins) l) : FillLegal d V (h, ins') l := by
  intro k hk
  have er : runList d (h, ins) (l.take k) = runList d (h, ins') (l.take k) :=
    runList_local h ins ins' _ fun y j hj =>
      e y j (lt_of_lt_of_le hj ((List.take_sublist k l).count_le y))
  rw [← er]
  exact hl k hk

/-- A set of instruction lists which is decided by finitely many entries is measurable. -/
private lemma measurableSet_of_entries (S : Finset (Site d × ℕ)) (A : Set (Site d → ℕ → Instr d))
    (hA : ∀ ins ins', (∀ p ∈ S, ins p.1 p.2 = ins' p.1 p.2) → ins ∈ A → ins' ∈ A) :
    MeasurableSet A := by
  set r : (Site d → ℕ → Instr d) → (S → Instr d) := fun ins p => ins p.1.1 p.1.2 with hr
  have hm : Measurable r := Measurable.of_eval fun p =>
    (measurable_pi_apply p.1.2).comp (measurable_pi_apply p.1.1)
  have e : A = r ⁻¹' (r '' A) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image _ _) fun ins hins => ?_
    obtain ⟨ins', h', he⟩ := hins
    exact hA ins' ins (fun p hp => congrFun he ⟨p, hp⟩) h'
  rw [e]
  exact hm (Set.toFinite (r '' A)).measurableSet

private lemma measurableSet_fillLegal (V : Finset (Site d)) (h : Site d → ℕ) (l : List (Site d)) :
    MeasurableSet {ins : Site d → ℕ → Instr d | FillLegal d V (h, ins) l} := by
  refine measurableSet_of_entries (l.toFinset ×ˢ Finset.range l.length) _ fun ins ins' e hl =>
    fillLegal_local V h ins ins' l (fun y k hk => ?_) hl
  refine e (y, k) (Finset.mem_product.2 ⟨?_, ?_⟩)
  · exact List.mem_toFinset.2 (List.count_pos_iff.1 (lt_of_le_of_lt (Nat.zero_le k) hk))
  · exact Finset.mem_range.2 (lt_of_lt_of_le hk List.count_le_length)

private lemma measurable_fillOdo (V : Finset (Site d)) (h : Site d → ℕ) (x : Site d) :
    Measurable fun ins : Site d → ℕ → Instr d => fillOdo d V (h, ins) x := by
  have hle : ∀ a : ℕ∞, MeasurableSet {ins : Site d → ℕ → Instr d | fillOdo d V (h, ins) x ≤ a} := by
    intro a
    have e : {ins : Site d → ℕ → Instr d | fillOdo d V (h, ins) x ≤ a}
        = ⋂ l : List (Site d),
          ({ins | FillLegal d V (h, ins) l}ᶜ ∪ {_ins | (l.count x : ℕ∞) ≤ a}) := by
      ext ins
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
      refine ⟨fun H l => ?_, fun H => iSup₂_le fun l hl => ?_⟩
      · by_cases hl : FillLegal d V (h, ins) l
        · exact Or.inr (le_trans (fill_le hl x) H)
        · exact Or.inl hl
      · exact (H l).resolve_left (not_not_intro hl)
    rw [e]
    exact MeasurableSet.iInter fun l =>
      (measurableSet_fillLegal V h l).compl.union (MeasurableSet.const _)
  refine measurable_to_countable' fun b => ?_
  have e : (fun ins : Site d → ℕ → Instr d => fillOdo d V (h, ins) x) ⁻¹' {b}
      = {ins | fillOdo d V (h, ins) x ≤ b} \
        ⋃ (a : ℕ∞) (_ : a < b), {ins | fillOdo d V (h, ins) x ≤ a} := by
    ext ins
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.mem_iUnion, not_exists, not_le]
    exact ⟨fun hb => ⟨hb.le, fun a ha => hb ▸ ha⟩,
      fun hb => le_antisymm hb.1 (not_lt.1 fun hc => lt_irrefl _ (hb.2 _ hc))⟩
  rw [e]
  exact (hle b).diff (MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ => hle a)

/-! ### The event that the filling odometer is `u` -/

/-- The instructions for which some filling list with counts `u` leaves at most one particle at
every site of `V`. -/
private def filled (d : ℕ) (V : Finset (Site d)) (h u : Site d → ℕ) : Set (Site d → ℕ → Instr d) :=
  {ins | ∃ l, FillLegal d V (h, ins) l ∧ (∀ x, l.count x = u x) ∧
    ∀ x ∈ V, partCount d (h, ins) u x ≤ 1}

private lemma mem_filled_iff (V : Finset (Site d)) (h u : Site d → ℕ) (ins : Site d → ℕ → Instr d) :
    ins ∈ filled d V h u ↔ ∀ x, fillOdo d V (h, ins) x = (u x : ℕ∞) := by
  constructor
  · rintro ⟨l, hl, hc, hp⟩ x
    refine le_antisymm (iSup₂_le fun l' (hl' : FillLegal d V (h, ins) l') => ?_) ?_
    · obtain ⟨m, hm, hc'⟩ := fill_join hl hl'
      cases m with
      | nil =>
        have := hc' x
        rw [List.append_nil] at this
        rw [← hc x]
        exact ENat.natCast_le_natCast.2 (by omega)
      | cons a m =>
        have h1 := hm l.length (by simp)
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
          List.take_left] at h1
        have h2 := hp a h1.1
        have e : (fun y => l.count y) = u := funext hc
        rw [fill_two hl, e] at h1
        omega
    · rw [← hc x]
      exact fill_le hl x
  · intro hu
    obtain ⟨l, hl, hmax⟩ := fill_max V (h, ins) fun x => by
      rw [hu x]
      exact ENat.natCast_ne_top _
    have hc : ∀ x, l.count x = u x := fun x => by
      have := (hmax x).symm.trans (hu x)
      exact_mod_cast this
    refine ⟨l, hl, hc, fun x hx => ?_⟩
    have e : (fun y => l.count y) = u := funext hc
    rw [← e]
    exact (fill_final hl hmax x hx).1

private lemma filled_local (V : Finset (Site d)) (h u : Site d → ℕ) (ins ins' : Site d → ℕ → Instr d)
    (e : ∀ y k, k < u y → ins y k = ins' y k) (hA : ins ∈ filled d V h u) :
    ins' ∈ filled d V h u := by
  obtain ⟨l, hl, hc, hp⟩ := hA
  refine ⟨l, fillLegal_local V h ins ins' l (fun y k hk => e y k (by rwa [hc y] at hk)) hl, hc,
    fun x hx => ?_⟩
  have h1 : ∀ y, jumpsTo d (h, ins') y x (u y) = jumpsTo d (h, ins) y x (u y) := fun y => by
    unfold jumpsTo
    refine congrArg Finset.card (Finset.filter_congr fun j hj => ?_)
    change (∃ p, ins' y j = some p ∧ _) ↔ (∃ p, ins y j = some p ∧ _)
    rw [e y j (Finset.mem_range.1 hj)]
  have h2 : jumpsOut d (h, ins') x (u x) = jumpsOut d (h, ins) x (u x) := by
    unfold jumpsOut
    refine congrArg Finset.card (Finset.filter_congr fun j hj => ?_)
    change ins' x j ≠ none ↔ ins x j ≠ none
    rw [e x j (Finset.mem_range.1 hj)]
  have h3 : partCount d (h, ins') u x = partCount d (h, ins) u x := by
    unfold partCount
    rw [Finset.sum_congr rfl fun y _ => h1 y, h2]
  rw [h3]
  exact hp x hx

/-! ### Woven lists -/

/-- A woven list: the directions in order at the indices which `3` does not divide. -/
private lemma woven_apply (a : Site d → ℕ → Fin d × Bool) (y : Site d) (j : ℕ) :
    woven a y j
      = if j % 3 = 0 then none else some (a y (Nat.count (fun i => i % 3 ≠ 0) j)) := by
  simp [woven, weave, weaveSite, Nat.count_eq_card_filter_range]

/-- The number of directions among the first `n` entries. -/
private lemma jumpsOut_woven (h : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool) (y : Site d)
    (n : ℕ) : jumpsOut d (h, woven a) y n = Nat.count (fun i => i % 3 ≠ 0) n := by
  rw [Nat.count_eq_card_filter_range]
  unfold jumpsOut
  refine congrArg Finset.card (Finset.filter_congr fun j _ => ?_)
  change woven a y j ≠ none ↔ j % 3 ≠ 0
  rw [woven_apply]
  by_cases hj : j % 3 = 0 <;> simp [hj]

private lemma woven_infinite (a : Site d → ℕ → Fin d × Bool) (y : Site d) :
    {j | woven a y j ≠ none}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => 3 * m + 1)
    (fun m n e => by simpa using e) fun m => ?_
  change woven a y (3 * m + 1) ≠ none
  rw [woven_apply, ite_eq_right (by omega)]
  exact Option.some_ne_none _

/-- Cutting an instruction list at `u` removes from its directions those which are below `u`. -/
private lemma arrow_shift [NeZero d] (ins : Site d → ℕ → Instr d)
    (hinf : ∀ y, {j | ins y j ≠ none}.Infinite) (u : Site d → ℕ) (y : Site d) (k : ℕ) :
    (arwModel d 1).arrow (shiftIns d u ins) y k
      = (arwModel d 1).arrow ins y (jumpsOut d (fun _ => 0, ins) y (u y) + k) := by
  set p : ℕ → Prop := fun j => ins y j ≠ none with hp
  set q : ℕ → Prop := fun j => p (u y + j) with hq
  have qinf : {j | q j}.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun n => ?_
    obtain ⟨j, hj, hlt⟩ := (hinf y).exists_gt (u y + n)
    refine ⟨j - u y, ?_, by omega⟩
    change p (u y + (j - u y))
    rw [show u y + (j - u y) = j by omega]
    exact hj
  have hc : jumpsOut d (fun _ => 0, ins) y (u y) = Nat.count p (u y) := by
    rw [Nat.count_eq_card_filter_range]
    rfl
  have h1 : p (u y + Nat.nth q k) := Nat.nth_mem_of_infinite qinf k
  have h2 : Nat.count p (u y + Nat.nth q k) = Nat.count p (u y) + k := by
    rw [Nat.count_add]
    exact congrArg _ (Nat.count_nth_of_infinite qinf k)
  have e : Nat.nth p (Nat.count p (u y) + k) = u y + Nat.nth q k := by
    rw [← h2, Nat.nth_count h1]
  change (ins y (u y + Nat.nth q k)).getD (0, true)
    = (ins y (Nat.nth p (jumpsOut d (fun _ => 0, ins) y (u y) + k))).getD (0, true)
  rw [hc, e]

private lemma isProbabilityMeasure_arrows [NeZero d] : IsProbabilityMeasure (arrowLaw d) := by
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

/-! ### The statement -/

theorem FillFreshPiece_holds : FillFreshPiece := by
  intro SF WP AP WM _ _ d _ V h hfin
  obtain ⟨hw, hmap⟩ := WM d
  obtain ⟨-, harr, -, -⟩ := WP d 1 one_pos
  have harrm := (AP d 1 one_pos).1
  have := isProbabilityMeasure_arrows (d := d)
  set P := arrowMeasure d with hP
  have : IsProbabilityMeasure P := by
    rw [hP]
    unfold arrowMeasure
    infer_instance
  set u : (Site d → ℕ → Fin d × Bool) → Site d → ℕ :=
    fun a y => (fillOdo d V (h, woven a) y).toNat with hu
  set U : (Site d → ℕ → Fin d × Bool) → Site d → ℕ :=
    fun a y => Nat.count (fun i => i % 3 ≠ 0) (u a y) with hU
  set G : Set (Site d → ℕ → Fin d × Bool) := {a | ∀ x, fillOdo d V (h, woven a) x ≠ ⊤} with hG
  have hfm : ∀ x, Measurable fun a => fillOdo d V (h, woven (d := d) a) x :=
    fun x => (measurable_fillOdo V h x).comp hw
  have hUm : Measurable U := Measurable.of_eval fun y =>
    (measurable_of_countable fun n : ℕ∞ => Nat.count (fun i => i % 3 ≠ 0) n.toNat).comp (hfm y)
  have hGm : MeasurableSet G := by
    have e : G = ⋂ x, {a | fillOdo d V (h, woven a) x = ⊤}ᶜ := by
      ext a
      simp [hG]
    rw [e]
    exact MeasurableSet.iInter fun x =>
      (hfm x (MeasurableSet.of_discrete (s := {(⊤ : ℕ∞)}))).compl
  have hzero : ∀ (a : Site d → ℕ → Fin d × Bool) y, y ∉ V → U a y = 0 := by
    intro a y hy
    have h0 : fillOdo d V (h, woven a) y = 0 := by
      refine le_antisymm (le_trans (fillOdo_le_odoV V (h, woven a) y) ?_) zero_le
      rw [odoV_eq_zero_of_notMem _ hy]
    simp [hU, hu, h0]
  have hR : (Set.range U).Countable := by
    refine (Set.countable_range fun (f : V → ℕ) (y : Site d) =>
      if hy : y ∈ V then f ⟨y, hy⟩ else 0).mono ?_
    rintro _ ⟨a, rfl⟩
    refine ⟨fun v => U a v, funext fun y => ?_⟩
    by_cases hy : y ∈ V
    · simp only [dite_eq_left hy]
    · simp only [dite_eq_right hy, hzero a y hy]
  have hae : ∀ᵐ a ∂P, a ∈ G := by
    rw [← hmap] at hfin
    filter_upwards [ae_of_ae_map hw.aemeasurable hfin] with a ha x
    exact ne_top_of_le_ne_top (ha x) (fillOdo_le_odoV V (h, woven a) x)
  have hloc : ∀ a ∈ G, ∀ b : Site d → ℕ → Fin d × Bool, (∀ y, ∀ k < U a y, b y k = a y k) →
      b ∈ G ∧ U b = U a := by
    intro a ha b hab
    have hfa : woven a ∈ filled d V h (u a) :=
      (mem_filled_iff V h _ _).2 fun x => (ENat.natCast_toNat (ha x)).symm
    have hfb : woven b ∈ filled d V h (u a) := by
      refine filled_local V h (u a) _ _ (fun y j hj => ?_) hfa
      rw [woven_apply, woven_apply]
      by_cases h3 : j % 3 = 0
      · simp only [ite_eq_left h3]
      · simp only [ite_eq_right h3]
        exact congrArg some (hab y _ (Nat.count_strict_mono h3 hj)).symm
    have e := (mem_filled_iff V h _ _).1 hfb
    refine ⟨fun x => by rw [e x]; exact ENat.natCast_ne_top _, funext fun y => ?_⟩
    have : u b y = u a y := by
      change (fillOdo d V (h, woven b) y).toNat = u a y
      rw [e y, ENat.toNat_natCast]
    simp only [hU, this]
  have fresh : MeasurePreserving (fun a => (U a, fun y k => a y (U a y + k))) P
      ((P.map U).prod P) :=
    SF (Site d) (Fin d × Bool) (fun _ => arrowLaw d) U G hUm hGm hR hae hloc
  have : IsProbabilityMeasure (P.map U) :=
    ⟨by rw [Measure.map_apply hUm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hcut : MeasurePreserving (fun a y k => a y (U a y + k)) P P :=
    measurePreserving_snd.comp fresh
  set F : (Site d → ℕ → Instr d) → Site d → ℕ → Fin d × Bool := fun ins =>
    (arwModel d 1).arrow (shiftIns d (fun y => (fillOdo d V (h, ins) y).toNat) ins) with hF
  have hFm : Measurable F := by
    refine harrm.comp (Measurable.of_eval fun y => Measurable.of_eval fun k => ?_)
    have h1 : Measurable fun p : (Site d → ℕ → Instr d) × ℕ => p.1 y (p.2 + k) :=
      measurable_from_prod_countable_left fun n =>
        (measurable_pi_apply (n + k)).comp (measurable_pi_apply y)
    have h2 : Measurable fun ins : Site d → ℕ → Instr d => (fillOdo d V (h, ins) y).toNat :=
      (measurable_of_countable ENat.toNat).comp (measurable_fillOdo V h y)
    exact h1.comp (measurable_id.prodMk h2)
  have hcomp : F ∘ woven = fun a y k => a y (U a y + k) := by
    funext a y k
    change (arwModel d 1).arrow (shiftIns d (u a) (woven a)) y k = a y (U a y + k)
    rw [arrow_shift _ (woven_infinite a)]
    have e : jumpsOut d (fun _ => 0, woven a) y (u a y) = U a y := jumpsOut_woven _ a y _
    rw [e]
    exact harr (fun _ => false) a y _
  refine ⟨hFm, ?_⟩
  rw [← hmap, Measure.map_map hFm hw, hcomp]
  exact hcut.map_eq

end SandpilePoint
