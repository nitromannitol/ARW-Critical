import PairedD1.Common.ModelMeasure
import PairedD1.Balanced.Statements
import PairedD1.FirstBound.Pinned
import ArwStacks.ShiftsPreserve
import ArwStacks.LeastSolves

/-
Lines 434-437: the shifted stacks have the law of the old ones. At one site the stack seen from
the `δ`-th left jump has the law `P^L` again, by translation invariance of the fair law. The sites
are then shifted one after the other from the right, each by an amount fixed by the sites before
it.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

open LeastAE

/-! ### Counts and the index of a left jump -/

/-- A count seen from the index `q`. -/
lemma ShiftLaw_count_from (e : ℤ → Bool) (q x : ℤ) :
    count (fun k => e (q + k)) {false} x = count e {false} (q + x) - count e {false} q := by
  have h := Compare.count_shift e {false} (-q) x
  have e1 : (fun l => e (l - -q)) = fun k => e (q + k) := by
    funext l
    rw [sub_neg_eq_add, add_comm]
  rw [e1, sub_neg_eq_add, neg_neg, add_comm x] at h
  exact h

/-- A left jump is determined by its number. -/
lemma ShiftLaw_unique (e : ℤ → Bool) {q q' : ℤ} (h : e q = false) (h' : e q' = false)
    (hc : count e {false} q = count e {false} q') : q = q' := by
  have key : ∀ a b : ℤ, a < b → e b = false → count e {false} a < count e {false} b := by
    intro a b hab hb
    have h1 := Compare.count_succ e {false} (b - 1)
    rw [sub_add_cancel] at h1
    rw [ite_eq_left (show e b ∈ ({false} : Set Bool) from hb)] at h1
    have h2 := Least.count_mono e {false} (show a ≤ b - 1 by omega)
    omega
  rcases lt_trichotomy q q' with hlt | heq | hgt
  · have := key q q' hlt h'
    omega
  · exact heq
  · have := key q' q hgt h
    omega

lemma ShiftLaw_leftIdx_eq {e : ℤ → Bool} {δ q : ℤ} (h : e q = false)
    (hc : count e {false} q = δ) : leftIdx e δ = q := by
  have hq : ∃ q : ℤ, e q = false ∧ count e {false} q = δ := ⟨q, h, hc⟩
  unfold leftIdx
  rw [dite_eq_left hq]
  exact ShiftLaw_unique e hq.choose_spec.1 h (hq.choose_spec.2.trans hc.symm)

lemma ShiftLaw_leftIdx_iff (e : ℤ → Bool) (δ q : ℤ) :
    leftIdx e δ = q ↔ (e q = false ∧ count e {false} q = δ) ∨
      (q = 0 ∧ ¬ ∃ q : ℤ, e q = false ∧ count e {false} q = δ) := by
  by_cases hq : ∃ q : ℤ, e q = false ∧ count e {false} q = δ
  · obtain ⟨q0, h0, hc⟩ := hq
    rw [ShiftLaw_leftIdx_eq h0 hc]
    constructor
    · rintro rfl
      exact Or.inl ⟨h0, hc⟩
    · rintro (⟨h, hc'⟩ | ⟨-, hn⟩)
      · exact ShiftLaw_unique e h0 h (hc.trans hc'.symm)
      · exact absurd ⟨q0, h0, hc⟩ hn
  · have h0 : leftIdx e δ = 0 := by
      unfold leftIdx
      rw [dite_eq_right hq]
    rw [h0]
    constructor
    · rintro rfl
      exact Or.inr ⟨rfl, hq⟩
    · rintro (h | ⟨h, -⟩)
      · exact absurd ⟨q, h⟩ hq
      · exact h.symm

/-! ### Measurability -/

lemma ShiftLaw_meas_count (q : ℤ) : Measurable fun e : ℤ → Bool => count e {false} q := by
  unfold count
  refine (Finset.measurable_sum (Finset.Ioc 0 q) fun k _ => ?_).sub
    (Finset.measurable_sum (Finset.Ioc q 0) fun k _ => ?_)
  all_goals
    exact Measurable.ite (measurable_pi_apply (X := fun _ : ℤ => Bool) k
      (measurableSet_singleton false)) measurable_const measurable_const

lemma ShiftLaw_meas_good (δ q : ℤ) :
    MeasurableSet {e : ℤ → Bool | e q = false ∧ count e {false} q = δ} :=
  (measurable_pi_apply (X := fun _ : ℤ => Bool) q (measurableSet_singleton false)).inter
    (ShiftLaw_meas_count q (measurableSet_singleton δ))

lemma ShiftLaw_meas_leftIdx (δ : ℤ) : Measurable fun e : ℤ → Bool => leftIdx e δ := by
  refine measurable_to_countable' fun q => ?_
  have h : (fun e : ℤ → Bool => leftIdx e δ) ⁻¹' {q}
      = {e | e q = false ∧ count e {false} q = δ} ∪
        {e | q = 0 ∧ ¬ ∃ q : ℤ, e q = false ∧ count e {false} q = δ} := by
    ext e
    exact ShiftLaw_leftIdx_iff e δ q
  rw [h]
  refine (ShiftLaw_meas_good δ q).union ?_
  by_cases hq : q = 0
  · have h2 : {e : ℤ → Bool | q = 0 ∧ ¬ ∃ q : ℤ, e q = false ∧ count e {false} q = δ}
        = (⋃ q : ℤ, {e | e q = false ∧ count e {false} q = δ})ᶜ := by
      ext e
      simp [hq]
    rw [h2]
    exact (MeasurableSet.iUnion fun q => ShiftLaw_meas_good δ q).compl
  · have h2 : {e : ℤ → Bool | q = 0 ∧ ¬ ∃ q : ℤ, e q = false ∧ count e {false} q = δ} = ∅ := by
      ext e
      simp [hq]
    rw [h2]
    exact MeasurableSet.empty

lemma ShiftLaw_meas_leftIdx' {α : Type*} [MeasurableSpace α] {e : α → ℤ → Bool} {δ : α → ℤ}
    (he : Measurable e) (hδ : Measurable δ) : Measurable fun a => leftIdx (e a) (δ a) := by
  have h : Measurable fun p : ℤ × (ℤ → Bool) => leftIdx p.2 p.1 :=
    measurable_from_prod_countable_right fun d => ShiftLaw_meas_leftIdx d
  exact h.comp (hδ.prodMk he)

/-! ### One site -/

lemma ShiftLaw_meas_shift (q : ℤ) : Measurable fun (e : ℤ → Bool) k => e (q + k) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

/-- The stack seen from the `δ`-th left jump. -/
noncomputable def ShiftLaw_reroot (δ : ℤ) (e : ℤ → Bool) : ℤ → Bool :=
  fun k => e (leftIdx e δ + k)

lemma ShiftLaw_meas_reroot {α : Type*} [MeasurableSpace α] {e : α → ℤ → Bool} {δ : α → ℤ}
    (he : Measurable e) (hδ : Measurable δ) :
    Measurable fun a => ShiftLaw_reroot (δ a) (e a) := by
  have h : Measurable fun p : ℤ × (ℤ → Bool) => fun k => p.2 (p.1 + k) :=
    measurable_from_prod_countable_right fun d => ShiftLaw_meas_shift d
  exact h.comp ((ShiftLaw_meas_leftIdx' he hδ).prodMk he)

lemma ShiftLaw_pin_apply {A : Set (ℤ → Bool)} (_hA : MeasurableSet A) :
    pinSite A = 2 * fairSite (A ∩ leftAtZero) := by
  have hE : MeasurableSet leftAtZero :=
    measurable_pi_apply (X := fun _ : ℤ => Bool) 0 (measurableSet_singleton false)
  rw [pinSite_eq, Measure.smul_apply, Measure.restrict_apply' hE, smul_eq_mul]

/-- The event that the `δ`-th left jump is at `q` and the stack seen from there lies in `A` is,
after translation by `q`, the event that the `(-δ)`-th left jump is at `-q` and the stack lies in
`A`. -/
lemma ShiftLaw_piece {A : Set (ℤ → Bool)} (hA : MeasurableSet A) (δ q : ℤ) :
    fairSite (({e | e q = false ∧ count e {false} q = δ} ∩ (fun e k => e (q + k)) ⁻¹' A)
        ∩ leftAtZero)
      = fairSite (({f | f (-q) = false ∧ count f {false} (-q) = -δ} ∩ A) ∩ leftAtZero) := by
  have hE : MeasurableSet leftAtZero :=
    measurable_pi_apply (X := fun _ : ℤ => Bool) 0 (measurableSet_singleton false)
  have hmp : MeasurePreserving (fun (e : ℤ → Bool) k => e (q + k)) fairSite fairSite :=
    ⟨ShiftLaw_meas_shift q, Shifts.shift_iid _ q⟩
  have h := hmp.measure_preimage
    (((ShiftLaw_meas_good (-δ) (-q)).inter hA).inter hE).nullMeasurableSet
  rw [← h]
  congr 1
  ext e
  have hc : count (fun k => e (q + k)) {false} (-q) = -count e {false} q := by
    rw [ShiftLaw_count_from, add_neg_cancel, Compare.count_zero, zero_sub]
  simp only [leftAtZero, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, hc, add_neg_cancel,
    add_zero, neg_inj]
  tauto

/-- At one site, the `δ`-th left jump taken as the new origin keeps the law. -/
lemma ShiftLaw_site (δ : ℤ) : MeasurePreserving (ShiftLaw_reroot δ) pinSite pinSite := by
  have hm : Measurable (ShiftLaw_reroot δ) :=
    ShiftLaw_meas_reroot measurable_id measurable_const
  refine ⟨hm, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply hm hA]
  have hE : MeasurableSet leftAtZero :=
    measurable_pi_apply (X := fun _ : ℤ => Bool) 0 (measurableSet_singleton false)
  have hreach : ∀ d : ℤ, ∀ᵐ e ∂pinSite, ∃ q : ℤ, e q = false ∧ count e {false} q = d :=
    fun d => by
      filter_upwards [P1_Pinned.ae_site] with e he using he.2 d
  set B : ℤ → Set (ℤ → Bool) := fun q =>
    {e | e q = false ∧ count e {false} q = δ} ∩ (fun e k => e (q + k)) ⁻¹' A with hB
  set D : ℤ → Set (ℤ → Bool) := fun q =>
    {f | f (-q) = false ∧ count f {false} (-q) = -δ} ∩ A with hD
  have hBm : ∀ q, MeasurableSet (B q) := fun q =>
    (ShiftLaw_meas_good δ q).inter (ShiftLaw_meas_shift q hA)
  have hDm : ∀ q, MeasurableSet (D q) := fun q => (ShiftLaw_meas_good (-δ) (-q)).inter hA
  have h1 : pinSite (ShiftLaw_reroot δ ⁻¹' A) = pinSite (⋃ q, B q) := by
    refine measure_congr ?_
    filter_upwards [hreach δ] with e ⟨q0, h0, hc⟩
    refine propext ⟨fun h => Set.mem_iUnion.2 ⟨q0, ⟨h0, hc⟩, ?_⟩, fun h => ?_⟩
    · have : ShiftLaw_reroot δ e ∈ A := h
      unfold ShiftLaw_reroot at this
      rwa [ShiftLaw_leftIdx_eq h0 hc] at this
    · obtain ⟨q, hq, hqA⟩ := Set.mem_iUnion.1 h
      change (fun k => e (leftIdx e δ + k)) ∈ A
      rw [ShiftLaw_leftIdx_eq hq.1 hq.2]
      exact hqA
  have h2 : pinSite (⋃ q, D q) = pinSite A := by
    refine measure_congr ?_
    filter_upwards [hreach (-δ)] with e ⟨q0, h0, hc⟩
    refine propext ⟨fun h => ?_, fun h => Set.mem_iUnion.2 ⟨-q0, ?_, h⟩⟩
    · obtain ⟨q, -, hqA⟩ := Set.mem_iUnion.1 h
      exact hqA
    · rw [Set.mem_ofPred_eq, neg_neg]
      exact ⟨h0, hc⟩
  have hBd : Pairwise (Function.onFun Disjoint B) := by
    intro q q' hne
    refine Set.disjoint_left.2 fun e h h' => hne ?_
    exact ShiftLaw_unique e h.1.1 h'.1.1 (h.1.2.trans h'.1.2.symm)
  have hDd : Pairwise (Function.onFun Disjoint D) := by
    intro q q' hne
    refine Set.disjoint_left.2 fun e h h' => hne (neg_injective ?_)
    exact ShiftLaw_unique e h.1.1 h'.1.1 (h.1.2.trans h'.1.2.symm)
  rw [h1, ← h2, measure_iUnion hBd hBm, measure_iUnion hDd hDm]
  refine tsum_congr fun q => ?_
  rw [ShiftLaw_pin_apply (hBm q), ShiftLaw_pin_apply (hDm q), hB, hD]
  exact congrArg _ (ShiftLaw_piece hA δ q)

/-! ### Many sites -/

/-- Drawing one coordinate afresh keeps a product law. -/
lemma ShiftLaw_resample {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (s0 : ℤ) :
    MeasurePreserving (fun p : (ℤ → X) × X => Function.update p.1 s0 p.2)
      ((Measure.infinitePi fun _ : ℤ => μ).prod μ) (Measure.infinitePi fun _ : ℤ => μ) := by
  have hm : Measurable fun p : (ℤ → X) × X => Function.update p.1 s0 p.2 := by
    refine measurable_pi_iff.2 fun s => ?_
    by_cases h : s = s0
    · subst h
      simp only [Function.update_self]
      exact measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply s).comp measurable_fst
  refine ⟨hm, Measure.eq_infinitePi _ fun S t ht => ?_⟩
  rw [Measure.map_apply hm (MeasurableSet.pi S.countable_toSet fun s _ => ht s)]
  by_cases h : s0 ∈ S
  · have e : (fun p : (ℤ → X) × X => Function.update p.1 s0 p.2) ⁻¹' ((S : Set ℤ).pi t)
        = ((S.erase s0 : Finset ℤ) : Set ℤ).pi t ×ˢ t s0 := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.coe_erase, Set.mem_sdiff,
        Finset.mem_coe, Set.mem_singleton_iff]
      constructor
      · intro H
        refine ⟨fun s hs => ?_, ?_⟩
        · have := H s hs.1
          rwa [Function.update_of_ne hs.2] at this
        · have := H s0 h
          rwa [Function.update_self] at this
      · intro H s hs
        by_cases hss : s = s0
        · subst hss
          rw [Function.update_self]
          exact H.2
        · rw [Function.update_of_ne hss]
          exact H.1 s ⟨hs, hss⟩
    rw [e, Measure.prod_prod, Measure.infinitePi_pi _ fun s _ => ht s,
      Finset.prod_erase_mul S (fun s => μ (t s)) h]
  · have e : (fun p : (ℤ → X) × X => Function.update p.1 s0 p.2) ⁻¹' ((S : Set ℤ).pi t)
        = (S : Set ℤ).pi t ×ˢ Set.univ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Set.mem_univ, and_true,
        Finset.mem_coe]
      refine forall₂_congr fun s hs => ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hs h)]
    rw [e, Measure.prod_prod, Measure.infinitePi_pi _ fun s _ => ht s, measure_univ, mul_one]

/-- One coordinate is transformed, in a way fixed by the other coordinates, by maps which keep its
law: the product law is kept. -/
lemma ShiftLaw_one_coord {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (s0 : ℤ) (g : (ℤ → X) → X → X) (hg : Measurable (Function.uncurry g))
    (hmp : ∀ e, MeasurePreserving (g e) μ μ) (hfree : ∀ e x, g (Function.update e s0 x) = g e) :
    MeasurePreserving (fun e : ℤ → X => Function.update e s0 (g e (e s0)))
      (Measure.infinitePi fun _ : ℤ => μ) (Measure.infinitePi fun _ : ℤ => μ) := by
  have hR := ShiftLaw_resample μ s0
  have hself : Measurable fun e : ℤ → X => g e (e s0) :=
    hg.comp (measurable_id.prodMk (measurable_pi_apply s0))
  have hS : Measurable fun e : ℤ → X => Function.update e s0 (g e (e s0)) :=
    hR.measurable.comp (measurable_id.prodMk hself)
  have hskew : MeasurePreserving (fun p : (ℤ → X) × X => (p.1, g p.1 p.2))
      ((Measure.infinitePi fun _ : ℤ => μ).prod μ)
      ((Measure.infinitePi fun _ : ℤ => μ).prod μ) :=
    MeasurePreserving.skew_product (MeasurePreserving.id _) hg
      (Filter.Eventually.of_forall fun e => (hmp e).map_eq)
  have hcomp : (fun e : ℤ → X => Function.update e s0 (g e (e s0)))
        ∘ (fun p : (ℤ → X) × X => Function.update p.1 s0 p.2)
      = (fun p : (ℤ → X) × X => Function.update p.1 s0 p.2)
        ∘ (fun p : (ℤ → X) × X => (p.1, g p.1 p.2)) := by
    funext p
    simp only [Function.comp_apply, Function.update_self, hfree, Function.update_idem]
  refine ⟨hS, ?_⟩
  conv_lhs => rw [← hR.map_eq]
  rw [Measure.map_map hS hR.measurable, hcomp, ← Measure.map_map hR.measurable hskew.measurable,
    hskew.map_eq, hR.map_eq]

/-! ### The sites one after the other -/

/-- `δ_{i+1}` as a function of the directions. -/
noncomputable def ShiftLaw_dl (h h' : ℤ → ℤ) (u d j : ℤ) (e : ℤ → ℤ → Bool) : ℕ → ℤ
  | 0 => d
  | i + 1 => leftIdx (e (u + i + 1)) (ShiftLaw_dl h h' u d j e i) - ShiftLaw_dl h h' u d j e i
      + fluxAt h h' u j (i + 1)

lemma ShiftLaw_dlt_eq (h h' : ℤ → ℤ) (u d j : ℤ) (ω : LineEnv) (i : ℕ) :
    dlt h h' u d j ω i = ShiftLaw_dl h h' u d j ω.1 i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [dlt, ShiftLaw_dl, ih]

lemma ShiftLaw_meas_dl (h h' : ℤ → ℤ) (u d j : ℤ) (i : ℕ) :
    Measurable fun e => ShiftLaw_dl h h' u d j e i := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    exact ((ShiftLaw_meas_leftIdx' (measurable_pi_apply _) ih).sub ih).add_const _

/-- `δ_{i+1}` depends only on the sites up to `u+i`. -/
lemma ShiftLaw_dl_congr (h h' : ℤ → ℤ) (u d j : ℤ) {e e' : ℤ → ℤ → Bool} (i : ℕ)
    (he : ∀ s ≤ u + i, e s = e' s) :
    ShiftLaw_dl h h' u d j e i = ShiftLaw_dl h h' u d j e' i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h1 := ih fun s hs => he s (by push_cast; omega)
    have h2 := he (u + i + 1) (by push_cast; omega)
    simp only [ShiftLaw_dl, h1, h2]

/-- The directions of the sites `u+1, ..., u+n`, each seen from its own left jump. -/
noncomputable def ShiftLaw_T (h h' : ℤ → ℤ) (u d j : ℤ) (n : ℕ) (e : ℤ → ℤ → Bool) :
    ℤ → ℤ → Bool := fun s =>
  if u < s ∧ s ≤ u + n then
    ShiftLaw_reroot (ShiftLaw_dl h h' u d j e (s - u - 1).toNat) (e s)
  else e s

lemma ShiftLaw_meas_T (h h' : ℤ → ℤ) (u d j : ℤ) (n : ℕ) :
    Measurable (ShiftLaw_T h h' u d j n) := by
  refine measurable_pi_iff.2 fun s => ?_
  unfold ShiftLaw_T
  by_cases hs : u < s ∧ s ≤ u + n
  · simp only [ite_eq_left hs]
    exact ShiftLaw_meas_reroot (measurable_pi_apply s) (ShiftLaw_meas_dl h h' u d j _)
  · simp only [ite_eq_right hs]
    exact measurable_pi_apply s

lemma ShiftLaw_T_preserving (h h' : ℤ → ℤ) (u d j : ℤ) (n : ℕ) :
    MeasurePreserving (ShiftLaw_T h h' u d j n)
      (Measure.infinitePi fun _ : ℤ => pinSite) (Measure.infinitePi fun _ : ℤ => pinSite) := by
  induction n with
  | zero =>
    have e : ShiftLaw_T h h' u d j 0 = id := by
      funext e s
      have hs : ¬ (u < s ∧ s ≤ u + ((0 : ℕ) : ℤ)) := by
        push_cast
        omega
      simp only [ShiftLaw_T, ite_eq_right hs, id_eq]
    rw [e]
    exact MeasurePreserving.id _
  | succ n ih =>
    set S : (ℤ → ℤ → Bool) → (ℤ → ℤ → Bool) := fun e => Function.update e (u + n + 1)
      (ShiftLaw_reroot (ShiftLaw_dl h h' u d j e n) (e (u + n + 1))) with hSdef
    have hS : MeasurePreserving S (Measure.infinitePi fun _ : ℤ => pinSite)
        (Measure.infinitePi fun _ : ℤ => pinSite) := by
      refine ShiftLaw_one_coord pinSite (u + n + 1)
        (fun e => ShiftLaw_reroot (ShiftLaw_dl h h' u d j e n)) ?_
        (fun e => ShiftLaw_site _) fun e x => ?_
      · exact ShiftLaw_meas_reroot measurable_snd
          ((ShiftLaw_meas_dl h h' u d j n).comp measurable_fst)
      · have : ShiftLaw_dl h h' u d j (Function.update e (u + n + 1) x) n
            = ShiftLaw_dl h h' u d j e n :=
          ShiftLaw_dl_congr h h' u d j n fun s hs => Function.update_of_ne (by omega) _ _
        simp only [this]
    have e : ShiftLaw_T h h' u d j (n + 1) = ShiftLaw_T h h' u d j n ∘ S := by
      funext e s
      have hsame : ∀ t ≠ u + n + 1, S e t = e t := fun t ht => Function.update_of_ne ht _ _
      by_cases hlast : s = u + n + 1
      · have h1 : u < s ∧ s ≤ u + ((n + 1 : ℕ) : ℤ) := by
          push_cast
          omega
        have h2 : ¬ (u < s ∧ s ≤ u + (n : ℤ)) := by omega
        have h3 : (s - u - 1).toNat = n := by omega
        simp only [Function.comp_apply, ShiftLaw_T, ite_eq_left h1, ite_eq_right h2, h3]
        rw [hlast, hSdef]
        simp only [Function.update_self]
      · have h4 : (u < s ∧ s ≤ u + ((n + 1 : ℕ) : ℤ)) ↔ (u < s ∧ s ≤ u + (n : ℤ)) := by
          push_cast
          omega
        simp only [Function.comp_apply, ShiftLaw_T, h4]
        by_cases h5 : u < s ∧ s ≤ u + (n : ℤ)
        · have h6 : ShiftLaw_dl h h' u d j (S e) (s - u - 1).toNat
              = ShiftLaw_dl h h' u d j e (s - u - 1).toNat :=
            ShiftLaw_dl_congr h h' u d j _ fun t ht => hsame t (by omega)
          simp only [ite_eq_left h5, h6, hsame s hlast]
        · simp only [ite_eq_right h5, hsame s hlast]
    rw [e]
    exact ih.comp hS

theorem ShiftLaw_holds (𝓜 : Set Model) : ShiftLaw 𝓜 := by
  intro lam _ h h' u n d j
  refine ⟨fun i => ?_, ?_⟩
  · simp only [ShiftLaw_dlt_eq]
    exact (ShiftLaw_meas_dl h h' u d j i).comp measurable_fst
  have : IsProbabilityMeasure lam.bits := lam.prob
  obtain ⟨m, hm⟩ : ∃ m : (ℤ → ℤ → Bool) → ℤ → ℤ, ∀ e s, m e s
      = if u < s ∧ s ≤ u + n then
          leftIdx (e s) (ShiftLaw_dl h h' u d j e (s - u - 1).toNat) else 0 :=
    ⟨_, fun _ _ => rfl⟩
  have hmm : ∀ s, Measurable fun e => m e s := by
    intro s
    simp only [hm]
    split_ifs
    · exact ShiftLaw_meas_leftIdx' (measurable_pi_apply s) (ShiftLaw_meas_dl h h' u d j _)
    · exact measurable_const
  have he : shiftEnv h h' u n d j = fun ω : LineEnv =>
      (ShiftLaw_T h h' u d j n ω.1, fun s k => ω.2 s (m ω.1 s + k)) := by
    funext ω
    have hs : ∀ s, shiftAt h h' u n d j ω s = m ω.1 s := by
      intro s
      simp only [shiftAt, hm, ShiftLaw_dlt_eq]
    refine Prod.ext (funext fun s => funext fun k => ?_) (funext fun s => funext fun k => ?_)
    · simp only [shiftEnv, hs, hm, ShiftLaw_T]
      split_ifs
      · rfl
      · rw [zero_add]
    · simp only [shiftEnv, hs]
  rw [he]
  have h1 : ∀ s, Measurable fun p : (ℤ → ℤ → Bool) × (ℤ → ℤ → Bool) =>
      fun k => p.2 s (m p.1 s + k) := by
    intro s
    have h2 : Measurable fun q : ℤ × (ℤ → Bool) => fun k => q.2 (q.1 + k) :=
      measurable_from_prod_countable_right fun d => ShiftLaw_meas_shift d
    exact h2.comp (((hmm s).comp measurable_fst).prodMk
      ((measurable_pi_apply s).comp measurable_snd))
  unfold lawLeft
  refine MeasurePreserving.skew_product
    (g := fun (e : ℤ → ℤ → Bool) (b : ℤ → ℤ → Bool) s k => b s (m e s + k))
    (ShiftLaw_T_preserving h h' u d j n) (measurable_pi_iff.2 h1)
    (Filter.Eventually.of_forall fun e => ?_)
  have hsite : ∀ s : ℤ, Measurable fun (x : ℤ → Bool) k => x (m e s + k) :=
    fun s => ShiftLaw_meas_shift _
  have h3 := Measure.infinitePi_map_pi
    (μ := fun _ : ℤ => lam.bits)
    (f := fun s (x : ℤ → Bool) k => x (m e s + k)) hsite
  exact h3.trans (congrArg _ (funext fun s => (lam.shift (m e s)).map_eq))

end ArwHyper

