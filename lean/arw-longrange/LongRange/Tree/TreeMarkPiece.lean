/-
`TreeMarkPiece` (lines 101-105): the mean number of vertices of depth `m` in the tree with
lookback `h` is the sum over the addresses of length `m` of the probability that the address is
visited by `explore`.

The lemma on the update of one coordinate of a product measure is taken from the formalization of
activated random walk in high dimensions.
-/
import LongRange.Tree.TreeMarkWalk
import LongRange.MarkLaws
import LongRange.StepLaw

open MeasureTheory ProbabilityTheory ArwMonotonicity
open scoped ENNReal

namespace ArwLongrange.TreeMark

open ArwLongrange ArwLongrange.TreeVisits

variable {d h : ℕ}

/-! ## Averages over one mark -/

/-- The law of one mark. -/
noncomputable def mu (d : ℕ) (lam α r : ℝ) : Measure (Mark d) :=
  (coin r).prod ((coin (sOf lam)).prod (stepLaw d α))

lemma markLaw_eq (lam α r : ℝ) :
    markLaw d lam α r = Measure.infinitePi fun _ : List (Fin 2) => mu d lam α r := rfl

lemma integrable_of_le {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)

lemma integral_coin {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : Bool → ℝ) :
    ∫ b, f b ∂coin p = ∑ b : Bool, bern p b * f b := by
  have := Short.MarkLaws.coin_prob h0 h1
  have hc : ∀ (q : ℝ) (b : Bool),
      Integrable f (ENNReal.ofReal q • Measure.dirac b : Measure Bool) := fun q b =>
    Integrable.smul_measure ((integrable_const (f b)).congr
      (by rw [Filter.EventuallyEq, ae_dirac_eq]; rfl)) ENNReal.ofReal_ne_top
  rw [coin, integral_add_measure (hc _ _) (hc _ _), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal h0,
    ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 - p), Fintype.sum_bool]
  simp [bern]

lemma integral_stepLaw {α : ℝ} (h0 : ∀ y : Site d, 0 ≤ stepP α y)
    (h1 : HasSum (fun x : Site d => stepP α x) 1) {f : Site d → ℝ} {B : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) : ∫ x, f x ∂stepLaw d α = ∑' x, stepP α x * f x := by
  have := Short.StepLawFacts.prob α h0 h1
  have hf : Integrable f (stepLaw d α) := integrable_of_le _ .of_discrete hB
  rw [integral_countable hf]
  refine tsum_congr fun x => ?_
  rw [smul_eq_mul, Measure.real, Short.StepLawFacts.single, ENNReal.toReal_ofReal (h0 x)]

/-- What the statement assumes about the parameters. -/
structure Good (d : ℕ) (lam α r : ℝ) : Prop where
  lam_pos : 0 < lam
  r0 : 0 ≤ r
  r1 : r ≤ 1
  P0 : ∀ y : Site d, 0 ≤ stepP α y
  P1 : HasSum (fun x : Site d => stepP α x) 1

variable {lam α r : ℝ}

lemma Good.prob (g : Good d lam α r) : IsProbabilityMeasure (mu d lam α r) := by
  have := Short.MarkLaws.coin_prob g.r0 g.r1
  have := Short.MarkLaws.coin_prob (Short.MarkLaws.sOf_nonneg g.lam_pos) (Short.MarkLaws.sOf_lt_one g.lam_pos).le
  have := Short.StepLawFacts.prob α g.P0 g.P1
  unfold mu
  infer_instance

lemma integral_mark (g : Good d lam α r) {F : Mark d → ℝ} {B : ℝ} (hB : ∀ u, ‖F u‖ ≤ B) :
    ∫ u, F u ∂mu d lam α r = ∑' x : Site d, stepP α x *
      ∑ a : Bool, bern r a * ∑ b : Bool, bern (sOf lam) b * F (a, b, x) := by
  have := Short.MarkLaws.coin_prob g.r0 g.r1
  have hs0 := Short.MarkLaws.sOf_nonneg g.lam_pos
  have hs1 := (Short.MarkLaws.sOf_lt_one g.lam_pos).le
  have := Short.MarkLaws.coin_prob hs0 hs1
  have := Short.StepLawFacts.prob α g.P0 g.P1
  have := g.prob
  have hF : Integrable F (mu d lam α r) := integrable_of_le _ .of_discrete hB
  unfold mu at hF ⊢
  rw [integral_prod F hF]
  have e : ∀ a : Bool, ∫ v, F (a, v) ∂(coin (sOf lam)).prod (stepLaw d α)
      = ∫ x, (∑ b : Bool, bern (sOf lam) b * F (a, b, x)) ∂stepLaw d α := by
    intro a
    rw [integral_prod_symm _ (integrable_of_le _ .of_discrete fun v => hB (a, v))]
    exact integral_congr_ae (ae_of_all _ fun x => integral_coin hs0 hs1 _)
  have hi : ∀ a : Bool, Integrable
      (fun x => ∑ b : Bool, bern (sOf lam) b * F (a, b, x)) (stepLaw d α) := fun a =>
    integrable_finsetSum _ fun b _ =>
      (integrable_of_le _ .of_discrete fun x => hB (a, b, x)).const_mul _
  simp only [e]
  rw [integral_coin g.r0 g.r1]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun a _ => (hi a).const_mul _]
  refine integral_stepLaw g.P0 g.P1
    (B := ∑ a : Bool, ‖bern r a‖ * ∑ b : Bool, ‖bern (sOf lam) b‖ * B) fun x => ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_))
    (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

/-! ## One visit and the root -/

lemma emitSum_one (s : ℝ) (a : Bool) (g : Bool → Fin 3 → ℝ) :
    emitSum s 1 a g = ∑ b : Bool, bern s b * g b (kidsOf a b) := by
  refine Finset.sum_congr rfl fun b _ => ?_
  cases a <;> cases b <;> simp [binw, Fin.sum_univ_three, kidsOf] <;> exact .inl rfl

lemma visit_eq (g : Good d lam α r) (m : ℕ) {G : (ℕ → TCell (Site d)) → ℝ} {B : ℝ}
    (hB : ∀ t, ‖G t‖ ≤ B) (t : ℕ → TCell (Site d)) :
    visitBack (fun x : Site d => stepP α x) (sOf lam) r 1 h m G t
      = ∫ u, G (step h m t u) ∂mu d lam α r := by
  have := g.prob
  unfold visitBack
  by_cases hp : Present t m
  · rw [ite_eq_left hp, integral_mark g fun u => hB _]
    refine tsum_congr fun x => ?_
    simp only [step, ite_eq_left hp, cell, emitSum_one, RCLike.ofReal_real_eq_id, id]
    congr 1
    cases lastBitBack h t m (posOf t (m / 2) + x) with
    | none => simp [oldSum, bern]
    | some a =>
      simp only [oldSum, Option.getD_some, Option.isNone_some, Fintype.sum_bool (α := ℝ)]
      rw [show bern r true = r from rfl, show bern r false = 1 - r from rfl]
      ring
  · simp only [step, ite_eq_right hp, integral_const, probReal_univ, one_smul]

lemma root_eq (g : Good d lam α r) {F : (ℕ → TCell (Site d)) → ℝ} {B : ℝ} (hB : ∀ t, ‖F t‖ ≤ B) :
    (oldSum r none fun a _ => emitSum (sOf lam) 1 a fun b k =>
        F (Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩))
      = ∫ u, F (root u) ∂mu d lam α r := by
  rw [integral_mark g fun u => hB _]
  simp only [root]
  rw [tsum_mul_right, g.P1.tsum_eq, one_mul]
  simp [oldSum, emitSum_one, bern]

/-! ## The visits one after another -/

lemma run_congr (l : List ℕ) {ω ω' : List (Fin 2) → Mark d}
    (e : ∀ m ∈ l, ω (addr m) = ω' (addr m)) (t : ℕ → TCell (Site d)) :
    run h ω l t = run h ω' l t := by
  induction l generalizing t with
  | nil => rfl
  | cons m l ih =>
    show run h ω l (step h m t (ω (addr m))) = run h ω' l (step h m t (ω' (addr m)))
    rw [e m List.mem_cons_self, ih fun j hj => e j (List.mem_cons_of_mem _ hj)]

/-- A function of the marks at finitely many addresses is measurable. -/
lemma measurable_of_marks {β : Type*} [MeasurableSpace β] (l : List ℕ) (hl : ∀ m ∈ l, 1 ≤ m)
    (f : (List (Fin 2) → Mark d) → β)
    (hf : ∀ ω ω', (∀ m ∈ l, ω (addr m) = ω' (addr m)) → f ω = f ω') : Measurable f := by
  let ρ : (List (Fin 2) → Mark d) → (l.toFinset → Mark d) := fun ω m => ω (addr m.1)
  let σ : (l.toFinset → Mark d) → (List (Fin 2) → Mark d) := fun v w =>
    if hw : heap w ∈ l.toFinset then v ⟨heap w, hw⟩ else (false, false, 0)
  have e : f = (fun v => f (σ v)) ∘ ρ := by
    funext ω
    refine hf _ _ fun m hm => ?_
    have hh : heap (addr m) = m := heap_addr (hl m hm)
    have hm' : heap (addr m) ∈ l.toFinset := by rw [hh]; exact List.mem_toFinset.2 hm
    simp only [σ, ρ, dite_eq_left hm', hh]
  rw [e]
  have hρ : Measurable ρ := measurable_pi_iff.2 fun m => measurable_pi_apply (addr m.1)
  exact (Measurable.of_discrete).comp hρ

lemma measurePreserving_update_infinitePi {ι X : Type*} [DecidableEq ι] [MeasurableSpace X]
    (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)] (i : ι) :
    MeasurePreserving (fun q : (ι → X) × X => Function.update q.1 i q.2)
      ((Measure.infinitePi μ).prod (μ i)) (Measure.infinitePi μ) := by
  have hm : Measurable fun q : (ι → X) × X => Function.update q.1 i q.2 := measurable_update'
  refine ⟨hm, Measure.eq_infinitePi μ fun s t ht => ?_⟩
  rw [Measure.map_apply hm (.pi s.countable_toSet fun j _ => ht j)]
  have : (fun q : (ι → X) × X => Function.update q.1 i q.2) ⁻¹' Set.pi s t
      = Set.pi (s.erase i : Set ι) t ×ˢ (if i ∈ s then t i else Set.univ) := by
    ext ⟨x, a⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
    constructor
    · intro h
      refine ⟨fun j hj => ?_, ?_⟩
      · have := h j hj.2
        rwa [Function.update_of_ne hj.1] at this
      · split
        · rename_i hi
          simpa using h i hi
        · trivial
    · rintro ⟨h, ha⟩ j hj
      by_cases hji : j = i
      · subst hji
        rw [ite_eq_left hj] at ha
        simpa using ha
      · rw [Function.update_of_ne hji]
        exact h j ⟨hji, hj⟩
  rw [this, Measure.prod_prod, Measure.infinitePi_pi μ fun j _ => ht j]
  split
  · rename_i hi
    rw [mul_comm, Finset.mul_prod_erase s (fun j => μ j (t j)) hi]
  · rename_i hi
    rw [measure_univ, mul_one, Finset.erase_eq_of_notMem hi]

/-- The mark at one address can be drawn first. -/
lemma resample (g : Good d lam α r) (w : List (Fin 2)) {G : (List (Fin 2) → Mark d) → ℝ}
    (hG : Measurable G) {B : ℝ} (hB : ∀ ω, ‖G ω‖ ≤ B) :
    ∫ ω, G ω ∂markLaw d lam α r
      = ∫ u, (∫ ω, G (Function.update ω w u) ∂markLaw d lam α r) ∂mu d lam α r := by
  have := g.prob
  have mp := measurePreserving_update_infinitePi (fun _ : List (Fin 2) => mu d lam α r) w
  rw [← markLaw_eq] at mp
  have : IsProbabilityMeasure (markLaw d lam α r) := by
    rw [markLaw_eq]
    infer_instance
  conv_lhs => rw [← mp.map_eq]
  rw [integral_map mp.measurable.aemeasurable hG.aestronglyMeasurable]
  exact integral_prod_symm _ (integrable_of_le _ (hG.comp mp.measurable) fun q => hB _)

lemma visits_eq_integral (g : Good d lam α r) {G : (ℕ → TCell (Site d)) → ℝ} {B : ℝ}
    (hB : ∀ t, ‖G t‖ ≤ B) (l : List ℕ) (hl : ∀ m ∈ l, 1 ≤ m) (nd : l.Nodup)
    (t : ℕ → TCell (Site d)) :
    visitsBack (fun x : Site d => stepP α x) (sOf lam) r 1 h l G t
      = ∫ ω, G (run h ω l t) ∂markLaw d lam α r := by
  have := g.prob
  have : IsProbabilityMeasure (markLaw d lam α r) := by
    rw [markLaw_eq]
    infer_instance
  induction l generalizing t with
  | nil => simp [visitsBack, run]
  | cons m l ih =>
    have hl' : ∀ j ∈ l, 1 ≤ j := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have ih' := ih hl' nd.of_cons
    have hb : ∀ s, ‖visitsBack (fun x : Site d => stepP α x) (sOf lam) r 1 h l G s‖ ≤ B := by
      intro s
      rw [ih']
      simpa using norm_integral_le_of_norm_le_const (μ := markLaw d lam α r)
        (ae_of_all _ fun ω => hB (run h ω l s))
    have hmeas : Measurable fun ω : List (Fin 2) → Mark d => G (run h ω (m :: l) t) :=
      measurable_of_marks (m :: l) hl _ fun ω ω' e => by rw [run_congr _ e]
    rw [visitsBack, visit_eq g m hb, resample g (addr m) hmeas fun ω => hB _]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [ih']
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show _ = G (run h (Function.update ω (addr m) u) l
      (step h m t (Function.update ω (addr m) u (addr m))))
    rw [Function.update_self, run_congr (ω' := ω) l]
    intro j hj
    refine Function.update_of_ne (fun e => ?_) _ _
    have := congrArg heap e
    rw [heap_addr (hl' j hj), heap_addr (hl m List.mem_cons_self)] at this
    exact (List.nodup_cons.1 nd).1 (this ▸ hj)

/-! ## The visited addresses -/

lemma reach (ω : List (Fin 2) → Mark d) {N : ℕ} (hN : 1 ≤ N) :
    ∃ k, (explore h ω)^[k] ([], [([], 0)])
      = (doneL (tree h ω N) N, queueL ω (tree h ω N) N) := by
  induction N, hN using Nat.le_induction with
  | base =>
    refine ⟨1, ?_⟩
    have et : tree h ω 1 = root (ω []) := rfl
    have hp : Present (root (ω [])) 1 := present_one _
    have h0 : posOf (root (ω [])) 1 = 0 := posOf_one _
    have hc : root (ω []) 1 = ⟨0, (ω []).2.1, true, kidsOf (ω []).1 (ω []).2.1⟩ := by
      rw [root, Function.update_self]
    rw [Function.iterate_one, explore_cons ω [] [] 0 [] (ω []).1 rfl, et]
    refine Prod.ext ?_ ?_
    · show [_] = doneL _ 1
      rw [doneL, show List.range' 1 1 = [1] from rfl, List.filter_cons,
        ite_eq_left (decide_eq_true hp), List.filter_nil, List.reverse_singleton,
        List.map_singleton, addr_one, h0, hc]
    · show [] ++ _ = queueL ω _ 1
      rw [List.nil_append, queueL, show List.range' (1 + 1) (1 + 1) = List.range' (2 * 1) 2 from rfl,
        filter_children _ le_rfl hp, hc, List.map_map]
      dsimp only
      rw [val_kidsOf]
      refine List.map_congr_left fun i hi => ?_
      have hi2 : i < 2 := by
        have := List.mem_range.1 hi
        have := Bool.toNat_le (ω []).1
        omega
      simp only [Function.comp, addr_child le_rfl hi2, addr_one,
        show (2 * 1 + i) / 2 = 1 by omega, h0]
  | succ N hN ih =>
    obtain ⟨k, hk⟩ := ih
    by_cases hp : Present (tree h ω N) (N + 1)
    · exact ⟨k + 1, by rw [Function.iterate_succ_apply', hk, explore_present ω hN hp]⟩
    · obtain ⟨e1, e2⟩ := lists_absent ω hN hp
      exact ⟨k, by rw [hk, e1, e2]⟩

lemma mem_iterate (ω : List (Fin 2) → Mark d) (n : ℕ) (st : Exploration d) {v : Visit d}
    (hv : v ∈ st.1) : v ∈ ((explore h ω)^[n] st).1 := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    generalize (explore h ω)^[n] st = s at ih ⊢
    obtain ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩ := s
    · exact ih
    · simp only [explore]
      exact List.mem_cons_of_mem _ ih

/-- When all queued addresses are longer than `L`, no address of length `L` is visited later. -/
lemma old_of_short (ω : List (Fin 2) → Mark d) (st : Exploration d) (L : ℕ)
    (hq : ∀ q ∈ st.2, L < q.1.length) (n : ℕ) :
    (∀ q ∈ ((explore h ω)^[n] st).2, L < q.1.length) ∧
      ∀ v ∈ ((explore h ω)^[n] st).1, v ∈ st.1 ∨ L < v.addr.length := by
  induction n with
  | zero => exact ⟨hq, fun v hv => .inl hv⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    generalize (explore h ω)^[n] st = s at ih ⊢
    obtain ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩ := s
    · exact ih
    have hw : L < w.length := ih.1 (w, x) List.mem_cons_self
    simp only [explore]
    refine ⟨fun q hq' => ?_, fun v hv => ?_⟩
    · rcases List.mem_append.1 hq' with hr | hc
      · exact ih.1 q (List.mem_cons_of_mem _ hr)
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
        simp only [List.length_append, List.length_singleton]
        omega
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact .inr hw
      · exact ih.2 v hv

lemma visited_iff (ω : List (Fin 2) → Mark d) (w : List (Fin 2)) :
    Visited h ω w ↔ Present (tree h ω (2 ^ (w.length + 1) - 1)) (heap w) := by
  set N := 2 ^ (w.length + 1) - 1 with hN
  have h1 := one_le_heap w
  have hlog : Nat.log2 (heap w) = w.length := by rw [← length_addr h1, addr_heap]
  have hlt : heap w < 2 ^ (w.length + 1) := hlog ▸ Nat.lt_log2_self
  have h2 : 2 ≤ 2 ^ (w.length + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) 2
  obtain ⟨k, hk⟩ := reach (h := h) ω (N := N) (by omega)
  constructor
  · rintro ⟨n, v, hv, ha⟩
    have hvk : v ∈ (doneL (tree h ω N) N) := by
      have : v ∈ ((explore h ω)^[k] ([], [([], 0)])).1 := by
        rcases le_or_gt n k with hnk | hnk
        · rw [show k = (k - n) + n by omega, Function.iterate_add_apply]
          exact mem_iterate ω _ _ hv
        · rw [show n = (n - k) + k by omega, Function.iterate_add_apply] at hv
          refine ((old_of_short ω _ w.length (fun q hq => ?_) _).2 v hv).resolve_right
            (by rw [ha]; omega)
          rw [hk] at hq
          obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hq
          have hc' := (List.mem_range'_1.1 (List.mem_filter.1 hc).1).1
          have : w.length + 1 ≤ Nat.log2 c := (Nat.le_log2 (by omega)).2 (by omega)
          show w.length < (addr c).length
          rw [length_addr (by omega : 1 ≤ c)]
          omega
      rwa [hk] at this
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hvk
    obtain ⟨hjr, hjp⟩ := List.mem_filter.1 (List.mem_reverse.1 hj)
    rw [← ha]
    show Present _ (heap (addr j))
    rw [heap_addr (List.mem_range'_1.1 hjr).1]
    exact of_decide_eq_true hjp
  · intro hp
    refine ⟨k, ⟨addr (heap w), posOf (tree h ω N) (heap w), (tree h ω N (heap w)).bit⟩, ?_,
      addr_heap w⟩
    rw [hk]
    refine List.mem_map.2 ⟨heap w, List.mem_reverse.2 (List.mem_filter.2
      ⟨List.mem_range'_1.2 ⟨h1, by omega⟩, decide_eq_true hp⟩), rfl⟩

/-- The vertices of depth `m` are the addresses of length `m`. -/
lemma card_level (t : ℕ → TCell (Site d)) (m : ℕ) :
    ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (Present t)).card
      = (Finset.univ.filter fun w : Fin m → Fin 2 => Present t (heap (List.ofFn w))).card := by
  have hpm : 0 < 2 ^ m := by positivity
  refine (Finset.card_bij (fun w _ => heap (List.ofFn w)) (fun w hw => ?_) (fun w _ w' _ e => ?_)
    fun j hj => ?_).symm
  · have h1 := one_le_heap (List.ofFn w)
    have hlog : Nat.log2 (heap (List.ofFn w)) = m := by
      rw [← length_addr h1, addr_heap, List.length_ofFn]
    obtain ⟨h2, h3⟩ := (Nat.log2_eq_iff (by omega)).1 hlog
    exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h2, h3⟩, (Finset.mem_filter.1 hw).2⟩
  · exact List.ofFn_injective (by simpa only [addr_heap] using congrArg addr e)
  · obtain ⟨hjI, hjp⟩ := Finset.mem_filter.1 hj
    obtain ⟨h2, h3⟩ := Finset.mem_Ico.1 hjI
    have hj1 : 1 ≤ j := by omega
    have hlen : (addr j).length = m := by
      rw [length_addr hj1]
      exact (Nat.log2_eq_iff (by omega)).2 ⟨h2, h3⟩
    have e : List.ofFn (fun i : Fin m => (addr j)[i.1]'(by omega)) = addr j := by
      refine List.ext_getElem (by simp [hlen]) fun i _ _ => by simp
    refine ⟨fun i => (addr j)[i.1]'(by omega), ?_, ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [e, heap_addr hj1]; exact hjp⟩
    · show heap _ = j
      rw [e, heap_addr hj1]

lemma treeMark : TreeMarkPiece := by
  intro d h _ lam α r δ hlam hr hP m
  have g : Good d lam α r := ⟨hlam, hr.1, hr.2, hP.1, hP.2.1⟩
  have := g.prob
  have : IsProbabilityMeasure (markLaw d lam α r) := by
    rw [markLaw_eq]
    infer_instance
  set N := 2 ^ (m + 1) - 1 with hN
  have h2 : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) 2
  set l := List.range' 2 (2 ^ (m + 1) - 2) with hl
  have el : l = List.range' 2 (N - 1) := by rw [hl]; congr 1
  have hl1 : ∀ j ∈ l, 2 ≤ j := fun j hj => (List.mem_range'_1.1 hj).1
  set F : (ℕ → TCell (Site d)) → ℝ :=
    fun T => (((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (Present T)).card : ℝ) with hF
  have hB : ∀ T, ‖F T‖ ≤ ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).card : ℝ) := fun T => by
    rw [Real.norm_natCast]
    exact Nat.cast_le.2 (Finset.card_filter_le _ _)
  have htree : ∀ ω ω' : List (Fin 2) → Mark d, (∀ j ∈ 1 :: l, ω (addr j) = ω' (addr j)) →
      tree h ω N = tree h ω' N := by
    intro ω ω' e
    have e1 : ω [] = ω' [] := by simpa only [addr_one] using e 1 List.mem_cons_self
    unfold tree
    rw [← el, e1, run_congr l fun j hj => e j (List.mem_cons_of_mem _ hj)]
  have h1l : ∀ j ∈ 1 :: l, 1 ≤ j := by
    intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · exact le_rfl
    · exact (hl1 j hj).trans' one_le_two
  have hmeas : Measurable fun ω : List (Fin 2) → Mark d => F (tree h ω N) :=
    measurable_of_marks (1 :: l) h1l _ fun ω ω' e => by rw [htree ω ω' e]
  have hrun : ∀ u : Mark d,
      visitsBack (fun x : Site d => stepP α x) (sOf lam) r 1 h l F (root u)
        = ∫ ω, F (run h ω l (root u)) ∂markLaw d lam α r := fun u =>
    visits_eq_integral g hB l (fun j hj => (hl1 j hj).trans' one_le_two)
      List.nodup_range' _
  have hb : ∀ t, ‖visitsBack (fun x : Site d => stepP α x) (sOf lam) r 1 h l F t‖
      ≤ ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).card : ℝ) := fun t => by
    rw [visits_eq_integral g hB l (fun j hj => (hl1 j hj).trans' one_le_two) List.nodup_range']
    simpa using norm_integral_le_of_norm_le_const (μ := markLaw d lam α r)
      (ae_of_all _ fun ω => hB (run h ω l t))
  have main : depthMean (fun x : Site d => stepP α x) (sOf lam) r 1 h m
      = ∫ ω, F (tree h ω N) ∂markLaw d lam α r := by
    unfold depthMean
    rw [root_eq g hb, resample g [] hmeas fun ω => hB _]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [hrun]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show F (run h ω l (root u)) = F (tree h (Function.update ω [] u) N)
    unfold tree
    rw [← el, Function.update_self, run_congr (ω := Function.update ω [] u) (ω' := ω) l]
    intro j hj
    refine Function.update_of_ne (fun e => ?_) _ _
    have := congrArg heap e
    rw [heap_addr ((hl1 j hj).trans' one_le_two)] at this
    have h01 : heap [] = 1 := rfl
    have := hl1 j hj
    omega
  have hvis : ∀ (w : Fin m → Fin 2) (ω : List (Fin 2) → Mark d),
      Visited h ω (List.ofFn w) ↔ Present (tree h ω N) (heap (List.ofFn w)) := fun w ω => by
    rw [visited_iff, List.length_ofFn]
  have hset : ∀ w : Fin m → Fin 2,
      MeasurableSet {ω : List (Fin 2) → Mark d | Visited h ω (List.ofFn w)} := fun w => by
    simp only [hvis]
    exact measurableSet_setOfPred.2 (measurable_of_marks (1 :: l) h1l _ fun ω ω' e => by
      rw [htree ω ω' e])
  have eF : ∀ ω : List (Fin 2) → Mark d, F (tree h ω N)
      = ∑ w : Fin m → Fin 2, {ω | Visited h ω (List.ofFn w)}.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    simp only [hF]
    rw [card_level, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hp : Present (tree h ω N) (heap (List.ofFn w))
    · rw [ite_eq_left hp, Set.indicator_of_mem (show ω ∈ {ω | Visited h ω (List.ofFn w)} from
        (hvis w ω).2 hp), Nat.cast_one]
    · rw [ite_eq_right hp, Set.indicator_of_notMem (show ω ∉ {ω | Visited h ω (List.ofFn w)} from
        fun H => hp ((hvis w ω).1 H)), Nat.cast_zero]
  rw [main]
  simp only [eF]
  rw [integral_finsetSum _ fun w _ => (integrable_const (1 : ℝ)).indicator (hset w)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [integral_indicator_const _ (hset w), smul_eq_mul, mul_one]

end ArwLongrange.TreeMark

namespace ArwLongrange

theorem TreeMarkPiece_holds : TreeMarkPiece := TreeMark.treeMark

end ArwLongrange
