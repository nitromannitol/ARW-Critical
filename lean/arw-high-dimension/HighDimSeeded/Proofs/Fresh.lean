/-
The past after `j` releases is independent of the unused stacks.  The releases are determined by
the instructions below their own counts, so new stacks may be put in beyond these counts without
changing the past, and putting them in keeps the law of the environment.
-/
import ArwDensity.StackProb
import HighDimSeeded.UpperReturns
import HighDimSeeded.Proofs.ReleaseDet

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded

namespace Fresh

/-! ### Splicing two families of independent variables -/

section Splice

variable {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]

/-- Reading from a second independent family where `P` fails keeps the law. -/
lemma splice_flat {ι : Type*} [Countable ι] (P : ι → Prop) [DecidablePred P] (e : ι → ι)
    (he : ∀ i i', ¬P i → ¬P i' → e i = e i' → i = i') :
    MeasurePreserving (fun z : (ι → α) × (ι → α) => fun i => if P i then z.1 i else z.2 (e i))
      ((Measure.infinitePi fun _ : ι => ν).prod (Measure.infinitePi fun _ : ι => ν))
      (Measure.infinitePi fun _ : ι => ν) := by
  classical
  have hm : Measurable
      (fun z : (ι → α) × (ι → α) => fun i => if P i then z.1 i else z.2 (e i)) := by
    refine Measurable.of_eval fun i => ?_
    by_cases h : P i
    · simp only [h, ite_true]
      exact (measurable_pi_apply i).comp measurable_fst
    · simp only [h, ite_false]
      exact (measurable_pi_apply (e i)).comp measurable_snd
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  let t' : ι → Set α := fun k => ⋂ i, ⋂ (_ : i ∈ s), ⋂ (_ : ¬P i), ⋂ (_ : e i = k), t i
  have ht'm : ∀ k, MeasurableSet (t' k) := fun k =>
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => ht i
  have ht' : ∀ i ∈ s, ¬P i → t' (e i) = t i := by
    intro i hi hP
    ext a
    simp only [t', Set.mem_iInter]
    refine ⟨fun h => h i hi hP rfl, fun ha i' _ hP' hee => ?_⟩
    rwa [he i' i hP' hP hee]
  have hpre : (fun z : (ι → α) × (ι → α) => fun i => if P i then z.1 i else z.2 (e i)) ⁻¹'
        Set.pi s t
      = (Set.pi (s.filter P) t) ×ˢ (Set.pi ((s.filter fun i => ¬P i).image e) t') := by
    ext z
    constructor
    · intro h
      refine ⟨fun i hi => ?_, fun k hk => ?_⟩
      · obtain ⟨hi, hP⟩ := Finset.mem_filter.1 hi
        have := h i hi
        simpa [hP] using this
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
        obtain ⟨hi, hP⟩ := Finset.mem_filter.1 hi
        rw [ht' i hi hP]
        simpa [hP] using h i hi
    · rintro ⟨h1, h2⟩ i hi
      by_cases hP : P i
      · simpa [hP] using h1 i (Finset.mem_filter.2 ⟨hi, hP⟩)
      · have := h2 (e i) (Finset.mem_image_of_mem e (Finset.mem_filter.2 ⟨hi, hP⟩))
        rw [ht' i hi hP] at this
        simpa [hP] using this
  have hinj : Set.InjOn e (s.filter fun i => ¬P i) := fun i hi i' hi' h =>
    he i i' (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hi').2 h
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i), hpre,
    Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht i),
    Measure.infinitePi_pi _ (fun k _ => ht'm k), Finset.prod_image hinj,
    ← Finset.prod_filter_mul_prod_filter_not s P]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  obtain ⟨hi, hP⟩ := Finset.mem_filter.1 hi
  rw [ht' i hi hP]

/-- The stack `f` below the counts `c`, then the stack `g`. -/
def splice {W : Type*} (c : W → ℕ) (f g : W → ℕ → α) : W → ℕ → α :=
  fun x i => if i < c x then f x i else g x (i - c x)

private lemma splice_mp {W : Type*} [Countable W] (c : W → ℕ) :
    MeasurePreserving (fun z : (W → ℕ → α) × (W → ℕ → α) => splice c z.1 z.2)
      ((Measure.infinitePi fun _ : W => Measure.infinitePi fun _ : ℕ => ν).prod
        (Measure.infinitePi fun _ : W => Measure.infinitePi fun _ : ℕ => ν))
      (Measure.infinitePi fun _ : W => Measure.infinitePi fun _ : ℕ => ν) := by
  have hcur : MeasurePreserving (MeasurableEquiv.curry W ℕ α)
      (Measure.infinitePi fun _ : W × ℕ => ν)
      (Measure.infinitePi fun _ : W => Measure.infinitePi fun _ : ℕ => ν) :=
    ⟨(MeasurableEquiv.curry W ℕ α).measurable, Measure.infinitePi_map_curry fun _ _ => ν⟩
  have flat := splice_flat ν (fun q : W × ℕ => q.2 < c q.1) (fun q => (q.1, q.2 - c q.1)) (by
    rintro ⟨x, i⟩ ⟨x', i'⟩ h h' heq
    simp only [Prod.mk.injEq] at h h' heq
    obtain ⟨rfl, h2⟩ := heq
    exact Prod.ext rfl (show i = i' by omega))
  exact hcur.comp (flat.comp ((hcur.symm _).prod (hcur.symm _)))

end Splice

lemma comm4 {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace D] (μ : Measure A) (ν : Measure B) (ρ : Measure C) (σ : Measure D)
    [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite σ] :
    MeasurePreserving (fun z : (A × B) × (C × D) => ((z.1.1, z.2.1), (z.1.2, z.2.2)))
      ((μ.prod ν).prod (ρ.prod σ)) ((μ.prod ρ).prod (ν.prod σ)) := by
  have h1 := measurePreserving_prodAssoc μ ν (ρ.prod σ)
  have h2 := (MeasurePreserving.id μ).prod ((measurePreserving_prodAssoc ν ρ σ).symm _)
  have h3 := (MeasurePreserving.id μ).prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := ρ)).prod (MeasurePreserving.id σ))
  have h4 := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc ρ ν σ)
  have h5 := (measurePreserving_prodAssoc μ ρ (ν.prod σ)).symm _
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

/-! ### The walk depends on what it reads -/

variable {d : ℕ}

/-- `κ'` has the sleepers of `κ` and its stacks below the counts `c`. -/
private def Agree (κ κ' : KEnv d) (c : Site d → ℕ) : Prop :=
  κ'.1.1 = κ.1.1 ∧ ∀ x i, i < c x → κ'.1.2 x i = κ.1.2 x i ∧ κ'.2 x i = κ.2 x i

private lemma Agree.symm {κ κ' : KEnv d} {c : Site d → ℕ} (h : Agree κ κ' c) : Agree κ' κ c :=
  ⟨h.1.symm, fun x i hi => ⟨(h.2 x i hi).1.symm, (h.2 x i hi).2.symm⟩⟩

private lemma run_congr {κ κ' : KEnv d} {c : Site d → ℕ} (h : Agree κ κ' c) (q : List (Site d))
    (hq : ∀ x, q.count x ≤ c x) :
    runListK nbr (δ₀ d) κ' q = runListK nbr (δ₀ d) κ q :=
  RunK.run_congr h.1 q fun y j hj => h.2 y j (hj.trans_le (hq y))

private lemma run_pre {κ κ' : KEnv d} {c : Site d → ℕ} (h : Agree κ κ' c) {p q : List (Site d)}
    (hp : p <+: q) (hq : ∀ x, q.count x ≤ c x) :
    runListK nbr (δ₀ d) κ' p = runListK nbr (δ₀ d) κ p :=
  run_congr h p fun x => le_trans (hp.sublist.count_le x) (hq x)

private lemma chain_congr {κ κ' : KEnv d} {c : Site d → ℕ} (h : Agree κ κ' c) (v : Site d) :
    ∀ j q, (∀ x, q.count x ≤ c x) → RelChain v κ j q → RelChain v κ' j q := by
  intro j
  induction j with
  | zero =>
    intro q hq hc
    refine ⟨fun k hk => ?_, fun x hx => ?_⟩
    · rw [run_pre h (List.take_prefix k q) hq]
      exact hc.1 k hk
    · rw [run_pre h List.prefix_rfl hq]
      exact hc.2 x hx
  | succ j ih =>
    rintro q hq ⟨q₀, l, h0, hh, rfl, hs, hst⟩
    have h0q : q₀ <+: q₀ ++ v :: l := List.prefix_append _ _
    have hrel : ∀ p, p <+: q₀ ++ v :: l → relSt κ' p = relSt κ p := fun p hp => by
      unfold relSt
      rw [run_pre h hp hq]
    refine ⟨q₀, l, ih q₀ (fun x => le_trans (h0q.sublist.count_le x) (hq x)) h0,
      by rw [hrel q₀ h0q]; exact hh, rfl, fun k hk => ?_, fun x hx => ?_⟩
    · rw [hrel _ ((List.prefix_append_right_inj q₀).2
        (List.cons_prefix_cons.2 ⟨rfl, List.take_prefix k l⟩))]
      exact hs k hk
    · rw [run_pre h List.prefix_rfl hq]
      exact hst x hx

/-! ### Chains of releases -/

private lemma ext_spec {κ : KEnv d} (hb : WalkBounded κ) (v : Site d) (q : List (Site d))
    (hq : LegalK nbr (δ₀ d) κ q) :
    ∃ l : List (Site d), relExt {v} κ q = q ++ l ∧
      (∀ (k : ℕ) (hk : k < l.length),
        keepsW {v} l[k] < actives ((runListK nbr (δ₀ d) κ (q ++ l.take k)).1 l[k])) ∧
      ∀ x, actives ((runListK nbr (δ₀ d) κ (q ++ l)).1 x) ≤ keepsW {v} x := by
  obtain ⟨N, hN⟩ := hb
  have hex := RunK.exists_ext (keepsW {v}) N hN q hq
  refine ⟨hex.choose, ?_, hex.choose_spec.1, hex.choose_spec.2⟩
  unfold relExt
  rw [dite_eq_left hex]

private lemma zero_chain {κ : KEnv d} (hb : WalkBounded κ) (v : Site d) :
    RelChain v κ 0 (relList v κ 0) := by
  obtain ⟨l, e, h1, h2⟩ := ext_spec hb v [] (fun k hk => absurd hk (by simp))
  have e' : relList v κ 0 = l := by simpa using (show relList v κ 0 = [] ++ l from e)
  rw [e']
  exact ⟨fun k hk => ⟨Set.mem_univ _, by simpa using h1 k hk⟩, fun x _ => by simpa using h2 x⟩

private lemma succ_chain {κ : KEnv d} (hb : WalkBounded κ) (v : Site d) (j : ℕ)
    (q : List (Site d)) (hc : RelChain v κ j q) (hh : 0 < actives (relSt κ q v)) :
    RelChain v κ (j + 1) (relExt {v} κ (q ++ [v])) := by
  obtain ⟨l, e, h1, h2⟩ := ext_spec hb v (q ++ [v]) (RunK.legalK_snoc (relChain_legal v j q hc) hh)
  rw [e]
  refine ⟨q, l, hc, hh, by simp, fun k hk => ?_, fun x _ => h2 x⟩
  rw [show q ++ v :: l.take k = q ++ [v] ++ l.take k by simp]
  exact h1 k hk

/-- `q` is a chain of at most `j` releases which is complete: it has `j` or `v` is not held. -/
private def Cond (v : Site d) (j : ℕ) (κ : KEnv d) (q : List (Site d)) : Prop :=
  ∃ i, i ≤ j ∧ RelChain v κ i q ∧ (i = j ∨ ¬0 < actives (relSt κ q v))

private lemma rel_cond {κ : KEnv d} (hb : WalkBounded κ) (v : Site d) :
    ∀ j, Cond v j κ (relList v κ j) := by
  intro j
  induction j with
  | zero => exact ⟨0, le_rfl, zero_chain hb v, Or.inl rfl⟩
  | succ j ih =>
    obtain ⟨i, hi, hc, hor⟩ := ih
    have hdef : relList v κ (j + 1)
        = if 0 < actives ((runListK nbr (δ₀ d) κ (relList v κ j)).1 v) then
            relExt {v} κ (relList v κ j ++ [v]) else relList v κ j := rfl
    by_cases hh : 0 < actives ((runListK nbr (δ₀ d) κ (relList v κ j)).1 v)
    · have hij : i = j := hor.resolve_right (not_not_intro hh)
      rw [hdef, ite_eq_left hh]
      exact ⟨j + 1, le_rfl, succ_chain hb v j _ (hij ▸ hc) hh, Or.inl rfl⟩
    · rw [hdef, ite_eq_right hh]
      exact ⟨i, by omega, hc, Or.inr hh⟩

private lemma chain_down {κ : KEnv d} (v : Site d) :
    ∀ i q, RelChain v κ i q → ∀ k < i,
      ∃ q₀, q₀ <+: q ∧ RelChain v κ k q₀ ∧ 0 < actives (relSt κ q₀ v) := by
  intro i
  induction i with
  | zero => intro q _ k hk; omega
  | succ i ih =>
    rintro q ⟨q₀, l, h0, hh, rfl, _, _⟩ k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · obtain ⟨p, hp, hc, hp'⟩ := ih q₀ h0 k hk
      exact ⟨p, hp.trans (List.prefix_append _ _), hc, hp'⟩
    · exact ⟨q₀, List.prefix_append _ _, h0, hh⟩

private lemma cond_unique (leastW : LeastWStmt) {κ : KEnv d} (hb : WalkBounded κ) (v : Site d)
    (j : ℕ) (q q' : List (Site d)) (h : Cond v j κ q) (h' : Cond v j κ q') :
    runListK nbr (δ₀ d) κ q = runListK nbr (δ₀ d) κ q' := by
  have huniq := (ReleaseDetStmt_holds leastW d κ hb v).2.1
  obtain ⟨i, hi, hc, hor⟩ := h
  obtain ⟨i', hi', hc', hor'⟩ := h'
  have key : ∀ (a b : ℕ) (p p' : List (Site d)), a < b → b ≤ j → RelChain v κ a p →
      (a = j ∨ ¬0 < actives (relSt κ p v)) → RelChain v κ b p' → False := by
    intro a b p p' hab hbj hp hor hp'
    obtain ⟨p₀, _, hc₀, hh⟩ := chain_down v b p' hp' a hab
    rw [(huniq a p₀ p hc₀ hp).2] at hh
    rcases hor with h | h
    · omega
    · exact h hh
  have hii : i = i' := by
    rcases Nat.lt_trichotomy i i' with h | h | h
    · exact (key i i' q q' h hi' hc hor hc').elim
    · exact h
    · exact (key i' i q' q h hi hc' hor' hc).elim
  subst hii
  have := huniq i q q' hc hc'
  refine Prod.ext this.2 ?_
  funext x
  rw [RunK.run_count, RunK.run_count]
  exact this.1 x

/-- The past after `j` releases is determined by what was read. -/
private lemma past_congr (leastW : LeastWStmt) {κ κ' : KEnv d} (hb : WalkBounded κ)
    (hb' : WalkBounded κ') (v : Site d) (j : ℕ) (h : Agree κ κ' (relCount v κ j)) :
    relCount v κ' j = relCount v κ j ∧ kPast v κ' j = kPast v κ j := by
  have hrc : relCount v κ j = fun x => (relList v κ j).count x := funext (RunK.run_count _)
  have h' : Agree κ κ' (fun x => (relList v κ j).count x) := hrc ▸ h
  have hrun : runListK nbr (δ₀ d) κ' (relList v κ j)
      = runListK nbr (δ₀ d) κ (relList v κ j) := run_congr h' _ fun _ => le_rfl
  have hc : Cond v j κ' (relList v κ j) := by
    obtain ⟨i, hi, hc, hor⟩ := rel_cond hb v j
    refine ⟨i, hi, chain_congr h' v i _ (fun _ => le_rfl) hc, ?_⟩
    unfold relSt at hor ⊢
    rwa [hrun]
  have hD : runListK nbr (δ₀ d) κ' (relList v κ' j)
      = runListK nbr (δ₀ d) κ (relList v κ j) := by
    rw [cond_unique leastW hb' v j _ _ (rel_cond hb' v j) hc, hrun]
  have hcnt : relCount v κ' j = relCount v κ j := congrArg Prod.snd hD
  refine ⟨hcnt, ?_⟩
  have hu : kUsed κ' (relCount v κ j) = kUsed κ (relCount v κ j) := by
    funext x i
    unfold kUsed
    split_ifs with hi
    · rw [(h.2 x i hi).1, (h.2 x i hi).2]
    · rfl
  unfold kPast
  rw [hD, h.1, hcnt, hu]

/-! ### Measurability -/

local instance optNat : MeasurableSpace (Option ℕ) := ⊤

local instance optIns (d : ℕ) : MeasurableSpace (Option (Instr d × Bool)) := ⊤

local instance insSingleton (d : ℕ) : MeasurableSingletonClass (Instr d) := ⟨fun _ => trivial⟩

private lemma meas_run (l : List (Site d)) :
    ∀ x, Measurable fun κ : KEnv d => (runListK nbr (δ₀ d) κ l).1 x :=
  fun x => (measurable_pi_apply x).comp (RunK.measurable_run l)

private lemma meas_lt (n : ℕ) (l : List (Site d)) (z : Site d) :
    Measurable fun κ : KEnv d => n < actives ((runListK nbr (δ₀ d) κ l).1 z) :=
  (measurable_from_top (f := fun o => n < actives o)).comp (meas_run l z)

private lemma meas_le (n : ℕ) (l : List (Site d)) (z : Site d) :
    Measurable fun κ : KEnv d => actives ((runListK nbr (δ₀ d) κ l).1 z) ≤ n :=
  (measurable_from_top (f := fun o => actives o ≤ n)).comp (meas_run l z)

private lemma meas_chain (v : Site d) :
    ∀ i q, Measurable fun κ : KEnv d => RelChain v κ i q := by
  intro i
  induction i with
  | zero =>
    intro q
    exact (Measurable.forall fun _ => Measurable.forall fun _ =>
        measurable_const.and (meas_lt _ _ _)).and
      (Measurable.forall fun _ => Measurable.forall fun _ => meas_le _ _ _)
  | succ i ih =>
    intro q
    exact Measurable.exists fun q₀ => Measurable.exists fun _ => (ih q₀).and
      ((meas_lt 0 q₀ v).and (measurable_const.and
        ((Measurable.forall fun _ => Measurable.forall fun _ => meas_lt _ _ _).and
          (Measurable.forall fun _ => Measurable.forall fun _ => meas_le _ _ _))))

private lemma meas_cond (v : Site d) (j : ℕ) (q : List (Site d)) :
    Measurable fun κ : KEnv d => Cond v j κ q :=
  Measurable.exists fun i => measurable_const.and
    ((meas_chain v i q).and (measurable_const.or (meas_lt 0 q v).not))

private lemma meas_shift (c : Site d → ℕ) : Measurable fun κ : KEnv d => kShift κ c :=
  (Measurable.of_eval fun x => Measurable.of_eval fun _ =>
      (measurable_pi_apply _).comp ((measurable_pi_apply x).comp
        (measurable_snd.comp measurable_fst))).prodMk
    (Measurable.of_eval fun x => Measurable.of_eval fun _ =>
      (measurable_pi_apply _).comp ((measurable_pi_apply x).comp measurable_snd))

/-- The past and the unused stacks, read off from the list `q`. -/
private noncomputable def readOff (q : List (Site d)) (κ : KEnv d) :=
  ((runListK nbr (δ₀ d) κ q, κ.1.1, kUsed κ (fun x => q.count x)),
    kShift κ (fun x => q.count x))

private lemma meas_readOff (q : List (Site d)) : Measurable (readOff q) := by
  have hrun : Measurable fun κ : KEnv d => runListK nbr (δ₀ d) κ q := by
    have e : (fun κ : KEnv d => runListK nbr (δ₀ d) κ q)
        = fun κ => ((runListK nbr (δ₀ d) κ q).1, fun x => q.count x) :=
      funext fun κ => Prod.ext rfl (funext (RunK.run_count q))
    rw [e]
    exact (Measurable.of_eval (meas_run q)).prodMk measurable_const
  have hused : Measurable fun κ : KEnv d => kUsed κ (fun x => q.count x) := by
    refine Measurable.of_eval fun x => Measurable.of_eval fun i => ?_
    by_cases h : i < q.count x
    · simp only [kUsed, h, ite_true]
      exact (measurable_of_countable (some : Instr d × Bool → Option (Instr d × Bool))).comp
        (((measurable_pi_apply _).comp ((measurable_pi_apply x).comp
            (measurable_snd.comp measurable_fst))).prodMk
          ((measurable_pi_apply _).comp ((measurable_pi_apply x).comp measurable_snd)))
    · simp only [kUsed, h, ite_false]
      exact measurable_const
  exact (hrun.prodMk ((measurable_fst.comp measurable_fst).prodMk hused)).prodMk (meas_shift _)

end Fresh

open Fresh

theorem FreshStmt_holds : FreshStmt := by
  intro leastW _ d lam r p hd hlam hr _ hbd v j
  let _ : MeasurableSpace (Option ℕ) := ⊤
  let _ : MeasurableSpace (Option (Instr d × Bool)) := ⊤
  have : IsProbabilityMeasure (instrLaw d lam) := isProbabilityMeasure_instrLaw d lam hd hlam
  have := RunK.isProb_coin hr
  have : IsProbabilityMeasure (lawK d lam r p) := RunK.isProb_lawKV hd hlam hr
  have : IsProbabilityMeasure (stackLaw d lam p) := by
    unfold stackLaw
    infer_instance
  obtain ⟨e, he⟩ := exists_surjective_nat (List (Site d))
  have hex : ∀ κ : KEnv d, ∃ n, Cond v j κ (e n) ∨ ∀ q, ¬Cond v j κ q := fun κ => by
    by_cases h : ∃ q, Cond v j κ q
    · obtain ⟨q, hq⟩ := h
      obtain ⟨n, rfl⟩ := he q
      exact ⟨n, Or.inl hq⟩
    · exact ⟨0, Or.inr fun q hq => h ⟨q, hq⟩⟩
  classical
  -- a measurable choice of a complete chain
  let N : KEnv d → ℕ := fun κ => Nat.find (hex κ)
  have hN : Measurable N := measurable_find hex fun n => measurableSet_setOfPred.2
    ((meas_cond v j (e n)).or (Measurable.forall fun q => (meas_cond v j q).not))
  let g := fun κ => readOff (e (N κ)) κ
  have hg : Measurable g := by
    have : Measurable fun z : KEnv d × ℕ => readOff (e z.2) z.1 :=
      measurable_from_prod_countable_left fun n => meas_readOff (e n)
    exact this.comp (measurable_id.prodMk hN)
  have hgood : ∀ κ : KEnv d, WalkBounded κ →
      g κ = (kPast v κ j, kShift κ (relCount v κ j)) ∧
        (fun x => (e (N κ)).count x) = relCount v κ j := by
    intro κ hb
    have hr := rel_cond hb v j
    have hc : Cond v j κ (e (N κ)) := (Nat.find_spec (hex κ)).resolve_right fun h => h _ hr
    have hrun := cond_unique leastW hb v j _ _ hc hr
    have hrc : relCount v κ j = fun x => (relList v κ j).count x := funext (RunK.run_count _)
    have hcnt : (fun x => (e (N κ)).count x) = fun x => (relList v κ j).count x := by
      funext x
      have := congrFun (congrArg Prod.snd hrun) x
      rwa [RunK.run_count, RunK.run_count] at this
    refine ⟨?_, hcnt.trans hrc.symm⟩
    simp only [g, readOff, kPast, hrc, hcnt, hrun]
  have hae : (fun κ => (kPast v κ j, kShift κ (relCount v κ j))) =ᵐ[lawK d lam r p] g :=
    hbd.mono fun κ hb => (hgood κ hb).1.symm
  refine ⟨⟨g, hg, hae⟩, ?_⟩
  have hpast : (fun κ => kPast v κ j) =ᵐ[lawK d lam r p] fun κ => (g κ).1 :=
    hae.fun_comp Prod.fst
  rw [Measure.map_congr hae, Measure.map_congr hpast]
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply hg (hs.prod ht), Measure.map_apply hg.fst hs]
  -- split by the value of the counts
  let cnt : KEnv d → Site d → ℕ := fun κ x => (e (N κ)).count x
  let T : Set (Site d → ℕ) := Set.range fun q : List (Site d) => fun x => q.count x
  have hT : T.Countable := Set.countable_range _
  let A : (Site d → ℕ) → Set (KEnv d) := fun c => {κ | cnt κ = c ∧ (g κ).1 ∈ s}
  have hcntm : ∀ c, MeasurableSet {κ | cnt κ = c} := fun c =>
    hN (MeasurableSet.of_discrete (s := {n | (fun x => (e n).count x) = c}))
  have hA : ∀ c, MeasurableSet (A c) := fun c => (hcntm c).inter (hg.fst hs)
  have hsh : ∀ c, MeasurableSet ((fun κ : KEnv d => kShift κ c) ⁻¹' t) := fun c =>
    meas_shift c ht
  have e1 : g ⁻¹' (s ×ˢ t) = ⋃ c ∈ T, A c ∩ (fun κ => kShift κ c) ⁻¹' t := by
    ext κ
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨cnt κ, ⟨e (N κ), rfl⟩, ⟨rfl, h1⟩, h2⟩
    · rintro ⟨c, _, ⟨hc, h1⟩, h2⟩
      subst hc
      exact ⟨h1, h2⟩
  have e2 : (fun κ => (g κ).1) ⁻¹' s = ⋃ c ∈ T, A c := by
    ext κ
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro h1
      exact ⟨cnt κ, ⟨e (N κ), rfl⟩, rfl, h1⟩
    · rintro ⟨c, _, _, h1⟩
      exact h1
  have hdis : T.PairwiseDisjoint A := fun c _ c' _ h =>
    Set.disjoint_left.2 fun κ h1 h2 => h (h1.1.symm.trans h2.1)
  rw [e1, e2, measure_biUnion hT (hdis.mono fun c => Set.inter_subset_left)
      (fun c _ => (hA c).inter (hsh c)),
    measure_biUnion hT hdis (fun c _ => hA c), ← ENNReal.tsum_mul_right]
  refine tsum_congr fun ⟨c, _⟩ => ?_
  -- new stacks put in beyond the counts `c`
  let Φ : KEnv d × ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) → KEnv d := fun z =>
    ((z.1.1.1, splice c z.1.1.2 z.2.1), splice c z.1.2 z.2.2)
  have hΦ : MeasurePreserving Φ ((lawK d lam r p).prod (stackLaw d lam p)) (lawK d lam r p) := by
    let S := Measure.infinitePi fun _ : Site d => coin r
    let MI := Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam
    let MB := Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => coin01 p
    have h1 := comm4 (S.prod MI) MB MI MB
    have h2 := (measurePreserving_prodAssoc S MI MI).prod (MeasurePreserving.id (MB.prod MB))
    have h3 := ((MeasurePreserving.id S).prod (splice_mp (instrLaw d lam) c)).prod
      (splice_mp (coin01 p) c)
    exact h3.comp (h2.comp h1)
  have hae2 : ∀ᵐ z ∂(lawK d lam r p).prod (stackLaw d lam p),
      WalkBounded z.1 ∧ WalkBounded (Φ z) :=
    (measurePreserving_fst.quasiMeasurePreserving.ae hbd).and (hΦ.quasiMeasurePreserving.ae hbd)
  have hAB : ∀ κ : KEnv d, WalkBounded κ →
      (κ ∈ A c ↔ relCount v κ j = c ∧ kPast v κ j ∈ s) := fun κ hb => by
    show (cnt κ = c ∧ (g κ).1 ∈ s) ↔ _
    rw [(hgood κ hb).1, show cnt κ = relCount v κ j from (hgood κ hb).2]
  have key : ∀ κ κ' : KEnv d, WalkBounded κ → WalkBounded κ' → Agree κ κ' c →
      (κ' ∈ A c ↔ κ ∈ A c) := by
    intro κ κ' hb hb' h
    rw [hAB κ' hb', hAB κ hb]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨a, b⟩ := past_congr leastW hb' hb v j (h1.symm ▸ h.symm)
      exact ⟨a.trans h1, by rw [b]; exact h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨a, b⟩ := past_congr leastW hb hb' v j (h1.symm ▸ h)
      exact ⟨a.trans h1, by rw [b]; exact h2⟩
  have hagree : ∀ z, Agree z.1 (Φ z) c := fun z =>
    ⟨rfl, fun x i hi => by constructor <;> simp only [Φ, splice, hi, ite_true]⟩
  have hnew : ∀ z, kShift (Φ z) c = z.2 := fun z => by
    refine Prod.ext (funext fun x => funext fun i => ?_) (funext fun x => funext fun i => ?_)
    all_goals simp [kShift, Φ, splice]
  have hpre : (Φ ⁻¹' (A c ∩ (fun κ => kShift κ c) ⁻¹' t) :
        Set (KEnv d × ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool))))
      =ᵐ[(lawK d lam r p).prod (stackLaw d lam p)] (A c ×ˢ t) := by
    refine Filter.eventuallyEqSet_iff.2 (hae2.mono fun z hz => ?_)
    show (Φ z ∈ A c ∧ kShift (Φ z) c ∈ t) ↔ (z.1 ∈ A c ∧ z.2 ∈ t)
    rw [hnew z, key z.1 (Φ z) hz.1 hz.2 (hagree z)]
  show (lawK d lam r p) (A c ∩ (fun κ => kShift κ c) ⁻¹' t) = lawK d lam r p (A c) * _
  rw [← hΦ.measure_preimage ((hA c).inter (hsh c)).nullMeasurableSet, measure_congr hpre,
    Measure.prod_prod]

end ArwHighDim.Seeded
