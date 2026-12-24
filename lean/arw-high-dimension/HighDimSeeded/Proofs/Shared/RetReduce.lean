import HighDimSeeded.Proofs.LeastW
import HighDimSeeded.Proofs.ReleaseDet
import HighDimSeeded.Proofs.Shared.RunK
import HighDimSeeded.UpperReturns
import ArwDensity.StackProb

/-!
The step shared by the statements on returns (`d4:lem:expansion`, l.253-266): a return after `j`
releases at `v` is a return from the state reached by these releases, read on the unused stacks.
Main statements: `retAt_iff`, `held_iff_heldState`, `held_zero_iff_visited` and, for the law,
`real_past_fresh` and `real_held_fresh_le`.
-/

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace RetReduce

variable {d : ℕ}

/-! ## Legal lists -/

/-- The extension of a legal list is legal and leaves at each site no more than it may keep. -/
private lemma relExt_spec {κ : KEnv d} (hκ : WalkBounded κ) (H : Set (Site d))
    (q : List (Site d)) (hq : LegalK nbr (δ₀ d) κ q) :
    LegalK nbr (δ₀ d) κ (relExt H κ q) ∧
      ∀ x, actives (relSt κ (relExt H κ q) x) ≤ keepsW H x := by
  obtain ⟨N, hN⟩ := hκ
  have hex := RunK.exists_ext (keepsW H) N hN q hq
  unfold relExt relSt
  rw [dite_eq_left hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  refine ⟨?_, h2⟩
  exact RunK.steps_append (R := fun p x => 0 < actives ((runListK nbr (δ₀ d) κ p).1 x)) hq
    fun k hk => lt_of_le_of_lt (Nat.zero_le _) (h1 k hk)

/-- The chosen list after `j` releases is legal and leaves at each site no more than it may
keep. -/
lemma relList_spec {κ : KEnv d} (hκ : WalkBounded κ) (v : Site d) (j : ℕ) :
    LegalK nbr (δ₀ d) κ (relList v κ j) ∧
      ∀ x, actives (relSt κ (relList v κ j) x) ≤ keepsW {v} x := by
  induction j with
  | zero =>
    exact relExt_spec hκ {v} [] fun k hk => absurd hk (by simp)
  | succ j ih =>
    simp only [relList]
    split_ifs with h
    · refine relExt_spec hκ {v} _ ?_
      refine RunK.steps_append (R := fun p x => 0 < actives ((runListK nbr (δ₀ d) κ p).1 x))
        ih.1 fun k hk => ?_
      have hk0 : k = 0 := by simpa using hk
      subst hk0
      simpa using h
    · exact ih

/-! ## Deterministic part -/

/-- Every site of `l` has an active particle when its turn comes, from the state `η` with the
stacks `ξ`. -/
def LegalFrom (η : Site d → Option ℕ)
    (ξ : (Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) (l : List (Site d)) : Prop :=
  ∀ (k : ℕ) (hk : k < l.length), 0 < actives ((runFrom η ξ (l.take k)).1 l[k])

theorem retFrom_iff (η : Site d → Option ℕ)
    (ξ : (Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) (v : Site d) (S : Set (Site d)) :
    RetFrom η ξ v S ↔ ∃ l : List (Site d), (∀ x ∈ l, x ∈ S) ∧ LegalFrom η ξ (v :: l) ∧
      0 < actives ((runFrom η ξ (v :: l)).1 v) :=
  Iff.rfl

/-- Toppling `q ++ l` is toppling `l` from the state after `q`, with the stacks shifted. -/
theorem run_append (κ : KEnv d) (q l : List (Site d)) :
    (runListK nbr (δ₀ d) κ (q ++ l)).1
        = (runFrom (relSt κ q) (kShift κ (runListK nbr (δ₀ d) κ q).2) l).1 ∧
      ∀ x, (runListK nbr (δ₀ d) κ (q ++ l)).2 x = (runListK nbr (δ₀ d) κ q).2 x
        + (runFrom (relSt κ q) (kShift κ (runListK nbr (δ₀ d) κ q).2) l).2 x := by
  have e := RunK.foldl_shift (nxt := nbr) (κ := κ) (fun _ => false) (runListK nbr (δ₀ d) κ q).2 l
    (runListK nbr (δ₀ d) κ q).1 (fun _ => 0)
  simp only [add_zero, Prod.mk.eta] at e
  have e' : runListK nbr (δ₀ d) κ (q ++ l)
      = l.foldl (toppleK nbr κ) (runListK nbr (δ₀ d) κ q) := by
    simp only [runListK, List.foldl_append]
  rw [e', e]
  exact ⟨rfl, fun _ => rfl⟩

theorem legalK_append_iff (κ : KEnv d) (q l : List (Site d)) :
    LegalK nbr (δ₀ d) κ (q ++ l) ↔ LegalK nbr (δ₀ d) κ q ∧
      LegalFrom (relSt κ q) (kShift κ (runListK nbr (δ₀ d) κ q).2) l := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have := h k (by rw [List.length_append]; omega)
      rwa [List.take_append_of_le_length hk.le, List.getElem_append_left hk] at this
    · have := h (q.length + k) (by rw [List.length_append]; omega)
      rw [List.take_length_add_append, List.getElem_append_right (by omega)] at this
      simp only [Nat.add_sub_cancel_left] at this
      rwa [(run_append κ q _).1] at this
  · rintro ⟨h1, h2⟩
    refine RunK.steps_append (R := fun p x => 0 < actives ((runListK nbr (δ₀ d) κ p).1 x)) h1
      fun k hk => ?_
    rw [(run_append κ q _).1]
    exact h2 k hk

theorem legalK_relList {κ : KEnv d} (hκ : WalkBounded κ) (v : Site d) (j : ℕ) :
    LegalK nbr (δ₀ d) κ (relList v κ j) :=
  (relList_spec hκ v j).1

/-- After the releases no site has more active particles than it may keep. -/
theorem stable_relList {κ : KEnv d} (hκ : WalkBounded κ) (v : Site d) (j : ℕ) (x : Site d) :
    actives (relSt κ (relList v κ j) x) ≤ keepsW {v} x :=
  (relList_spec hκ v j).2 x

theorem held_iff_heldState {κ : KEnv d} (hκ : WalkBounded κ) (v : Site d) (j : ℕ) :
    Held v j κ ↔ HeldState v (relSt κ (relList v κ j)) := by
  have hst := stable_relList hκ v j
  change 0 < actives (relSt κ (relList v κ j) v) ↔ _
  constructor
  · intro h
    refine ⟨?_, fun x hx => ?_⟩
    · have h1 : actives (relSt κ (relList v κ j) v) ≤ 1 := by
        simpa [keepsW] using hst v
      cases hv : relSt κ (relList v κ j) v with
      | none => rw [hv] at h; exact absurd h (by simp [actives])
      | some k =>
        rw [hv] at h h1
        simp only [actives, Option.getD_some] at h h1
        exact congrArg some (by omega)
    · simpa [keepsW, hx] using hst x
  · intro h
    rw [h.1]
    simp [actives]

/-- `v` holds a particle after the weak stabilization exactly when it is visited. -/
theorem held_zero_iff_visited {κ : KEnv d} (hκ : WalkBounded κ) (v : Site d) :
    Held v 0 κ ↔ v ∈ VisitedK nbr (δ₀ d) κ := by
  have D := ReleaseDetStmt_holds LeastWStmt_holds d κ hκ v
  exact (D.1 0).trans D.2.2.2.1.symm

/-- A return after `j` releases is a return from the state reached, on the unused stacks. -/
theorem retAt_iff {κ : KEnv d} (hκ : WalkBounded κ) (v : Site d) (j : ℕ) (S : Set (Site d)) :
    RetAt v j S κ ↔
      RetFrom (relSt κ (relList v κ j)) (kShift κ (relCount v κ j)) v S := by
  constructor
  · rintro ⟨l, hS, hl, hpos⟩
    have h := (legalK_append_iff κ _ _).1 hl
    rw [(run_append κ _ _).1] at hpos
    exact ⟨l, hS, h.2, hpos⟩
  · rintro ⟨l, hS, hl, hpos⟩
    refine ⟨l, hS, (legalK_append_iff κ _ _).2 ⟨legalK_relList hκ v j, hl⟩, ?_⟩
    rw [(run_append κ _ _).1]
    exact hpos

theorem held_of_retAt {κ : KEnv d} {v : Site d} {j : ℕ} {S : Set (Site d)}
    (h : RetAt v j S κ) : Held v j κ := by
  obtain ⟨l, -, hl, -⟩ := h
  have := hl (relList v κ j).length (by simp)
  rw [List.take_left, List.getElem_append_right (le_refl _)] at this
  simpa [Held] using this

/-- A particle held after `j + 1` releases was held after `j`, and it came back. -/
theorem retFrom_of_held_succ {κ : KEnv d} (hκ : WalkBounded κ) {v : Site d} {j : ℕ}
    (h : Held v (j + 1) κ) :
    Held v j κ ∧ RetFrom (relSt κ (relList v κ j)) (kShift κ (relCount v κ j)) v Set.univ := by
  have hj : Held v j κ := by
    by_contra hn
    have e : relList v κ (j + 1) = relList v κ j := by
      simp only [relList]
      exact ite_eq_right hn
    exact hn (by simpa only [Held, e] using h)
  refine ⟨hj, (retAt_iff hκ v j Set.univ).1 ?_⟩
  have hq : LegalK nbr (δ₀ d) κ (relList v κ j ++ [v]) :=
    RunK.steps_append (R := fun p x => 0 < actives ((runListK nbr (δ₀ d) κ p).1 x))
      (legalK_relList hκ v j) fun k hk => by
        have hk0 : k = 0 := by simpa using hk
        subst hk0
        simpa [Held] using hj
  obtain ⟨N, hN⟩ := id hκ
  have hex := RunK.exists_ext (keepsW {v}) N hN _ hq
  have e : relList v κ (j + 1) = relList v κ j ++ v :: hex.choose := by
    have hj' : 0 < actives ((runListK nbr (δ₀ d) κ (relList v κ j)).1 v) := hj
    simp only [relList, ite_eq_left hj', relExt, dite_eq_left hex, List.append_assoc,
      List.singleton_append]
  refine ⟨hex.choose, fun _ _ => Set.mem_univ _, e ▸ legalK_relList hκ v (j + 1), ?_⟩
  simpa only [Held, e] using h

/-! ## The law: the state reached and fresh stacks are independent -/

/-- The counts of a run do not depend on the state, and the state is a measurable function. -/
private lemma measurable_runFrom (l : List (Site d)) :
    letI : MeasurableSpace (Option ℕ) := ⊤
    (∀ (η : Site d → Option ℕ) (ξ : (Site d → ℕ → Instr d) × (Site d → ℕ → Bool)),
        (runFrom η ξ l).2 = fun x => l.count x) ∧
      Measurable fun z : (Site d → Option ℕ) × ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) =>
        (runFrom z.1 z.2 l).1 := by
  let _ : MeasurableSpace (Option ℕ) := ⊤
  induction l using List.reverseRecOn with
  | nil => exact ⟨fun _ _ => rfl, measurable_fst⟩
  | append_singleton l y ih =>
    have hstep : ∀ (η : Site d → Option ℕ) (ξ : (Site d → ℕ → Instr d) × (Site d → ℕ → Bool)),
        runFrom η ξ (l ++ [y])
          = toppleK nbr ((fun _ => false, ξ.1), ξ.2) (runFrom η ξ l) y := by
      intro η ξ
      simp only [runFrom, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨fun η ξ => funext fun x => ?_, ?_⟩
    · rw [hstep]
      simp only [toppleK, ih.1 η ξ, Function.update_apply, List.count_append,
        List.count_singleton]
      by_cases h : x = y
      · subst h
        simp
      · simp [h, Ne.symm h]
    · have : MeasurableSingletonClass (Instr d) := ⟨fun _ => trivial⟩
      let F : (Instr d × Bool) × (Site d → Option ℕ) → (Site d → Option ℕ) :=
        fun a => useK nbr y a.1.1 a.1.2 a.2
      have hF : Measurable F :=
        measurable_from_prod_countable_right fun b => RunK.measurable_useK y b.1 b.2
      have hb : Measurable fun z : (Site d → Option ℕ) ×
          ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) =>
          (z.2.1 y (l.count y), z.2.2 y (l.count y)) := by
        fun_prop
      have e : (fun z : (Site d → Option ℕ) ×
          ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) => (runFrom z.1 z.2 (l ++ [y])).1)
          = fun z => F ((z.2.1 y (l.count y), z.2.2 y (l.count y)), (runFrom z.1 z.2 l).1) := by
        funext z
        rw [hstep]
        simp only [toppleK, ih.1 z.1 z.2, F]
      rw [e]
      exact hF.comp (hb.prodMk ih.2)

private lemma isProbabilityMeasure_laws {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (lawK d lam r p) ∧ IsProbabilityMeasure (stackLaw d lam p) := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have h : IsProbabilityMeasure (lawK d lam r p) := RunK.isProb_lawKV hd hlam hr
  unfold stackLaw
  exact ⟨h, inferInstance⟩

theorem measurableSet_heldState (v : Site d) :
    letI : MeasurableSpace (Option ℕ) := ⊤
    MeasurableSet {η : Site d → Option ℕ | HeldState v η} := by
  let _ : MeasurableSpace (Option ℕ) := ⊤
  have h : ∀ (x : Site d) (s : Set (Option ℕ)),
      MeasurableSet {η : Site d → Option ℕ | η x ∈ s} :=
    fun x s => measurable_pi_apply x MeasurableSpace.measurableSet_top
  unfold HeldState
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (h v {some 1}).inter (MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ => ?_)
  exact h x {o | actives o = 0}

theorem measurableSet_retFrom (v : Site d) (S : Set (Site d)) :
    letI : MeasurableSpace (Option ℕ) := ⊤
    MeasurableSet {z : (Site d → Option ℕ) × ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) |
      RetFrom z.1 z.2 v S} := by
  let _ : MeasurableSpace (Option ℕ) := ⊤
  have h : ∀ (m : List (Site d)) (x : Site d), MeasurableSet
      {z : (Site d → Option ℕ) × ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) |
        0 < actives ((runFrom z.1 z.2 m).1 x)} := fun m x =>
    ((measurable_pi_apply x).comp (measurable_runFrom m).2)
      (MeasurableSpace.measurableSet_top (s := {o : Option ℕ | 0 < actives o}))
  have e : {z : (Site d → Option ℕ) × ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) |
        RetFrom z.1 z.2 v S}
      = ⋃ (l : List (Site d)) (_ : ∀ x ∈ l, x ∈ S),
          (⋂ (k : ℕ) (hk : k < (v :: l).length),
              {z | 0 < actives ((runFrom z.1 z.2 ((v :: l).take k)).1 (v :: l)[k])})
            ∩ {z | 0 < actives ((runFrom z.1 z.2 (v :: l)).1 v)} := by
    ext z
    simp only [RetFrom, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
      exists_prop]
  rw [e]
  exact MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ =>
    (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => h _ _).inter (h _ _)

theorem nullMeasurableSet_past_fresh (F : FreshGoal) {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hfin : ∀ᵐ κ ∂lawK d lam r p, WalkBounded κ) (v : Site d) (j : ℕ)
    (E : Set ((Site d → Option ℕ) × ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool))))
    (hE : letI : MeasurableSpace (Option ℕ) := ⊤
      MeasurableSet E) :
    NullMeasurableSet {κ : KEnv d |
      (relSt κ (relList v κ j), kShift κ (relCount v κ j)) ∈ E} (lawK d lam r p) := by
  let _ : MeasurableSpace (Option ℕ) := ⊤
  let _ : MeasurableSpace (Option (Instr d × Bool)) := ⊤
  have hm := (F d lam r p hd hlam hr hp hfin v j).1
  have hg : Measurable fun a : (((Site d → Option ℕ) × (Site d → ℕ)) × (Site d → Bool) ×
      (Site d → ℕ → Option (Instr d × Bool))) ×
      ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) => (a.1.1.1, a.2) :=
    (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd
  exact hm.nullMeasurable (hg hE)

/-- `real_past_fresh` before taking real parts. -/
theorem measure_past_fresh (F : FreshGoal) {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hfin : ∀ᵐ κ ∂lawK d lam r p, WalkBounded κ) (v : Site d) (j : ℕ)
    (E : Set ((Site d → Option ℕ) × ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool))))
    (hE : letI : MeasurableSpace (Option ℕ) := ⊤
      MeasurableSet E) :
    (lawK d lam r p) {κ | (relSt κ (relList v κ j), kShift κ (relCount v κ j)) ∈ E}
        = ∫⁻ κ, (stackLaw d lam p) {ξ | (relSt κ (relList v κ j), ξ) ∈ E} ∂lawK d lam r p ∧
      AEMeasurable (fun κ => (stackLaw d lam p) {ξ | (relSt κ (relList v κ j), ξ) ∈ E})
        (lawK d lam r p) := by
  let _ : MeasurableSpace (Option ℕ) := ⊤
  let _ : MeasurableSpace (Option (Instr d × Bool)) := ⊤
  obtain ⟨hm, hmap⟩ := F d lam r p hd hlam hr hp hfin v j
  obtain ⟨_, _⟩ := isProbabilityMeasure_laws (p := p) hd hlam hr
  have hg : Measurable fun a : (((Site d → Option ℕ) × (Site d → ℕ)) × (Site d → Bool) ×
      (Site d → ℕ → Option (Instr d × Bool))) ×
      ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) => (a.1.1.1, a.2) :=
    (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd
  have hs := hg hE
  have hmk : AEMeasurable (fun κ => kPast v κ j) (lawK d lam r p) :=
    measurable_fst.comp_aemeasurable hm
  have hf := measurable_measure_prodMk_left (ν := stackLaw d lam p) hs
  refine ⟨?_, hf.comp_aemeasurable hmk⟩
  refine (Measure.map_apply_of_aemeasurable hm hs).symm.trans ?_
  rw [hmap, Measure.prod_apply hs, lintegral_map' hf.aemeasurable hmk]
  rfl

/-- The probability of an event of the state reached and the unused stacks: the stacks are
integrated first, with the law of new stacks. -/
theorem real_past_fresh (F : FreshGoal) {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hfin : ∀ᵐ κ ∂lawK d lam r p, WalkBounded κ) (v : Site d) (j : ℕ)
    (E : Set ((Site d → Option ℕ) × ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool))))
    (hE : letI : MeasurableSpace (Option ℕ) := ⊤
      MeasurableSet E) :
    (lawK d lam r p).real {κ | (relSt κ (relList v κ j), kShift κ (relCount v κ j)) ∈ E}
      = ∫ κ, (stackLaw d lam p).real {ξ | (relSt κ (relList v κ j), ξ) ∈ E}
          ∂lawK d lam r p := by
  obtain ⟨e, hf⟩ := measure_past_fresh F hd hlam hr hp hfin v j E hE
  obtain ⟨_, _⟩ := isProbabilityMeasure_laws (p := p) hd hlam hr
  rw [measureReal_def, e]
  exact (integral_toReal hf (ae_of_all _ fun _ => measure_lt_top _ _)).symm

/-- A bound on the stacks alone, uniform over the states with `v` held, bounds the probability of
the event together with `v` being held. -/
theorem measure_held_fresh_le (F : FreshGoal) {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hfin : ∀ᵐ κ ∂lawK d lam r p, WalkBounded κ) (v : Site d) (j : ℕ)
    (E : Set ((Site d → Option ℕ) × ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool))))
    (hE : letI : MeasurableSpace (Option ℕ) := ⊤
      MeasurableSet E) (c : ℝ≥0∞)
    (h : ∀ η, HeldState v η → (stackLaw d lam p) {ξ | (η, ξ) ∈ E} ≤ c) :
    (lawK d lam r p) {κ | Held v j κ ∧ (relSt κ (relList v κ j), kShift κ (relCount v κ j)) ∈ E}
      ≤ c * (lawK d lam r p) {κ | Held v j κ} := by
  let _ : MeasurableSpace (Option ℕ) := ⊤
  have hH : MeasurableSet
      {z : (Site d → Option ℕ) × ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) |
        HeldState v z.1} := measurable_fst (measurableSet_heldState v)
  set A : Set (KEnv d) := {κ | HeldState v (relSt κ (relList v κ j))} with hA
  have hAm : NullMeasurableSet A (lawK d lam r p) :=
    nullMeasurableSet_past_fresh F hd hlam hr hp hfin v j _ hH
  have eA : (lawK d lam r p) {κ | Held v j κ} = (lawK d lam r p) A := by
    refine measure_congr ?_
    filter_upwards [hfin] with κ hκ
    exact propext (held_iff_heldState hκ v j)
  have e1 : (lawK d lam r p)
        {κ | Held v j κ ∧ (relSt κ (relList v κ j), kShift κ (relCount v κ j)) ∈ E}
      = (lawK d lam r p) {κ | (relSt κ (relList v κ j), kShift κ (relCount v κ j))
          ∈ E ∩ {z | HeldState v z.1}} := by
    refine measure_congr ?_
    filter_upwards [hfin] with κ hκ
    exact propext ((and_congr_left' (held_iff_heldState hκ v j)).trans and_comm)
  rw [e1, (measure_past_fresh F hd hlam hr hp hfin v j _ (hE.inter hH)).1, eA,
    ← setLIntegral_const, ← lintegral_indicator₀ hAm]
  refine lintegral_mono fun κ => ?_
  by_cases hκ : κ ∈ A
  · rw [Set.indicator_of_mem hκ]
    exact (measure_mono fun ξ hξ => hξ.1).trans (h _ hκ)
  · have e0 : {ξ | (relSt κ (relList v κ j), ξ) ∈ E ∩ {z | HeldState v z.1}} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ξ hξ => hκ hξ.2
    rw [e0, measure_empty]
    exact zero_le

/-- `measure_held_fresh_le` for real probabilities. -/
theorem real_held_fresh_le (F : FreshGoal) {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hfin : ∀ᵐ κ ∂lawK d lam r p, WalkBounded κ) (v : Site d) (j : ℕ)
    (E : Set ((Site d → Option ℕ) × ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool))))
    (hE : letI : MeasurableSpace (Option ℕ) := ⊤
      MeasurableSet E) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ η, HeldState v η → (stackLaw d lam p).real {ξ | (η, ξ) ∈ E} ≤ c) :
    (lawK d lam r p).real
        {κ | Held v j κ ∧ (relSt κ (relList v κ j), kShift κ (relCount v κ j)) ∈ E}
      ≤ c * (lawK d lam r p).real {κ | Held v j κ} := by
  obtain ⟨_, _⟩ := isProbabilityMeasure_laws (p := p) hd hlam hr
  have h' : ∀ η, HeldState v η → (stackLaw d lam p) {ξ | (η, ξ) ∈ E} ≤ ENNReal.ofReal c :=
    fun η hη => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hc).2 (h η hη)
  have := measure_held_fresh_le F hd hlam hr hp hfin v j E hE _ h'
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) this
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at this

end RetReduce

end ArwHighDim.Seeded
