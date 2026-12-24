/-
Lists of topplings of the walk with retention on any graph: one more toppling, the instructions
used, legal lists, a stabilizing extension when legal lists are bounded, the run on shifted
stacks, what a run reads, one toppling seen from another site, the particles, measurability, and
that the laws of the environment are probabilities.
-/
import HighDimSeeded.Shared
import ArwDensity.StackProb

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace RunK

variable {V : Type} [DecidableEq V] {d : ℕ} {nxt : V → Fin d × Bool → V} {α : V →₀ ℕ}
  {κ : KEnvV V d}

/-! ## Runs -/

lemma run_snoc (l : List V) (y : V) :
    runListK nxt α κ (l ++ [y]) = toppleK nxt κ (runListK nxt α κ l) y := by
  simp only [runListK, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The number of instructions used at a site is the number of its topplings. -/
lemma run_count (l : List V) (x : V) : (runListK nxt α κ l).2 x = l.count x := by
  induction l using List.reverseRecOn generalizing x with
  | nil => rfl
  | append_singleton l y ih =>
    rw [run_snoc]
    simp only [toppleK, Function.update_apply, List.count_append, List.count_singleton, ih]
    by_cases h : x = y
    · subst h
      simp
    · simp [h, Ne.symm h]

/-- Toppling from shifted counts is toppling the shifted stacks. -/
lemma foldl_shift (a : V → Bool) (n : V → ℕ) (l : List V) (η : V → Option ℕ) (m : V → ℕ) :
    l.foldl (toppleK nxt κ) (η, fun x => n x + m x)
      = ((l.foldl (toppleK nxt
            ((a, fun x i => κ.1.2 x (n x + i)), fun x i => κ.2 x (n x + i))) (η, m)).1,
          fun x => n x + (l.foldl (toppleK nxt
            ((a, fun x i => κ.1.2 x (n x + i)), fun x i => κ.2 x (n x + i))) (η, m)).2 x) := by
  induction l generalizing η m with
  | nil => rfl
  | cons y l ih =>
    have h : toppleK nxt κ (η, fun x => n x + m x) y
        = ((toppleK nxt ((a, fun x i => κ.1.2 x (n x + i)), fun x i => κ.2 x (n x + i))
              (η, m) y).1,
            fun x => n x + (toppleK nxt
              ((a, fun x i => κ.1.2 x (n x + i)), fun x i => κ.2 x (n x + i)) (η, m) y).2 x) := by
      refine Prod.ext rfl (funext fun x => ?_)
      simp only [toppleK, Function.update_apply]
      split_ifs with hx
      · subst hx
        exact add_assoc _ _ _
      · rfl
    simp only [List.foldl_cons]
    rw [h]
    exact ih _ _

/-- What a run reads: the sleepers and the instructions below the counts of its list. -/
lemma run_congr {κ κ' : KEnvV V d} (ha : κ.1.1 = κ'.1.1) (l : List V)
    (h : ∀ y j, j < l.count y → κ.1.2 y j = κ'.1.2 y j ∧ κ.2 y j = κ'.2 y j) :
    runListK nxt α κ l = runListK nxt α κ' l := by
  induction l using List.reverseRecOn with
  | nil => simp [runListK, ha]
  | append_singleton l y ih =>
    have hl : runListK nxt α κ l = runListK nxt α κ' l := ih fun z j hj =>
      h z j (hj.trans_le (by rw [List.count_append]; omega))
    have hy := h y (l.count y) (by rw [List.count_append, List.count_singleton_self]; omega)
    rw [run_snoc, run_snoc, hl]
    simp only [toppleK, run_count, hy.1, hy.2]

lemma run_fst_snoc (l : List V) (y : V) :
    (runListK nxt α κ (l ++ [y])).1
      = useK nxt y (κ.1.2 y (l.count y)) (κ.2 y (l.count y)) (runListK nxt α κ l).1 := by
  rw [run_snoc]
  simp only [toppleK, run_count]

/-! ## Legal lists -/

/-- A property of the steps of two lists passes to the concatenation. -/
lemma steps_append {W : Type} {R : List W → W → Prop} {q l : List W}
    (h1 : ∀ (k : ℕ) (h : k < q.length), R (q.take k) q[k])
    (h2 : ∀ (k : ℕ) (h : k < l.length), R (q ++ l.take k) l[k]) :
    ∀ (k : ℕ) (h : k < (q ++ l).length), R ((q ++ l).take k) (q ++ l)[k] := by
  intro k h
  rcases Nat.lt_or_ge k q.length with hk | hk
  · rw [List.take_append_of_le_length hk.le, List.getElem_append_left hk]
    exact h1 k hk
  · rw [List.take_append, List.take_of_length_le hk, List.getElem_append_right hk]
    exact h2 (k - q.length) (by rw [List.length_append] at h; omega)

lemma legalK_append {q l : List V} (h1 : LegalK nxt α κ q)
    (h2 : ∀ (k : ℕ) (h : k < l.length), 0 < actives ((runListK nxt α κ (q ++ l.take k)).1 l[k])) :
    LegalK nxt α κ (q ++ l) :=
  steps_append (R := fun p x => 0 < actives ((runListK nxt α κ p).1 x)) h1 h2

lemma legalK_snoc {q : List V} {x : V} (h1 : LegalK nxt α κ q)
    (h2 : 0 < actives ((runListK nxt α κ q).1 x)) : LegalK nxt α κ (q ++ [x]) := by
  refine legalK_append h1 fun k hk => ?_
  have hk0 : k = 0 := by simpa using hk
  subst hk0
  simpa using h2

lemma legalW_snoc {D H : Set V} {l : List V} {x : V} :
    LegalW nxt D H α κ (l ++ [x]) ↔
      LegalW nxt D H α κ l ∧ x ∈ D ∧ keepsW H x < actives ((runListK nxt α κ l).1 x) := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · have := h k (by simp; omega)
      rwa [List.getElem_append_left hk, List.take_append_of_le_length hk.le] at this
    · have := h l.length (by simp)
      simpa using this
  · rintro ⟨h, hx⟩
    exact steps_append (R := fun p y => y ∈ D ∧ keepsW H y < actives ((runListK nxt α κ p).1 y))
      h fun k hk => by
        have hk0 : k = 0 := by simpa using hk
        subst hk0
        simpa using hx

/-- If legal lists are bounded, a legal list extends until no site is above `n`. -/
lemma exists_ext (n : V → ℕ) (N : ℕ) (hN : ∀ l, LegalK nxt α κ l → l.length ≤ N)
    (q : List V) (hq : LegalK nxt α κ q) :
    ∃ l : List V, (∀ (k : ℕ) (hk : k < l.length),
        n l[k] < actives ((runListK nxt α κ (q ++ l.take k)).1 l[k])) ∧
      ∀ x, actives ((runListK nxt α κ (q ++ l)).1 x) ≤ n x := by
  by_contra hcon
  have key : ∀ m : ℕ, ∃ l : List V, l.length = m ∧ ∀ (k : ℕ) (hk : k < l.length),
      n l[k] < actives ((runListK nxt α κ (q ++ l.take k)).1 l[k]) := by
    intro m
    induction m with
    | zero => exact ⟨[], rfl, fun k hk => absurd hk (by simp)⟩
    | succ m ih =>
      obtain ⟨l, hl, hs⟩ := ih
      have hx : ∃ x, n x < actives ((runListK nxt α κ (q ++ l)).1 x) := by
        by_contra h
        exact hcon ⟨l, hs, fun x => not_lt.1 fun hx => h ⟨x, hx⟩⟩
      obtain ⟨x, hx⟩ := hx
      refine ⟨l ++ [x], by simp [hl], ?_⟩
      refine steps_append (R := fun p y => n y < actives ((runListK nxt α κ (q ++ p)).1 y)) hs
        fun k hk => ?_
      have hk0 : k = 0 := by simpa using hk
      subst hk0
      simpa using hx
  obtain ⟨l, hl, hs⟩ := key (N + 1)
  have := hN (q ++ l) (legalK_append hq fun k hk => lt_of_le_of_lt (Nat.zero_le _) (hs k hk))
  rw [List.length_append, hl] at this
  omega

/-! ## One toppling seen from another site -/

/-- A toppling at `y` changes another site only by an arrival. -/
lemma useK_off {y z : V} (h : z ≠ y) (ins : Instr d) (keep : Bool) (η : V → Option ℕ) :
    useK nxt y ins keep η z
      = if ∃ e, ins = some e ∧ keep = true ∧ nxt y e = z then arrive (η z) else η z := by
  cases ins with
  | none => simp [useK, Function.update_of_ne h]
  | some e =>
    cases keep with
    | false => simp [useK, Function.update_of_ne h]
    | true =>
      by_cases hz : nxt y e = z
      · subst hz
        simp [useK, Function.update_of_ne h]
      · simp [useK, Function.update_of_ne h, Function.update_of_ne (Ne.symm hz), hz]

/-- One toppling at `y` changes the state at `z` according to the old states at `y` and `z`. -/
lemma useK_local (y z : V) (ins : Instr d) (keep : Bool) (η η' : V → Option ℕ)
    (hy : η y = η' y) (hz : η z = η' z) :
    useK nxt y ins keep η z = useK nxt y ins keep η' z := by
  by_cases h : z = y
  · subst h
    cases ins with
    | none => simp [useK, hz]
    | some e =>
      cases keep with
      | false => simp [useK, hz]
      | true =>
        by_cases hn : nxt z e = z
        · simp [useK, hn, hz]
        · simp [useK, Function.update_of_ne (Ne.symm hn), hz]
  · rw [useK_off h, useK_off h, hz]

/-! ## The particles -/

/-- The particles at a site: a sleeper counts for one. -/
def cnt : Option ℕ → ℕ
  | none => 1
  | some k => k

lemma cnt_arrive (o : Option ℕ) : cnt (arrive o) = cnt o + 1 := by
  cases o <;> rfl

lemma cnt_sleepTry (o : Option ℕ) : cnt (sleepTry o) = cnt o := by
  match o with
  | none => rfl
  | some 0 => rfl
  | some 1 => rfl
  | some (_ + 2) => rfl

lemma sum_update (S : Finset V) (f : V → Option ℕ) {x : V} (hx : x ∈ S) (o : Option ℕ) :
    (∑ y ∈ S, cnt (Function.update f x o y)) + cnt (f x) = (∑ y ∈ S, cnt (f y)) + cnt o := by
  rw [← Finset.add_sum_erase _ (fun y => cnt (Function.update f x o y)) hx,
    ← Finset.add_sum_erase _ (fun y => cnt (f y)) hx]
  have h : ∑ y ∈ S.erase x, cnt (Function.update f x o y) = ∑ y ∈ S.erase x, cnt (f y) :=
    Finset.sum_congr rfl fun y hy => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
  rw [h, Function.update_self]
  omega

/-- One toppling of a site with an active particle: the total drops by one if the instruction is a
jump which is not retained, and is unchanged otherwise. -/
lemma sum_useK (S : Finset V) {x : V} (hx : x ∈ S) (hn : ∀ e, nxt x e ∈ S)
    (ins : Instr d) (keep : Bool) (η : V → Option ℕ) (h : 0 < actives (η x)) :
    (∑ y ∈ S, cnt (useK nxt x ins keep η y)) + (if ins ≠ none ∧ keep = false then 1 else 0)
      = ∑ y ∈ S, cnt (η y) := by
  cases ins with
  | none =>
    have h1 := sum_update S η hx (sleepTry (η x))
    rw [cnt_sleepTry] at h1
    simp only [useK, ne_eq, not_true_eq_false, false_and, ite_false, add_zero]
    omega
  | some e =>
    have hc : cnt (η x) = actives (η x) := by
      cases hη : η x with
      | none => rw [hη] at h; simp [actives] at h
      | some k => simp [cnt, actives]
    have h1 := sum_update S η hx (some (actives (η x) - 1))
    have h2 : cnt (some (actives (η x) - 1)) = actives (η x) - 1 := rfl
    rw [h2, hc] at h1
    cases keep with
    | false =>
      simp only [useK, ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true,
        Bool.false_eq_true, ite_false]
      omega
    | true =>
      set η' := Function.update η x (some (actives (η x) - 1)) with hη'
      have h3 := sum_update S η' (hn e) (arrive (η' (nxt x e)))
      rw [cnt_arrive] at h3
      simp only [useK, ne_eq, reduceCtorEq, not_false_eq_true, Bool.true_eq_false, and_false,
        ite_false, add_zero, ite_true, ← hη']
      omega

/-! ## Measurability -/

/-- The state of one site carries the discrete structure. -/
private local instance instOptNat : MeasurableSpace (Option ℕ) := ⊤

private local instance instOptNatDiscrete : DiscreteMeasurableSpace (Option ℕ) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

private local instance instInstrDiscrete (d : ℕ) : DiscreteMeasurableSpace (Instr d) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- Changing one site as a function of its old state is measurable. -/
private lemma meas_upd {β : Type*} [MeasurableSpace β] {f : β → V → Option ℕ}
    (hf : Measurable f) (y : V) (g : Option ℕ → Option ℕ) :
    Measurable fun b => Function.update (f b) y (g (f b y)) :=
  (measurable_update' (a := y)).comp
    (hf.prodMk ((Measurable.of_discrete (f := g)).comp ((measurable_pi_apply y).comp hf)))

/-- The use of a fixed instruction is a measurable map of configurations. -/
lemma measurable_useK (y : V) (ins : Instr d) (b : Bool) :
    letI : MeasurableSpace (Option ℕ) := ⊤
    Measurable fun η : V → Option ℕ => useK nxt y ins b η := by
  cases ins with
  | none => exact meas_upd measurable_id y sleepTry
  | some e =>
    cases b
    · exact meas_upd measurable_id y fun o => some (actives o - 1)
    · exact meas_upd (meas_upd measurable_id y fun o => some (actives o - 1)) (nxt y e) arrive

/-- For a fixed list of topplings, the configuration reached is a measurable function of the
environment. -/
lemma measurable_run (l : List V) :
    letI : MeasurableSpace (Option ℕ) := ⊤
    Measurable fun κ : KEnvV V d => (runListK nxt α κ l).1 := by
  induction l using List.reverseRecOn with
  | nil =>
    show Measurable fun κ : KEnvV V d => initK α κ.1.1
    refine Measurable.of_eval fun x => ?_
    show Measurable fun κ : KEnvV V d => arrive^[α x] (if κ.1.1 x then none else some 0)
    exact (Measurable.of_discrete
        (f := fun b : Bool => arrive^[α x] (if b then none else some 0))).comp
        ((measurable_pi_apply x).comp (measurable_fst.comp measurable_fst))
  | append_singleton l y ih =>
    have e : (fun κ : KEnvV V d => (runListK nxt α κ (l ++ [y])).1) = fun κ =>
        useK nxt y (κ.1.2 y (l.count y)) (κ.2 y (l.count y)) (runListK nxt α κ l).1 := by
      funext κ
      rw [run_snoc]
      simp only [toppleK, run_count]
    rw [e]
    have hG : Measurable fun q : (Instr d × Bool) × (V → Option ℕ) =>
        useK nxt y q.1.1 q.1.2 q.2 :=
      measurable_from_prod_countable_right fun q => measurable_useK y q.1 q.2
    exact hG.comp ((((measurable_pi_apply _).comp ((measurable_pi_apply y).comp
      (measurable_snd.comp measurable_fst))).prodMk ((measurable_pi_apply _).comp
      ((measurable_pi_apply y).comp measurable_snd))).prodMk ih)

/-! ## The laws -/

lemma isProb_coin {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : IsProbabilityMeasure (coin r) := by
  have h : coin01 r = coin r := by
    unfold coin01
    rw [min_eq_left hr.2, max_eq_right hr.1]
  rw [← h]
  infer_instance

omit [DecidableEq V] in
lemma isProb_lawKV {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (lawKV V d lam r p) := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have := isProb_coin hr
  unfold lawKV
  infer_instance

/-- An instruction is a sleep instruction with probability less than one. -/
lemma instrLaw_sleep_lt_one (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    instrLaw d lam {none} < 1 := by
  have h1 : instrLaw d lam {none} = ENNReal.ofReal (lam / (1 + lam)) := by
    simp [instrLaw, Measure.coe_finsetSum]
  rw [h1, ENNReal.ofReal_lt_one, div_lt_one (by linarith)]
  linarith

end RunK

end ArwHighDim.Seeded
