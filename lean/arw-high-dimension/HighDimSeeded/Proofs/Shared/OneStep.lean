import HighDimSeeded.Proofs.Shared.RetReduce

/-!
One toppling at a time.  `Reach η ξ S v` says that the topplings in `S`, from the state `η` with
the stacks `ξ`, can put an active particle at `v`.  If `x ∈ S` is active, one may topple `x` first
(`reach_step`), and the first instruction and bit at `x` are independent of the remaining stacks
(`measure_split`).  Hence the probability of `Reach` is its average over one instruction and bit
(`real_reach_step`); `retFrom_iff_reach` turns a return into this form.
-/

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace OneStep

variable {d : ℕ}

/-- The instructions and retention bits of a configuration of stacks. -/
abbrev Stacks (d : ℕ) := (Site d → ℕ → Instr d) × (Site d → ℕ → Bool)

/-- The stacks with the first entry at `x` removed. -/
def shiftAt (x : Site d) (ξ : Stacks d) : Stacks d :=
  (fun y i => ξ.1 y (Pi.single (M := fun _ => ℕ) x 1 y + i),
    fun y i => ξ.2 y (Pi.single (M := fun _ => ℕ) x 1 y + i))

/-- The stacks with the instruction and bit `c` put on top at `x`. -/
def pre (x : Site d) (c : Instr d × Bool) (ξ : Stacks d) : Stacks d :=
  (Function.update ξ.1 x (fun i => Nat.casesOn i c.1 (ξ.1 x)),
    Function.update ξ.2 x (fun i => Nat.casesOn i c.2 (ξ.2 x)))

/-- The state after `x` obeys the instruction and bit `c`. -/
def step (x : Site d) (c : Instr d × Bool) (η : Site d → Option ℕ) : Site d → Option ℕ :=
  useK nbr x c.1 c.2 η

/-- The first instruction and bit at `x`. -/
def top (x : Site d) (ξ : Stacks d) : Instr d × Bool := (ξ.1 x 0, ξ.2 x 0)

/-- Topplings in `S` can put an active particle at `v`. -/
def Reach (η : Site d → Option ℕ) (ξ : Stacks d) (S : Set (Site d)) (v : Site d) : Prop :=
  ∃ l : List (Site d), (∀ x ∈ l, x ∈ S) ∧ RetReduce.LegalFrom η ξ l ∧
    0 < actives ((runFrom η ξ l).1 v)

/-! ## One toppling -/

lemma nbr_ne_self (x : Site d) (e : Fin d × Bool) : nbr x e ≠ x := by
  intro h
  have h1 := congrFun h e.1
  unfold nbr at h1
  rw [Function.update_self] at h1
  split_ifs at h1 <;> omega

/-- The change at the site `z` when `x` obeys `ins` with the bit `keep`. -/
def act (x : Site d) (ins : Instr d) (keep : Bool) (z : Site d) (o : Option ℕ) : Option ℕ :=
  match ins with
  | none => if z = x then sleepTry o else o
  | some e =>
    if z = x then some (actives o - 1)
    else if keep = true ∧ z = nbr x e then arrive o else o

lemma useK_apply (x : Site d) (ins : Instr d) (keep : Bool) (η : Site d → Option ℕ)
    (z : Site d) : useK nbr x ins keep η z = act x ins keep z (η z) := by
  cases ins with
  | none =>
    simp only [useK, act, Function.update_apply]
    split_ifs with h
    · rw [h]
    · rfl
  | some e =>
    have hne : nbr x e ≠ x := nbr_ne_self x e
    cases keep
    · simp only [useK, act, Bool.false_eq_true, false_and, ite_false, Function.update_apply]
      split_ifs with h
      · rw [h]
      · rfl
    · simp only [useK, act, true_and, ite_true, Function.update_apply]
      by_cases h : z = x
      · subst h
        simp [hne.symm]
      · by_cases h2 : z = nbr x e
        · subst h2
          simp [hne]
        · simp [h, h2]

/-- At another site a toppling only adds particles. -/
lemma act_of_ne {x z : Site d} (h : z ≠ x) (ins : Instr d) (keep : Bool) :
    (∀ o, act x ins keep z o = o) ∨ ∀ o, act x ins keep z o = arrive o := by
  cases ins with
  | none => exact Or.inl fun o => by simp [act, h]
  | some e =>
    by_cases h2 : keep = true ∧ z = nbr x e
    · exact Or.inr fun o => by simp only [act, ite_eq_right h, ite_eq_left h2]
    · exact Or.inl fun o => by simp only [act, ite_eq_right h, ite_eq_right h2]

lemma actives_le_arrive (o : Option ℕ) : actives o ≤ actives (arrive o) := by
  cases o <;> simp [arrive, actives]

lemma actives_le_step {x z : Site d} (h : z ≠ x) (c : Instr d × Bool)
    (η : Site d → Option ℕ) : actives (η z) ≤ actives (step x c η z) := by
  rw [step, useK_apply]
  rcases act_of_ne h c.1 c.2 with h1 | h1
  · rw [h1]
  · rw [h1]
    exact actives_le_arrive _

/-- At an active site the toppling of the site and an arrival there commute. -/
private lemma act_self_arrive (x : Site d) (ins : Instr d) (keep : Bool) {o : Option ℕ}
    (ho : 0 < actives o) : act x ins keep x (arrive o) = arrive (act x ins keep x o) := by
  cases o with
  | none => simp [actives] at ho
  | some k =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by simp [actives] at ho; omega⟩
    cases ins with
    | none => cases m <;> simp [act, arrive, sleepTry]
    | some e => simp [act, arrive, actives]

/-- Topplings of two active sites commute. -/
lemma step_comm {x y : Site d} (hxy : x ≠ y) (c c' : Instr d × Bool)
    (η : Site d → Option ℕ) (hx : 0 < actives (η x)) (hy : 0 < actives (η y)) :
    step x c (step y c' η) = step y c' (step x c η) := by
  funext z
  simp only [step, useK_apply]
  by_cases hzx : z = x
  · subst hzx
    rcases act_of_ne hxy c'.1 c'.2 with h | h
    · rw [h, h]
    · rw [h, h, act_self_arrive _ _ _ hx]
  by_cases hzy : z = y
  · subst hzy
    rcases act_of_ne (Ne.symm hxy) c.1 c.2 with h | h
    · rw [h, h]
    · rw [h, h, act_self_arrive _ _ _ hy]
  rcases act_of_ne hzx c.1 c.2 with h | h <;> rcases act_of_ne hzy c'.1 c'.2 with h' | h' <;>
    simp only [h, h']

/-! ## Lists of topplings -/

private lemma foldl_shift (κ : KEnv d) (n : Site d → ℕ) (l : List (Site d))
    (η : Site d → Option ℕ) (m : Site d → ℕ) :
    (l.foldl (toppleK nbr κ) (η, fun y => n y + m y)).1
      = (l.foldl (toppleK nbr ((fun _ => false, fun y i => κ.1.2 y (n y + i)),
          fun y i => κ.2 y (n y + i))) (η, m)).1 := by
  induction l generalizing η m with
  | nil => rfl
  | cons z l ih =>
    have h : toppleK nbr κ (η, fun y => n y + m y) z
        = ((toppleK nbr ((fun _ => false, fun y i => κ.1.2 y (n y + i)),
              fun y i => κ.2 y (n y + i)) (η, m) z).1,
            fun y => n y + (toppleK nbr ((fun _ => false, fun y i => κ.1.2 y (n y + i)),
              fun y i => κ.2 y (n y + i)) (η, m) z).2 y) := by
      refine Prod.ext rfl (funext fun y => ?_)
      simp only [toppleK, Function.update_apply]
      split_ifs with hy
      · subst hy
        exact add_assoc _ _ _
      · rfl
    simp only [List.foldl_cons]
    rw [h]
    exact ih _ _

lemma runFrom_cons (η : Site d → Option ℕ) (ξ : Stacks d) (x : Site d) (l : List (Site d)) :
    (runFrom η ξ (x :: l)).1 = (runFrom (step x (top x ξ) η) (shiftAt x ξ) l).1 := by
  have h : toppleK nbr ((fun _ => false, ξ.1), ξ.2) (η, fun _ => 0) x
      = (step x (top x ξ) η,
          fun y => Pi.single (M := fun _ => ℕ) x 1 y + 0) := by
    refine Prod.ext rfl (funext fun y => ?_)
    simp only [toppleK, Function.update_apply, Pi.single_apply]
    split_ifs <;> rfl
  unfold runFrom
  rw [List.foldl_cons, h]
  exact foldl_shift _ _ l _ _

lemma legalFrom_cons (η : Site d → Option ℕ) (ξ : Stacks d) (x : Site d) (l : List (Site d)) :
    RetReduce.LegalFrom η ξ (x :: l) ↔
      0 < actives (η x) ∧ RetReduce.LegalFrom (step x (top x ξ) η) (shiftAt x ξ) l := by
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun k hk => ?_⟩
    have := h (k + 1) (by simpa using hk)
    simp only [List.take_succ_cons, List.getElem_cons_succ] at this
    rwa [runFrom_cons] at this
  · rintro ⟨h0, h⟩ k hk
    cases k with
    | zero => exact h0
    | succ k =>
      simp only [List.take_succ_cons, List.getElem_cons_succ]
      rw [runFrom_cons]
      exact h k (by simpa using hk)

lemma top_shiftAt {x y : Site d} (h : x ≠ y) (ξ : Stacks d) : top x (shiftAt y ξ) = top x ξ := by
  simp [top, shiftAt, h]

lemma shiftAt_comm (x y : Site d) (ξ : Stacks d) :
    shiftAt x (shiftAt y ξ) = shiftAt y (shiftAt x ξ) := by
  simp only [shiftAt, add_left_comm]

/-- A site which is not toppled keeps its particles. -/
lemma actives_le_run {x : Site d} (η : Site d → Option ℕ) (ξ : Stacks d) (l : List (Site d))
    (h : x ∉ l) : actives (η x) ≤ actives ((runFrom η ξ l).1 x) := by
  induction l generalizing η ξ with
  | nil => exact le_rfl
  | cons y l ih =>
    rw [List.mem_cons, not_or] at h
    rw [runFrom_cons]
    exact (actives_le_step h.1 _ _).trans (ih _ _ h.2)

/-- The first toppling of an active site can be made at the start. -/
private lemma move_front {x : Site d} (b a : List (Site d)) (η : Site d → Option ℕ)
    (ξ : Stacks d) (ha : x ∉ a) (hx : 0 < actives (η x))
    (hl : RetReduce.LegalFrom η ξ (a ++ x :: b)) :
    RetReduce.LegalFrom η ξ (x :: (a ++ b)) ∧
      (runFrom η ξ (x :: (a ++ b))).1 = (runFrom η ξ (a ++ x :: b)).1 := by
  induction a generalizing η ξ with
  | nil => exact ⟨hl, rfl⟩
  | cons y a ih =>
    rw [List.mem_cons, not_or] at ha
    obtain ⟨hxy, ha⟩ := ha
    rw [List.cons_append, legalFrom_cons] at hl
    obtain ⟨hy, hl⟩ := hl
    obtain ⟨h1, h2⟩ := ih (step y (top y ξ) η) (shiftAt y ξ) ha
      (lt_of_lt_of_le hx (actives_le_step hxy _ _)) hl
    rw [legalFrom_cons, top_shiftAt hxy] at h1
    obtain ⟨-, h1⟩ := h1
    have hstep : step x (top x ξ) (step y (top y ξ) η)
        = step y (top y ξ) (step x (top x ξ) η) := step_comm hxy _ _ _ hx hy
    rw [hstep, shiftAt_comm] at h1
    refine ⟨?_, ?_⟩
    · rw [List.cons_append, legalFrom_cons, legalFrom_cons, top_shiftAt (Ne.symm hxy)]
      exact ⟨hx, lt_of_lt_of_le hy (actives_le_step (Ne.symm hxy) _ _), h1⟩
    · rw [List.cons_append, List.cons_append, runFrom_cons η ξ y, ← h2,
        runFrom_cons η ξ x, runFrom_cons _ _ y, runFrom_cons _ (shiftAt y ξ) x,
        top_shiftAt (Ne.symm hxy), top_shiftAt hxy, hstep, shiftAt_comm]

/-- An active site of `S` may be toppled first. -/
theorem reach_step {η : Site d → Option ℕ} {ξ : Stacks d} {S : Set (Site d)} {v x : Site d}
    (hxS : x ∈ S) (hxv : x ≠ v) (hx : 0 < actives (η x)) :
    Reach η ξ S v ↔ Reach (step x (top x ξ) η) (shiftAt x ξ) S v := by
  constructor
  · rintro ⟨l, hS, hl, hv⟩
    by_cases hxl : x ∈ l
    · obtain ⟨a, b, rfl, ha⟩ := List.eq_append_cons_of_mem hxl
      obtain ⟨h1, h2⟩ := move_front b a η ξ ha hx hl
      rw [legalFrom_cons] at h1
      rw [← h2, runFrom_cons] at hv
      refine ⟨a ++ b, fun z hz => hS z ?_, h1.2, hv⟩
      rcases List.mem_append.1 hz with hz | hz
      · exact List.mem_append_left _ hz
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hz)
    · have hlx : RetReduce.LegalFrom η ξ (l ++ x :: []) := by
        intro k hk
        rcases Nat.lt_or_ge k l.length with h | h
        · rw [List.take_append_of_le_length h.le, List.getElem_append_left h]
          exact hl k h
        · have hk' : k = l.length := by
            rw [List.length_append, List.length_singleton] at hk
            omega
          subst hk'
          rw [List.take_left, List.getElem_append_right (le_refl _)]
          simpa using lt_of_lt_of_le hx (actives_le_run η ξ l hxl)
      obtain ⟨h1, h2⟩ := move_front [] l η ξ hxl hx hlx
      rw [List.append_nil] at h1 h2
      rw [legalFrom_cons] at h1
      refine ⟨l, hS, h1.2, ?_⟩
      rw [← runFrom_cons, h2]
      have e : ∃ c, (runFrom η ξ (l ++ [x])).1 = step x c (runFrom η ξ l).1 := by
        simp only [runFrom, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact ⟨(_, _), rfl⟩
      obtain ⟨c, e⟩ := e
      rw [e]
      exact lt_of_lt_of_le hv (actives_le_step (Ne.symm hxv) _ _)
  · rintro ⟨l, hS, hl, hv⟩
    refine ⟨x :: l, fun z hz => ?_, (legalFrom_cons _ _ _ _).2 ⟨hx, hl⟩, ?_⟩
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact hxS
      · exact hS z hz
    · rwa [runFrom_cons]

/-- A return is the release of `v` followed by topplings elsewhere which reach `v`. -/
theorem retFrom_iff_reach {η : Site d → Option ℕ} {ξ : Stacks d} {S : Set (Site d)}
    {v : Site d} :
    RetFrom η ξ v S ↔ 0 < actives (η v) ∧ Reach (step v (top v ξ) η) (shiftAt v ξ) S v := by
  rw [RetReduce.retFrom_iff]
  constructor
  · rintro ⟨l, hS, hl, hv⟩
    rw [legalFrom_cons] at hl
    rw [runFrom_cons] at hv
    exact ⟨hl.1, l, hS, hl.2, hv⟩
  · rintro ⟨h0, l, hS, hl, hv⟩
    refine ⟨l, hS, (legalFrom_cons _ _ _ _).2 ⟨h0, hl⟩, ?_⟩
    rwa [runFrom_cons]

/-! ## The first entry at a site is independent of the other entries -/

@[simp] lemma top_pre (x : Site d) (c : Instr d × Bool) (ξ : Stacks d) :
    top x (pre x c ξ) = c := by
  simp [top, pre]

@[simp] lemma shiftAt_pre (x : Site d) (c : Instr d × Bool) (ξ : Stacks d) :
    shiftAt x (pre x c ξ) = ξ := by
  refine Prod.ext (funext fun y => funext fun i => ?_) (funext fun y => funext fun i => ?_)
  all_goals
    by_cases h : y = x
    · subst h
      simp [shiftAt, pre, add_comm 1 i]
    · simp [shiftAt, pre, h]

/-- Putting an independent variable on top of one row of an i.i.d. array keeps its law. -/
private lemma measurePreserving_cons {ι X : Type*} [DecidableEq ι] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (x : ι) :
    MeasurePreserving
      (fun q : X × (ι → ℕ → X) => Function.update q.2 x (fun i => Nat.casesOn i q.1 (q.2 x)))
      (μ.prod (Measure.infinitePi fun _ : ι => Measure.infinitePi fun _ : ℕ => μ))
      (Measure.infinitePi fun _ : ι => Measure.infinitePi fun _ : ℕ => μ) := by
  set Q : Measure (ι × ℕ → X) := Measure.infinitePi fun _ => μ with hQ
  set g : X × (ι × ℕ → X) → (ι × ℕ → X) :=
    fun q j => if j.1 = x then Nat.casesOn j.2 q.1 (fun i => q.2 (x, i)) else q.2 j with hg
  set σ : ι × ℕ → ι × ℕ := fun j => (j.1, (if j.1 = x then 1 else 0) + j.2) with hσ
  have hgm : Measurable g := by
    refine measurable_pi_iff.2 fun j => ?_
    obtain ⟨y, i⟩ := j
    simp only [hg]
    split_ifs
    · cases i
      · exact measurable_fst
      · exact (measurable_pi_apply _).comp measurable_snd
    · exact (measurable_pi_apply _).comp measurable_snd
  have hσi : Function.Injective σ := by
    rintro ⟨a, i⟩ ⟨b, k⟩ h
    simp only [hσ, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exact Prod.ext rfl (Nat.add_left_cancel h)
  have hgσ : ∀ q j, g q (σ j) = q.2 j := by
    rintro q ⟨y, i⟩
    by_cases h : y = x
    · subst h
      simp [hg, hσ, add_comm 1 i]
    · simp [hg, hσ, h]
  have hg0 : ∀ q, g q (x, 0) = q.1 := fun q => by simp [hg]
  have hcases : ∀ j : ι × ℕ, j = (x, 0) ∨ ∃ k, σ k = j := by
    rintro ⟨y, i⟩
    by_cases h : y = x
    · subst h
      cases i with
      | zero => exact Or.inl rfl
      | succ i => exact Or.inr ⟨(y, i), by simp [hσ, add_comm 1 i]⟩
    · exact Or.inr ⟨(y, i), by simp [hσ, h]⟩
  have hσ0 : ∀ k, σ k ≠ (x, 0) := by
    rintro ⟨y, i⟩ h
    simp only [hσ, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp at h
  have key : (μ.prod Q).map g = Q := by
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    classical
    set A : Set X := if (x, 0) ∈ s then t (x, 0) else Set.univ with hA
    set s' := s.preimage σ hσi.injOn with hs'
    have e : g ⁻¹' Set.pi s t = A ×ˢ Set.pi s' (fun k => t (σ k)) := by
      ext q
      constructor
      · intro h
        refine ⟨?_, fun k hk => ?_⟩
        · rw [hA]
          split_ifs with h0
          · simpa only [hg0] using h (x, 0) h0
          · trivial
        · have := h (σ k) (Finset.mem_preimage.1 hk)
          rwa [hgσ] at this
      · rintro ⟨h1, h2⟩ j hj
        rcases hcases j with rfl | ⟨k, rfl⟩
        · rw [hA, ite_eq_left (show (x, 0) ∈ s from hj)] at h1
          rwa [hg0]
        · rw [hgσ]
          exact h2 k (Finset.mem_preimage.2 hj)
    have hpre : s' = (s.erase (x, 0)).preimage σ hσi.injOn := by
      ext k
      simp [hs', Finset.mem_preimage, hσ0 k]
    have hprod : ∏ k ∈ s', μ (t (σ k)) = ∏ j ∈ s.erase (x, 0), μ (t j) := by
      rw [hpre]
      refine Finset.prod_preimage σ _ hσi.injOn (fun j => μ (t j)) fun j hj hr => ?_
      rcases hcases j with rfl | hk
      · exact absurd rfl (Finset.ne_of_mem_erase hj)
      · exact absurd hk hr
    rw [Measure.map_apply hgm (MeasurableSet.pi s.countable_toSet fun i _ => ht i), e,
      Measure.prod_prod, hQ, Measure.infinitePi_pi _ fun k _ => ht (σ k), hprod, hA]
    split_ifs with h0
    · exact Finset.mul_prod_erase s (fun j => μ (t j)) h0
    · rw [measure_univ, one_mul, Finset.erase_eq_of_notMem h0]
  have hc : (Q.map (MeasurableEquiv.curry ι ℕ X))
      = Measure.infinitePi fun _ : ι => Measure.infinitePi fun _ : ℕ => μ :=
    Measure.infinitePi_map_curry (fun (_ : ι) (_ : ℕ) => μ)
  have hcurry : MeasurePreserving (MeasurableEquiv.curry ι ℕ X) Q
      (Measure.infinitePi fun _ : ι => Measure.infinitePi fun _ : ℕ => μ) :=
    ⟨(MeasurableEquiv.curry ι ℕ X).measurable, hc⟩
  have h1 : MeasurePreserving g (μ.prod Q) Q := ⟨hgm, key⟩
  have h2 := (hcurry.comp h1).comp
    ((MeasurePreserving.id μ).prod (hcurry.symm (MeasurableEquiv.curry ι ℕ X)))
  refine (congrArg (fun f => MeasurePreserving f _ _) ?_).mp h2
  funext q y i
  show g (q.1, Function.uncurry q.2) (y, i)
    = Function.update q.2 x (fun i => Nat.casesOn i q.1 (q.2 x)) y i
  by_cases h : y = x
  · subst h
    cases i <;> simp [hg, Function.uncurry]
  · simp [hg, h, Function.uncurry]

/-- The law of one instruction and bit. -/
noncomputable abbrev oneLaw (d : ℕ) (lam p : ℝ) : Measure (Instr d × Bool) :=
  (instrLaw d lam).prod (coin01 p)

lemma measurePreserving_pre {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (x : Site d) :
    MeasurePreserving (fun q : (Instr d × Bool) × Stacks d => pre x q.1 q.2)
      ((oneLaw d lam p).prod (stackLaw d lam p)) (stackLaw d lam p) := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  set P1 := Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam
  set P2 := Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => coin01 p
  have h1 := measurePreserving_cons (instrLaw d lam) x
  have h2 := measurePreserving_cons (coin01 p) x
  -- bring the two new entries next to their arrays
  have r1 := measurePreserving_prodAssoc (instrLaw d lam) (coin01 p) (P1.prod P2)
  have r2 := (MeasurePreserving.id (instrLaw d lam)).prod
    ((measurePreserving_prodAssoc (coin01 p) P1 P2).symm MeasurableEquiv.prodAssoc)
  have r3 := (MeasurePreserving.id (instrLaw d lam)).prod
    ((Measure.measurePreserving_swap (μ := coin01 p) (ν := P1)).prod (MeasurePreserving.id P2))
  have r4 := (MeasurePreserving.id (instrLaw d lam)).prod
    (measurePreserving_prodAssoc P1 (coin01 p) P2)
  have r5 := (measurePreserving_prodAssoc (instrLaw d lam) P1 ((coin01 p).prod P2)).symm
    MeasurableEquiv.prodAssoc
  exact (h1.prod h2).comp (r5.comp (r4.comp (r3.comp (r2.comp r1))))

/-- The probability of an event of the stacks, by the first instruction and bit at `x`. -/
theorem measure_split {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (x : Site d)
    {E : Set (Stacks d)} (hE : MeasurableSet E) :
    stackLaw d lam p E
      = ∫⁻ c, stackLaw d lam p {ξ | pre x c ξ ∈ E} ∂oneLaw d lam p := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : SFinite (stackLaw d lam p) := by
    unfold stackLaw
    infer_instance
  have h := measurePreserving_pre (p := p) hd hlam x
  rw [← h.measure_preimage hE.nullMeasurableSet, Measure.prod_apply (h.measurable hE)]
  rfl

theorem real_split {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (x : Site d)
    {E : Set (Stacks d)} (hE : MeasurableSet E) :
    (stackLaw d lam p).real E
      = ∫ c, (stackLaw d lam p).real {ξ | pre x c ξ ∈ E} ∂oneLaw d lam p := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (stackLaw d lam p) := by
    unfold stackLaw
    infer_instance
  have h := (measurePreserving_pre (p := p) hd hlam x).measurable hE
  rw [measureReal_def, measure_split hd hlam x hE]
  exact (integral_toReal (measurable_measure_prodMk_left h).aemeasurable
    (ae_of_all _ fun _ => measure_lt_top _ _)).symm

/-- The average over one instruction and bit, written out. -/
theorem integral_oneLaw {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (f : Instr d × Bool → ℝ) :
    ∫ c, f c ∂oneLaw d lam p
      = sOf lam * (p * f (none, true) + (1 - p) * f (none, false))
        + uOf lam * tauOf d
          * ∑ e : Fin d × Bool, (p * f (some e, true) + (1 - p) * f (some e, false)) := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : MeasurableSingletonClass (Instr d) := ⟨fun _ => trivial⟩
  have hc : coin01 p = coin p := by
    unfold coin01
    rw [min_eq_left hp.2, max_eq_right hp.1]
  have hs : sOf lam = lam / (1 + lam) := rfl
  have hu : uOf lam * tauOf d = 1 / ((1 + lam) * (2 * d)) := by
    have : (1 : ℝ) + lam ≠ 0 := by positivity
    have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    unfold uOf sOf tauOf
    field_simp
    ring
  have hnone : (instrLaw d lam).real {none} = sOf lam := by
    have : (0 : ℝ) ≤ lam / (1 + lam) := by positivity
    rw [measureReal_def, instrLaw]
    simp [hs, ENNReal.toReal_ofReal this]
  have hsome : ∀ e : Fin d × Bool, (instrLaw d lam).real {some e} = uOf lam * tauOf d := by
    intro e
    have : (0 : ℝ) ≤ 1 / ((1 + lam) * (2 * d)) := by positivity
    have e1 : instrLaw d lam {some e} = ENNReal.ofReal (1 / ((1 + lam) * (2 * d))) := by
      classical
      rw [instrLaw, Measure.add_apply, Measure.smul_apply, Measure.coe_finsetSum,
        Finset.sum_apply, Finset.sum_eq_single e]
      · simp
      · intro e' _ he
        simp [he]
      · simp
    rw [measureReal_def, e1, ENNReal.toReal_ofReal this, hu]
  have htrue : (coin01 p).real {true} = p := by
    rw [hc, measureReal_def, coin]
    simp [ENNReal.toReal_ofReal hp.1]
  have hfalse : (coin01 p).real {false} = 1 - p := by
    have : (0 : ℝ) ≤ 1 - p := by linarith [hp.2]
    rw [hc, measureReal_def, coin]
    simp [ENNReal.toReal_ofReal this]
  have hpair : ∀ c : Instr d × Bool,
      (oneLaw d lam p).real {c} = (instrLaw d lam).real {c.1} * (coin01 p).real {c.2} := by
    intro c
    rw [← measureReal_prod_prod, Set.singleton_prod_singleton]
  rw [integral_fintype .of_finite]
  simp only [hpair, smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_bool,
    hnone, hsome, htrue, hfalse]
  rw [Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

lemma measurable_shiftAt (x : Site d) : Measurable (shiftAt x) := by
  refine Measurable.prodMk ?_ ?_
  all_goals
    refine measurable_pi_iff.2 fun y => measurable_pi_iff.2 fun i => ?_
  · exact (measurable_pi_apply _).comp ((measurable_pi_apply y).comp measurable_fst)
  · exact (measurable_pi_apply _).comp ((measurable_pi_apply y).comp measurable_snd)

/-- Any property of a site after a fixed list of topplings is measurable in the stacks. -/
lemma measurableSet_run (l : List (Site d)) (z : Site d) (P : Option ℕ → Prop)
    (η : Site d → Option ℕ) : MeasurableSet {ξ : Stacks d | P ((runFrom η ξ l).1 z)} := by
  induction l generalizing η with
  | nil => exact MeasurableSet.const (P (η z))
  | cons x l ih =>
    have : MeasurableSingletonClass (Instr d) := ⟨fun _ => trivial⟩
    have htop : Measurable (top (d := d) x) :=
      ((measurable_pi_apply 0).comp ((measurable_pi_apply x).comp measurable_fst)).prodMk
        ((measurable_pi_apply 0).comp ((measurable_pi_apply x).comp measurable_snd))
    have e : {ξ : Stacks d | P ((runFrom η ξ (x :: l)).1 z)}
        = ⋃ c : Instr d × Bool, top x ⁻¹' {c}
          ∩ shiftAt x ⁻¹' {ξ | P ((runFrom (step x c η) ξ l).1 z)} := by
      ext ξ
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, runFrom_cons]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨c, hc, h⟩ => hc ▸ h⟩
    rw [e]
    exact MeasurableSet.iUnion fun c =>
      (htop (measurableSet_singleton c)).inter (measurable_shiftAt x (ih _))

lemma measurableSet_reach (η : Site d → Option ℕ) (S : Set (Site d)) (v : Site d) :
    MeasurableSet {ξ : Stacks d | Reach η ξ S v} := by
  have h : ∀ (m : List (Site d)) (x : Site d),
      MeasurableSet {ξ : Stacks d | 0 < actives ((runFrom η ξ m).1 x)} := fun m x =>
    measurableSet_run m x (fun o => 0 < actives o) η
  have e : {ξ : Stacks d | Reach η ξ S v}
      = ⋃ (l : List (Site d)) (_ : ∀ x ∈ l, x ∈ S),
          (⋂ (k : ℕ) (hk : k < l.length),
              {ξ | 0 < actives ((runFrom η ξ (l.take k)).1 l[k])})
            ∩ {ξ | 0 < actives ((runFrom η ξ l).1 v)} := by
    ext ξ
    simp only [Reach, RetReduce.LegalFrom, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, exists_prop]
  rw [e]
  exact MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ =>
    (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => h _ _).inter (h _ _)

/-- The probability of reaching `v` is its average over the first toppling at an active site. -/
theorem real_reach_step {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam) {η : Site d → Option ℕ}
    {S : Set (Site d)} {v x : Site d} (hxS : x ∈ S) (hxv : x ≠ v) (hx : 0 < actives (η x)) :
    (stackLaw d lam p).real {ξ | Reach η ξ S v}
      = ∫ c, (stackLaw d lam p).real {ξ | Reach (step x c η) ξ S v} ∂oneLaw d lam p := by
  rw [real_split hd hlam x (measurableSet_reach η S v)]
  refine integral_congr_ae (ae_of_all _ fun c => ?_)
  refine congrArg _ (Set.ext fun ξ => ?_)
  simp only [Set.mem_ofPred_eq, reach_step hxS hxv hx, top_pre, shiftAt_pre]

/-! ## What `Reach` depends on -/

/-- The value at `z` after the topplings depends only on the initial value at `z`. -/
lemma run_congr (ξ : Stacks d) (l : List (Site d)) {η η' : Site d → Option ℕ} {z : Site d}
    (h : η z = η' z) : (runFrom η ξ l).1 z = (runFrom η' ξ l).1 z := by
  induction l generalizing η η' ξ with
  | nil => exact h
  | cons x l ih =>
    rw [runFrom_cons, runFrom_cons]
    exact ih _ (by simp only [step, useK_apply, h])

lemma reach_of_agree {η η' : Site d → Option ℕ} {ξ : Stacks d} {S : Set (Site d)} {v : Site d}
    (h : ∀ z, z ∈ S ∨ z = v → η z = η' z) (hr : Reach η ξ S v) : Reach η' ξ S v := by
  obtain ⟨l, hS, hl, hv⟩ := hr
  refine ⟨l, hS, fun k hk => ?_, ?_⟩
  · rw [← run_congr ξ _ (h _ (Or.inl (hS _ (List.getElem_mem hk))))]
    exact hl k hk
  · rwa [← run_congr ξ _ (h _ (Or.inr rfl))]

lemma reach_congr {η η' : Site d → Option ℕ} {ξ : Stacks d} {S : Set (Site d)} {v : Site d}
    (h : ∀ z, z ∈ S ∨ z = v → η z = η' z) : Reach η ξ S v ↔ Reach η' ξ S v :=
  ⟨reach_of_agree h, reach_of_agree fun z hz => (h z hz).symm⟩

lemma reach_of_active {η : Site d → Option ℕ} (ξ : Stacks d) (S : Set (Site d)) {v : Site d}
    (h : 0 < actives (η v)) : Reach η ξ S v :=
  ⟨[], by simp, fun k hk => by simp at hk, h⟩

lemma not_reach {η : Site d → Option ℕ} (ξ : Stacks d) {S : Set (Site d)} {v : Site d}
    (hS : ∀ x ∈ S, actives (η x) = 0) (hv : actives (η v) = 0) : ¬Reach η ξ S v := by
  rintro ⟨l, hl, hleg, hr⟩
  cases l with
  | nil =>
    change 0 < actives (η v) at hr
    omega
  | cons x l =>
    have h1 := ((legalFrom_cons _ _ _ _).1 hleg).1
    have h2 := hS x (hl x List.mem_cons_self)
    omega

lemma reach_mono {η : Site d → Option ℕ} {ξ : Stacks d} {S T : Set (Site d)} {v : Site d}
    (h : S ⊆ T) (hr : Reach η ξ S v) : Reach η ξ T v := by
  obtain ⟨l, hS, hl, hv⟩ := hr
  exact ⟨l, fun x hx => h (hS x hx), hl, hv⟩

private lemma top_pre_of_ne {x y : Site d} (h : y ≠ x) (c : Instr d × Bool) (ξ : Stacks d) :
    top y (pre x c ξ) = top y ξ := by
  simp [top, pre, h]

private lemma shiftAt_pre_of_ne {x y : Site d} (h : y ≠ x) (c : Instr d × Bool)
    (ξ : Stacks d) : shiftAt y (pre x c ξ) = pre x c (shiftAt y ξ) := by
  refine Prod.ext (funext fun z => funext fun i => ?_) (funext fun z => funext fun i => ?_)
  all_goals
    by_cases hz : z = x
    · subst hz
      simp [shiftAt, pre, h.symm]
    · simp [shiftAt, pre, hz]

private lemma run_pre {x : Site d} (c : Instr d × Bool) (l : List (Site d)) (h : x ∉ l)
    (η : Site d → Option ℕ) (ξ : Stacks d) :
    (runFrom η (pre x c ξ) l).1 = (runFrom η ξ l).1 := by
  induction l generalizing η ξ with
  | nil => rfl
  | cons y l ih =>
    rw [List.mem_cons, not_or] at h
    rw [runFrom_cons, runFrom_cons, top_pre_of_ne (Ne.symm h.1),
      shiftAt_pre_of_ne (Ne.symm h.1), ih h.2]

/-- The stacks at a site outside `S` play no role. -/
lemma reach_pre_of_notMem {η : Site d → Option ℕ} {ξ : Stacks d} {S : Set (Site d)}
    {v x : Site d} (h : x ∉ S) (c : Instr d × Bool) :
    Reach η (pre x c ξ) S v ↔ Reach η ξ S v := by
  have e : ∀ l : List (Site d), (∀ y ∈ l, y ∈ S) →
      (RetReduce.LegalFrom η (pre x c ξ) l ↔ RetReduce.LegalFrom η ξ l) ∧
        (runFrom η (pre x c ξ) l).1 = (runFrom η ξ l).1 := by
    intro l hl
    have hx : ∀ m : List (Site d), m.Sublist l → x ∉ m := fun m hm hxm =>
      h (hl x (hm.subset hxm))
    refine ⟨forall₂_congr fun k hk => ?_, run_pre c l (hx l (List.Sublist.refl l)) η ξ⟩
    rw [run_pre c _ (hx _ (List.take_sublist k l))]
  constructor
  all_goals
    rintro ⟨l, hS, hl, hv⟩
    refine ⟨l, hS, ?_, ?_⟩
  · exact (e l hS).1.1 hl
  · rwa [(e l hS).2] at hv
  · exact (e l hS).1.2 hl
  · rwa [(e l hS).2]

/-- Toppling an active site of `S` first, with the instruction and bit `c`. -/
lemma reach_pre_of_mem {η : Site d → Option ℕ} {ξ : Stacks d} {S : Set (Site d)} {v x : Site d}
    (hxS : x ∈ S) (hxv : x ≠ v) (hx : 0 < actives (η x)) (c : Instr d × Bool) :
    Reach η (pre x c ξ) S v ↔ Reach (step x c η) ξ S v := by
  rw [reach_step hxS hxv hx, top_pre, shiftAt_pre]

end OneStep

end ArwHighDim.Seeded
