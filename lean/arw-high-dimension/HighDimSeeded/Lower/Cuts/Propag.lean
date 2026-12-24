/-
Cut of the row `PropagStmt` (`ord:eq:prop`, o.427-441).
  `PropSeenStmt`    what has been discovered stays; each used site is processed for the first
                    time exactly once, and its first vertex is the one processed then
  `PropChildStmt`   a retained jump by the first instruction of a new site to an undiscovered
                    site creates its first vertex as a child
  `PropUnreadStmt`  before a site is processed the run does not depend on its first instruction
  `PropMeasStmt`    the state after `N` moves is measurable
  `PropSampleStmt`  an unread first instruction is independent of the event
  `PropTriStmt`     the distance of the forest
`propagStmt_of_cut` (proved here) proves `PropagStmt` from these and from the rows
`ExploStmt` and `ExploMeasStmt`: the two cases for a neighbour, and the charging.

"o." is orders.tex (173b5ae64274).
-/
import HighDimSeeded.Lower.Cuts.Rules

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-- The state after `N` moves of the exploration. -/
noncomputable def propRun (α : Torus d n →₀ ℕ) (H : ℕ) (κ : KEnvV (Torus d n) d) (N : ℕ) :
    Exp d n :=
  (Exp.step κ H)^[N] (Exp.start α κ.1.1)

/-- `w` has been discovered: it has an accepted vertex, or a delivery to it is queued. -/
def propSeen (E : Exp d n) (w : Torus d n) : Prop := E.used w ∨ ∃ a, (w, a) ∈ E.queue

/-- The next move is the first processing of the site `y`, at the address `a`. -/
def propFirstAt (E : Exp d n) (y : Torus d n) (a : Vtx) : Prop :=
  E.forest = true ∧ E.queue.head? = some (y, a) ∧ ¬ E.used y

/-- The environment with the first instruction and retention at `y` replaced. -/
def propSet (κ : KEnvV (Torus d n) d) (y : Torus d n) (i : Instr d) (b : Bool) :
    KEnvV (Torus d n) d :=
  ((κ.1.1, Function.update κ.1.2 y (Function.update (κ.1.2 y) 0 i)),
    Function.update κ.2 y (Function.update (κ.2 y) 0 b))

/-! ## The parts -/

/-- o.421-432: facts of the run which hold for every environment. -/
def PropSeenStmt : Prop :=
  ∀ (d n H : ℕ) (κ : KEnvV (Torus d n) d) (α : Torus d n →₀ ℕ),
    (∀ N M w, N ≤ M → propSeen (propRun α H κ N) w → propSeen (propRun α H κ M) w) ∧
    (∀ N M x v, N ≤ M → (propRun α H κ N).first x = some v →
      (propRun α H κ M).first x = some v) ∧
    (∀ N y a, propFirstAt (propRun α H κ N) y a → (propRun α H κ (N + 1)).first y = some a) ∧
    (∀ N M y a b, propFirstAt (propRun α H κ N) y a → propFirstAt (propRun α H κ M) y b →
      N = M) ∧
    ((∃ N, (propRun α H κ N).done) →
      (∀ N x v, (propRun α H κ N).first x = some v → (explo α H κ).first x = some v) ∧
      (∀ N w, propSeen (propRun α H κ N) w → (explo α H κ).used w) ∧
      ∀ y, (explo α H κ).used y → ∃ N a, propFirstAt (propRun α H κ N) y a)

/-- o.436-438: the child made by the first instruction. -/
def PropChildStmt : Prop :=
  ∀ (d n H : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 →
    p ∈ Set.Ico (0 : ℝ) 1 → ∀ α : Torus d n →₀ ℕ, ∀ᵐ κ ∂lawT d n lam r p,
      (∃ N, (propRun α H κ N).done) →
      ∀ (N : ℕ) (y : Torus d n) (a : Vtx) (e : Fin d × Bool),
        propFirstAt (propRun α H κ N) y a → κ.1.2 y 0 = some e → κ.2 y 0 = true →
        ¬ propSeen (propRun α H κ N) (tstep y e) →
          propSeen (propRun α H κ (N + 1)) (tstep y e) ∧
            (explo α H κ).first (tstep y e) = some (a.1, a.2 ++ [0])

/-- The variables at an unused site are unread. -/
def PropUnreadStmt : Prop :=
  ∀ (d n H : ℕ) (κ : KEnvV (Torus d n) d) (α : Torus d n →₀ ℕ) (y : Torus d n) (i : Instr d)
    (b : Bool) (N : ℕ), ¬ (propRun α H κ N).used y →
      propRun α H (propSet κ y i b) N = propRun α H κ N

/-- The run is measurable. -/
def PropMeasStmt : Prop :=
  ∀ (d n H N : ℕ) (α : Torus d n →₀ ℕ) (B : Set (Exp d n)),
    MeasurableSet {κ : KEnvV (Torus d n) d | propRun α H κ N ∈ B}

/-- Independence of the first instruction and retention at `y` from an event which does not
read them. -/
def PropSampleStmt : Prop :=
  ∀ (d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Icc (0 : ℝ) 1 →
    ∀ (y : Torus d n) (e : Fin d × Bool) (A : Set (KEnvV (Torus d n) d)), MeasurableSet A →
      (∀ κ i b, propSet κ y i b ∈ A ↔ κ ∈ A) →
      (lawT d n lam r p).real (A ∩ {κ | κ.1.2 y 0 = some e ∧ κ.2 y 0 = true})
        = uOf lam / (2 * d) * p * (lawT d n lam r p).real A

/-- o.424-426: the distance of the forest is a distance, and a child is at distance `1`. -/
def PropTriStmt : Prop :=
  (∀ a b c : Vtx, distg a c ≤ distg a b + distg b c) ∧ (∀ a b : Vtx, distg a b = distg b a) ∧
    (∀ a : Vtx, distg a a = 0) ∧ ∀ a : Vtx, distg a (a.1, a.2 ++ [0]) = 1

/-! ## Shared by the row -/

lemma prop_prob (hd : 0 < d) {lam r p : ℝ} (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (lawT d n lam r p) := by
  have h1 : IsProbabilityMeasure (instrLaw d lam) := by
    constructor
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    unfold instrLaw
    simp only [Measure.coe_add, Pi.add_apply, Measure.smul_apply, Measure.coe_finsetSum,
      Finset.sum_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one]
    congr 1
    push_cast
    field_simp
    ring
  have h2 : IsProbabilityMeasure (coin r) := by
    constructor
    simp only [coin, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hr.1 (by linarith [hr.2])]
    simp
  unfold lawT lawKV
  infer_instance

lemma prop_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {s t : Set Ω} (h : ∀ᵐ x ∂μ, x ∈ s → x ∈ t) : μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

lemma prop_walk_nonneg (k : ℕ) (x y : Torus d n) : 0 ≤ (walkT d n ^ k) x y := by
  induction k generalizing x y with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun w _ => mul_nonneg (ih x w) (by unfold walkT; positivity)

lemma prop_walk_symm (k : ℕ) (x y : Torus d n) :
    (walkT d n ^ k) x y = (walkT d n ^ k) y x := by
  have h1 : (walkT d n).IsSymm := by
    refine Matrix.IsSymm.ext fun v w => ?_
    have hflip : ∀ (a b : Torus d n) (e : Fin d × Bool), tstep a e = b →
        tstep b (e.1, !e.2) = a := by
      intro a b e h
      subst h
      funext i
      obtain ⟨j, s⟩ := e
      by_cases hi : i = j
      · subst hi
        cases s <;> simp [tstep]
      · simp [tstep, hi]
    unfold walkT
    congr 2
    refine Finset.card_bij' (fun e _ => (e.1, !e.2)) (fun e _ => (e.1, !e.2)) ?_ ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact hflip _ _ _ he
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact hflip _ _ _ he
    · intro e _
      simp
    · intro e _
      simp
  exact (h1.pow k).apply y x

lemma prop_walk_row (hd : 0 < d) (k : ℕ) (x : Torus d n) : ∑ y, (walkT d n ^ k) x y = 1 := by
  have h1 : ∀ v : Torus d n, ∑ w, walkT d n v w = 1 := by
    intro v
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    unfold walkT
    rw [← Finset.sum_div, ← Nat.cast_sum,
      ← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _), Finset.card_univ]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    field_simp
  induction k generalizing x with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    simp only [pow_succ', Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ih, mul_one, h1]

lemma prop_Qfar (μ : Measure (KEnvV (Torus d n) d)) [IsFiniteMeasure μ]
    (W : Torus d n → Torus d n → ℝ) (F : Torus d n → Torus d n → Set (KEnvV (Torus d n) d))
    (hF : ∀ x y, MeasurableSet (F x y)) :
    ∫ κ, (∑ x, ∑ y, W x y * ind (F x y) κ) ∂μ = ∑ x, ∑ y, W x y * μ.real (F x y) := by
  have hi : ∀ x y, Integrable (fun κ => W x y * ind (F x y) κ) μ := fun x y =>
    ((integrable_const (1 : ℝ)).indicator (hF x y)).const_mul _
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hi x y]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul]
  exact congrArg _ (integral_indicator_one (hF x y))

/-! ## The row -/

theorem propagStmt_of_cut (exploS : ExploStmt) (exploMeas : ExploMeasStmt) (seen : PropSeenStmt)
    (child : PropChildStmt) (unread : PropUnreadStmt) (meas : PropMeasStmt)
    (sample : PropSampleStmt) (tri : PropTriStmt) : PropagStmt := by
  intro lam hlam H p₀ hp₀
  obtain ⟨tri3, triS, tri0, tri1⟩ := tri
  obtain ⟨d₁, h₁⟩ := shift_mem hlam
  have hu : 0 < uOf lam := by
    unfold uOf sOf
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  refine ⟨2 + 2 / (uOf lam * p₀), d₁, fun d hd => ⟨0, fun n _ z p hz hp α ℓ t hℓ ht => ?_⟩⟩
  dsimp only
  obtain ⟨hd1, hr⟩ := h₁ d hd
  set r := sOf lam + z * tauOf d with hrdef
  have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self (hr z hz)
  have hp0 : 0 < p := hp₀.trans_le hp.1
  have hpI : p ∈ Set.Ico (0 : ℝ) 1 := ⟨hp0.le, hp.2⟩
  set μ := lawT d n lam r p with hμ
  have : IsProbabilityMeasure μ := prop_prob hd1 hlam hr01
  obtain ⟨_, hexp⟩ := exploS H
  have hterm : ∀ᵐ κ ∂μ, ∃ N, (propRun α H κ N).done :=
    (hexp d n lam r p hd1 hlam hr01 hpI α).mono fun κ h => h.1
  set F : ℕ → Torus d n → Torus d n → Set (KEnvV (Torus d n) d) :=
    fun s x y => {κ | (explo α H κ).far s x y} with hFdef
  have hFm : ∀ s x y, MeasurableSet (F s x y) := fun s x y =>
    (exploMeas d n H s α x y ∅).1
  have hQ : ∀ k s : ℕ, Qfar lam r p α H k s
      = ∑ x, ∑ y, (walkT d n ^ k) x y * μ.real (F s x y) := fun k s =>
    prop_Qfar μ _ (F s) (hFm s)
  set W := walkT d n with hW
  set V := walkT d n ^ (ℓ - 1) with hV
  have hW0 : ∀ x y, 0 ≤ W x y := fun x y => by
    have := prop_walk_nonneg 1 x y
    rwa [pow_one] at this
  have hV0 : ∀ x y, 0 ≤ V x y := fun x y => prop_walk_nonneg _ x y
  have hWs : ∀ x y, W x y = W y x := fun x y => by
    have := prop_walk_symm 1 x y
    rwa [pow_one] at this
  have hWr : ∀ x, ∑ y, W x y = 1 := fun x => by
    have := prop_walk_row (n := n) hd1 1 x
    rwa [pow_one] at this
  have hVr : ∀ x, ∑ y, V x y = 1 := fun x => prop_walk_row hd1 _ x
  -- "`x` is processed before `y`"
  set B : Torus d n → Torus d n → Set (KEnvV (Torus d n) d) := fun x y =>
    F t x y ∩ {κ | ∃ N a v, propFirstAt (propRun α H κ N) y a ∧
      (propRun α H κ N).first x = some v} with hBdef
  have horient : ∀ x y, μ.real (F t x y) ≤ μ.real (B x y) + μ.real (B y x) := by
    intro x y
    refine (prop_mono (t := B x y ∪ B y x) (hterm.mono fun κ hdone hfar => ?_)).trans
      (measureReal_union_le _ _)
    obtain ⟨_, hfst, hnow, _, hend⟩ := seen d n H κ α
    obtain ⟨_, _, hus⟩ := hend hdone
    have hfar' : (explo α H κ).far t x y := hfar
    obtain ⟨hxy, v, w, hv, hw, hlt⟩ := hfar'
    have used_of : ∀ (z : Torus d n) (u : Vtx), (explo α H κ).first z = some u →
        (explo α H κ).used z := by
      intro z u h
      obtain ⟨q, hq, _⟩ := Option.map_eq_some_iff.1 h
      have h1 := List.find?_some hq
      simp only [decide_eq_true_eq] at h1
      exact ⟨q.2, h1 ▸ List.mem_of_find?_eq_some hq⟩
    obtain ⟨Nx, a, hx⟩ := hus x (used_of x v hv)
    obtain ⟨Ny, b, hy⟩ := hus y (used_of y w hw)
    rcases lt_trichotomy Nx Ny with h | h | h
    · exact Or.inl ⟨hfar, Ny, b, a, hy, hfst _ _ _ _ h (hnow _ _ _ hx)⟩
    · subst h
      exact absurd (congrArg Prod.fst (Option.some.inj (hx.2.1.symm.trans hy.2.1))) hxy
    · refine Or.inr ⟨?_, Nx, a, b, hx, hfst _ _ _ _ h (hnow _ _ _ hy)⟩
      exact ⟨hxy.symm, w, v, hw, hv, by rwa [triS]⟩
  -- the neighbour `w` of `y` is not yet discovered
  set N : Torus d n → Torus d n → Torus d n → Set (KEnvV (Torus d n) d) := fun x y w =>
    {κ | ∃ k a v, propFirstAt (propRun α H κ k) y a ∧ (propRun α H κ k).first x = some v ∧
      (t : ℕ∞) < distg v a ∧ ¬ propSeen (propRun α H κ k) w} with hNdef
  have hNm : ∀ x y w, MeasurableSet (N x y w) := by
    intro x y w
    have : N x y w = ⋃ k, {κ | propRun α H κ k ∈ {E : Exp d n | ∃ a v, propFirstAt E y a ∧
        E.first x = some v ∧ (t : ℕ∞) < distg v a ∧ ¬ propSeen E w}} := by
      ext κ
      simp only [hNdef, Set.mem_iUnion, Set.mem_ofPred_eq]
    rw [this]
    exact MeasurableSet.iUnion fun k => meas d n H k α _
  have hNinv : ∀ x y w κ i b, propSet κ y i b ∈ N x y w ↔ κ ∈ N x y w := by
    intro x y w κ i b
    constructor
    · rintro ⟨k, a, v, h1, h2⟩
      have h3 := unread d n H (propSet κ y i b) α y (κ.1.2 y 0) (κ.2 y 0) k h1.2.2
      have h4 : propSet (propSet κ y i b) y (κ.1.2 y 0) (κ.2 y 0) = κ := by
        unfold propSet
        simp
      rw [h4] at h3
      exact ⟨k, a, v, h3 ▸ h1, h3 ▸ h2⟩
    · rintro ⟨k, a, v, h1, h2⟩
      have h3 := unread d n H κ α y i b k h1.2.2
      exact ⟨k, a, v, h3.symm ▸ h1, h3.symm ▸ h2⟩
  have hsplit : ∀ x y w, μ.real (B x y)
      ≤ μ.real (F (t / 2) w x) + μ.real (F (t / 2) w y) + μ.real (N x y w) := by
    intro x y w
    refine (prop_mono (t := (F (t / 2) w x ∪ F (t / 2) w y) ∪ N x y w)
      (hterm.mono fun κ hdone hB => ?_)).trans ((measureReal_union_le _ _).trans
        (add_le_add (measureReal_union_le _ _) le_rfl))
    obtain ⟨_, hfst, hnow, _, hend⟩ := seen d n H κ α
    obtain ⟨hpers, hsee, _⟩ := hend hdone
    obtain ⟨hfar, k, a, v, hfa, hxv⟩ := hB
    have hfar' : (explo α H κ).far t x y := hfar
    obtain ⟨_, v', w', hv', hw', hlt⟩ := hfar'
    have hv : (explo α H κ).first x = some v := hpers _ _ _ hxv
    have ha : (explo α H κ).first y = some a := hpers _ _ _ (hnow _ _ _ hfa)
    rw [hv] at hv'
    rw [ha] at hw'
    cases Option.some.inj hv'
    cases Option.some.inj hw'
    by_cases hs : propSeen (propRun α H κ k) w
    · left
      obtain ⟨q, hq⟩ := hsee _ _ hs
      have : ∃ c, (explo α H κ).first w = some c := by
        unfold Exp.first
        cases h : (explo α H κ).acc.find? fun q => decide (q.1 = w) with
        | none => exact absurd (List.find?_eq_none.1 h _ hq) (by simp)
        | some q' => exact ⟨q'.2, rfl⟩
      obtain ⟨c, hc⟩ := this
      have h2 : ((t / 2 : ℕ) : ℕ∞) < distg c v ∨ ((t / 2 : ℕ) : ℕ∞) < distg c a := by
        by_contra hcon
        rw [not_or, not_lt, not_lt] at hcon
        have h3 : distg v a ≤ ((t / 2 : ℕ) : ℕ∞) + ((t / 2 : ℕ) : ℕ∞) := by
          refine (tri3 v c a).trans (add_le_add ?_ hcon.2)
          rw [triS]
          exact hcon.1
        have h4 : (t : ℕ∞) < ((t / 2 + t / 2 : ℕ) : ℕ∞) := by
          rw [Nat.cast_add]
          exact hlt.trans_le h3
        have h5 := ENat.natCast_lt_natCast.1 h4
        omega
      have hne : ∀ (z : Torus d n) (u : Vtx), (explo α H κ).first z = some u →
          ((t / 2 : ℕ) : ℕ∞) < distg c u → w ≠ z := by
        intro z u hz h hwz
        subst hwz
        rw [hc] at hz
        cases Option.some.inj hz
        rw [tri0] at h
        exact not_lt_bot h
      rcases h2 with h2 | h2
      · exact Or.inl ⟨hne x v hv h2, c, v, hc, hv, h2⟩
      · exact Or.inr ⟨hne y a ha h2, c, a, hc, ha, h2⟩
    · exact Or.inr ⟨k, a, v, hfa, hxv, hlt, hs⟩
  -- the charging of the new children
  set J : Torus d n → Fin d × Bool → Set (KEnvV (Torus d n) d) := fun y e =>
    {κ | κ.1.2 y 0 = some e ∧ κ.2 y 0 = true} with hJdef
  have hJm : ∀ y e, MeasurableSet (J y e) := by
    intro y e
    have h1 : Measurable fun κ : KEnvV (Torus d n) d => κ.1.2 y 0 :=
      (measurable_pi_apply 0).comp ((measurable_pi_apply y).comp (measurable_snd.comp
        measurable_fst))
    have h2 : Measurable fun κ : KEnvV (Torus d n) d => κ.2 y 0 :=
      (measurable_pi_apply 0).comp ((measurable_pi_apply y).comp measurable_snd)
    exact (h1 (MeasurableSet.of_discrete (s := {some e}))).inter
      (h2 (MeasurableSet.of_discrete (s := {true})))
  have hchild : ∀ᵐ κ ∂μ, (∃ N, (propRun α H κ N).done) →
      ∀ (k : ℕ) (y : Torus d n) (a : Vtx) (e : Fin d × Bool),
        propFirstAt (propRun α H κ k) y a → κ.1.2 y 0 = some e → κ.2 y 0 = true →
        ¬ propSeen (propRun α H κ k) (tstep y e) →
          propSeen (propRun α H κ (k + 1)) (tstep y e) ∧
            (explo α H κ).first (tstep y e) = some (a.1, a.2 ++ [0]) :=
    child d n H lam r p hd1 hlam hr01 hpI α
  have hcharge : ∀ x w, ∑ y, W y w * μ.real (N x y w)
      ≤ μ.real (F (t / 2) w x) / (uOf lam * p) := by
    intro x w
    set I : Finset (Torus d n × (Fin d × Bool)) :=
      Finset.univ.filter fun q => tstep q.1 q.2 = w with hI
    set S : Torus d n × (Fin d × Bool) → Set (KEnvV (Torus d n) d) :=
      fun q => N x q.1 w ∩ J q.1 q.2 with hS
    have h1 : ∑ y, W y w * μ.real (N x y w) = (∑ q ∈ I, μ.real (S q)) / (uOf lam * p) := by
      rw [eq_div_iff (mul_pos hu hp0).ne', Finset.sum_mul]
      rw [hI, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      have h2 : ∀ e : Fin d × Bool, (if tstep y e = w then μ.real (S (y, e)) else 0)
          = if tstep y e = w then uOf lam / (2 * d) * p * μ.real (N x y w) else 0 := by
        intro e
        congr 1
        exact sample d n lam r p hd1 hlam hr01 ⟨hp0.le, hp.2.le⟩ y e _ (hNm x y w)
          (hNinv x y w)
      rw [Finset.sum_congr rfl fun e _ => h2 e, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul]
      simp only [hW, walkT]
      ring
    rw [h1]
    refine div_le_div_of_nonneg_right ?_ (mul_pos hu hp0).le
    set G : Torus d n × (Fin d × Bool) → Set (KEnvV (Torus d n) d) := fun q =>
      S q ∩ {κ | ∃ k a, propFirstAt (propRun α H κ k) q.1 a ∧
        ¬ propSeen (propRun α H κ k) w ∧ propSeen (propRun α H κ (k + 1)) w} with hG
    have hSG : ∀ q ∈ I, ∀ᵐ κ ∂μ, κ ∈ S q → κ ∈ G q ∧ κ ∈ F (t / 2) w x := by
      intro q hq
      have hqw : tstep q.1 q.2 = w := (Finset.mem_filter.1 hq).2
      filter_upwards [hterm, hchild] with κ hdone hch hSq
      obtain ⟨⟨k, a, v, hfa, hxv, hlt, hns⟩, hj⟩ := hSq
      obtain ⟨_, _, _, _, hend⟩ := seen d n H κ α
      obtain ⟨hpers, _, _⟩ := hend hdone
      obtain ⟨hs1, hc⟩ := hch hdone k q.1 a q.2 hfa hj.1 hj.2 (hqw.symm ▸ hns)
      rw [hqw] at hs1 hc
      refine ⟨⟨⟨⟨k, a, v, hfa, hxv, hlt, hns⟩, hj⟩, k, a, hfa, hns, hs1⟩, ?_⟩
      have hv : (explo α H κ).first x = some v := hpers _ _ _ hxv
      have h2 : ((t / 2 : ℕ) : ℕ∞) < distg (a.1, a.2 ++ [0]) v := by
        by_contra hcon
        rw [not_lt] at hcon
        have h3 : distg v a ≤ ((t / 2 : ℕ) : ℕ∞) + 1 := by
          refine (tri3 v (a.1, a.2 ++ [0]) a).trans (add_le_add ?_ ?_)
          · rw [triS]
            exact hcon
          · rw [triS, tri1]
        have h4 : (t : ℕ∞) < ((t / 2 + 1 : ℕ) : ℕ∞) := by
          rw [Nat.cast_add, Nat.cast_one]
          exact hlt.trans_le h3
        have h5 := ENat.natCast_lt_natCast.1 h4
        omega
      refine ⟨fun hwx => ?_, _, v, hc, hv, h2⟩
      apply hns
      obtain ⟨_, hfst, _, _, _⟩ := seen d n H κ α
      left
      obtain ⟨b, hb, _⟩ := Option.map_eq_some_iff.1 hxv
      have h6 := List.find?_some hb
      simp only [decide_eq_true_eq] at h6
      exact ⟨b.2, hwx.symm ▸ h6 ▸ List.mem_of_find?_eq_some hb⟩
    have hSm : ∀ q, MeasurableSet (S q) := fun q => (hNm x q.1 w).inter (hJm _ _)
    have hdisj : (I : Set (Torus d n × (Fin d × Bool))).Pairwise (Function.onFun (AEDisjoint μ) S)
        := by
      intro q hq q' hq' hne
      have h0 : ∀ᵐ κ ∂μ, κ ∉ S q ∩ S q' := by
        filter_upwards [hSG q hq, hSG q' hq'] with κ h h' hmem
        obtain ⟨⟨hS1, k, a, hfa, hns, hs1⟩, _⟩ := h hmem.1
        obtain ⟨⟨hS2, k', a', hfa', hns', hs1'⟩, _⟩ := h' hmem.2
        obtain ⟨hmono, _⟩ := seen d n H κ α
        have hkk : k = k' := by
          rcases lt_trichotomy k k' with h | h | h
          · exact absurd (hmono _ _ _ h hs1) hns'
          · exact h
          · exact absurd (hmono _ _ _ h hs1') hns
        subst hkk
        have hy : q.1 = q'.1 :=
          (Prod.mk.inj (Option.some.inj (hfa.2.1.symm.trans hfa'.2.1))).1
        have he : q.2 = q'.2 := by
          have h1 := hS1.2.1
          have h2 := hS2.2.1
          rw [hy] at h1
          exact Option.some.inj (h1.symm.trans h2)
        exact hne (Prod.ext hy he)
      exact measure_eq_zero_iff_ae_notMem.2 h0
    rw [← measureReal_biUnion_finset₀ hdisj fun q _ => (hSm q).nullMeasurableSet]
    refine prop_mono ?_
    have hall : ∀ᵐ κ ∂μ, ∀ q ∈ I, κ ∈ S q → κ ∈ G q ∧ κ ∈ F (t / 2) w x :=
      (ae_ball_iff I.countable_toSet).2 hSG
    filter_upwards [hall] with κ h hmem
    obtain ⟨q, hq, hSq⟩ := Set.mem_iUnion₂.1 hmem
    exact (h q hq hSq).2
  -- the sum
  set Q1 := ∑ x, ∑ y, W x y * μ.real (F (t / 2) x y) with hQ1
  set Q2 := ∑ x, ∑ y, V x y * μ.real (F (t / 2) x y) with hQ2
  have hQ10 : 0 ≤ Q1 := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (hW0 _ _) measureReal_nonneg
  have hQ20 : 0 ≤ Q2 := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (hV0 _ _) measureReal_nonneg
  have hpow : ∀ y x, (walkT d n ^ ℓ) y x = ∑ w, W y w * V w x := by
    intro y x
    have : walkT d n ^ ℓ = W * V := by
      rw [hW, hV, ← pow_succ']
      congr 1
      omega
    rw [this, Matrix.mul_apply]
  have hL : Qfar lam r p α H ℓ t ≤ 2 * ∑ x, ∑ y, ∑ w, W y w * V w x * μ.real (B x y) := by
    have h1 : Qfar lam r p α H ℓ t ≤ (∑ x, ∑ y, (walkT d n ^ ℓ) x y * μ.real (B x y))
        + ∑ x, ∑ y, (walkT d n ^ ℓ) x y * μ.real (B y x) := by
      rw [hQ, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (horient x y) (prop_walk_nonneg _ _ _)
    have h2 : ∑ x, ∑ y, (walkT d n ^ ℓ) x y * μ.real (B y x)
        = ∑ x, ∑ y, (walkT d n ^ ℓ) x y * μ.real (B x y) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        rw [prop_walk_symm]
    have h3 : ∑ x, ∑ y, (walkT d n ^ ℓ) x y * μ.real (B x y)
        = ∑ x, ∑ y, ∑ w, W y w * V w x * μ.real (B x y) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [prop_walk_symm, hpow, Finset.sum_mul]
    rw [h2, h3] at h1
    linarith
  have hT : ∑ x, ∑ y, ∑ w, W y w * V w x * μ.real (B x y)
      ≤ Q2 + Q1 + Q2 / (uOf lam * p) := by
    have h1 : ∑ x, ∑ y, ∑ w, W y w * V w x * μ.real (B x y)
        ≤ ∑ x, ∑ y, ∑ w, (W y w * V w x * μ.real (F (t / 2) w x)
          + W y w * V w x * μ.real (F (t / 2) w y) + W y w * V w x * μ.real (N x y w)) := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        Finset.sum_le_sum fun w _ => ?_
      rw [← mul_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hsplit x y w) (mul_nonneg (hW0 _ _) (hV0 _ _))
    have e1 : ∑ x, ∑ y, ∑ w, W y w * V w x * μ.real (F (t / 2) w x) = Q2 := by
      rw [hQ2]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      rw [Finset.sum_congr rfl fun y _ => hWs y w, hWr, one_mul]
    have e2 : ∑ x, ∑ y, ∑ w, W y w * V w x * μ.real (F (t / 2) w y) = Q1 := by
      rw [Finset.sum_comm, hQ1]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, hVr, mul_one, hWs]
    have e3 : ∑ x, ∑ y, ∑ w, W y w * V w x * μ.real (N x y w) ≤ Q2 / (uOf lam * p) := by
      have h2 : Q2 / (uOf lam * p)
          = ∑ x, ∑ w, V w x * (μ.real (F (t / 2) w x) / (uOf lam * p)) := by
        rw [hQ2]
        conv_lhs => rw [Finset.sum_comm]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun w _ => by ring
      rw [h2]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun w _ => ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hcharge x w) (hV0 w x))
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    simp only [Finset.sum_add_distrib] at h1
    rw [e1, e2] at h1
    linarith
  have hfinal : Qfar lam r p α H (ℓ - 1) (t / 2) = Q2 ∧ Qfar lam r p α H 1 (t / 2) = Q1 := by
    refine ⟨hQ _ _, ?_⟩
    rw [hQ, pow_one]
  rw [hfinal.1, hfinal.2]
  have hup : Q2 / (uOf lam * p) ≤ Q2 / (uOf lam * p₀) :=
    div_le_div_of_nonneg_left hQ20 (mul_pos hu hp₀) (mul_le_mul_of_nonneg_left hp.1 hu.le)
  have h0 : 0 ≤ Q1 / (uOf lam * p₀) := div_nonneg hQ10 (mul_pos hu hp₀).le
  have hexpand : (2 + 2 / (uOf lam * p₀)) * (Q2 + Q1)
      = 2 * (Q2 + Q1) + 2 * (Q2 / (uOf lam * p₀)) + 2 * (Q1 / (uOf lam * p₀)) := by
    ring
  rw [hexpand]
  linarith

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.propagStmt_of_cut
