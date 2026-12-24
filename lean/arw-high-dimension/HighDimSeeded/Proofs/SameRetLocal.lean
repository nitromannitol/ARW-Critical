import HighDimSeeded.Proofs.Shared.OneStep
import HighDimSeeded.Proofs.Shared.SameRetCore

/-!
The local part of `SameRetStmt`.  From a state which holds one active particle at `v` and no
other, the probability that the release comes back through a neighbour `i` and one further site
`y`, but not through `i` alone, is `u p^4 (u² + b_i)(u + b_y) τ^4` summed over the paths, up to
`240 τ^3`.  Here `b_x` says that there is a sleeper at `x` and `τ = 1/(2d)`.
-/

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace SameRet

open OneStep

variable {d : ℕ}

/-! ## General lemmas -/

private lemma nbr_apply_self (x : Site d) (p : Fin d × Bool) :
    nbr x p p.1 = x p.1 + (if p.2 = true then 1 else -1) := by
  unfold nbr
  rw [Function.update_self]

private lemma nbr_apply_of_ne (x : Site d) (p : Fin d × Bool) {k : Fin d} (h : k ≠ p.1) :
    nbr x p k = x k := by
  unfold nbr
  rw [Function.update_of_ne h]

lemma nbr_inj (x : Site d) : Function.Injective (nbr x) := by
  intro p q h
  have h1 := congrFun h p.1
  rw [nbr_apply_self] at h1
  by_cases hpq : p.1 = q.1
  · rw [hpq, nbr_apply_self] at h1
    refine Prod.ext hpq ?_
    cases hp : p.2 <;> cases hq : q.2 <;> simp [hp, hq] at h1 ⊢
  · rw [nbr_apply_of_ne _ _ hpq] at h1
    split_ifs at h1 <;> omega

lemma nbr_back (x : Site d) (p : Fin d × Bool) : nbr (nbr x p) (p.1, !p.2) = x := by
  funext k
  by_cases h : k = p.1
  · subst h
    rw [nbr_apply_self (nbr x p) (p.1, !p.2), nbr_apply_self]
    cases p.2 <;> simp
  · rw [nbr_apply_of_ne _ (p.1, !p.2) h, nbr_apply_of_ne _ p h]

/-- The parity of the sum of the coordinates. -/
private def par (x : Site d) : ZMod 2 := ∑ k, (x k : ZMod 2)

private lemma par_nbr (x : Site d) (p : Fin d × Bool) : par (nbr x p) = par x + 1 := by
  have h : ∀ k, ((nbr x p k : ℤ) : ZMod 2) = (x k : ZMod 2) + if k = p.1 then 1 else 0 := by
    intro k
    by_cases hk : k = p.1
    · subst hk
      rw [nbr_apply_self, ite_eq_left rfl]
      cases p.2 <;> simp
    · rw [nbr_apply_of_ne _ _ hk, ite_eq_right hk, add_zero]
  unfold par
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma ne_of_par {x y : Site d} (h : par x = par y + 1) : x ≠ y := by
  rintro rfl
  have : ∀ a : ZMod 2, a ≠ a + 1 := by decide
  exact this _ h

/-- The average over one instruction and bit, when sleeping gives `A` and a discarded jump `B`. -/
private lemma avg {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (V : Instr d × Bool → ℝ) (A B : ℝ) (hnone : ∀ k, V (none, k) = A)
    (hfalse : ∀ g, V (some g, false) = B) :
    ∫ c, V c ∂oneLaw d lam p
      = sOf lam * A + uOf lam * B
        + uOf lam * tauOf d * p * ∑ g : Fin d × Bool, (V (some g, true) - B) := by
  have hD : tauOf d * (Fintype.card (Fin d × Bool) : ℝ) = 1 := by
    have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    simp only [tauOf, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    field_simp
  have h : ∑ g : Fin d × Bool, (p * V (some g, true) + (1 - p) * V (some g, false))
      = (Fintype.card (Fin d × Bool) : ℝ) * B
        + p * ∑ g : Fin d × Bool, (V (some g, true) - B) := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hfalse]
    ring
  rw [integral_oneLaw hd hlam hp, h, hnone, hnone]
  linear_combination (uOf lam * B) * hD

private lemma sum_one {g0 : Fin d × Bool} (f : Fin d × Bool → ℝ) (h : ∀ g, g ≠ g0 → f g = 0) :
    ∑ g, f g = f g0 :=
  Finset.sum_eq_single g0 (fun g _ hg => h g hg) (by simp)

private lemma sum_two {g0 g1 : Fin d × Bool} (h01 : g0 ≠ g1) (f : Fin d × Bool → ℝ)
    (h : ∀ g, g ≠ g0 → g ≠ g1 → f g = 0) : ∑ g, f g = f g0 + f g1 := by
  rw [← Finset.sum_pair h01]
  refine (Finset.sum_subset (Finset.subset_univ _) fun g _ hg => ?_).symm
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hg
  exact h g hg.1 hg.2

private lemma isProb {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    IsProbabilityMeasure (stackLaw d lam p) := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  unfold stackLaw
  infer_instance

private lemma uOf_mem {lam : ℝ} (hlam : 0 < lam) : 0 < uOf lam ∧ uOf lam ≤ 1 := by
  have h1 : (0 : ℝ) < 1 + lam := by linarith
  have h : uOf lam = 1 / (1 + lam) := by
    unfold uOf sOf
    field_simp
    ring
  rw [h]
  exact ⟨by positivity, (div_le_one h1).2 (by linarith)⟩

private lemma sOf_eq (lam : ℝ) : sOf lam = 1 - uOf lam := by
  unfold uOf
  ring

/-- Elimination of a self-loop: at a site with two or more particles sleeping does nothing. -/
private lemma unloop {u x y : ℝ} (hu : 0 < u) (h : x = (1 - u) * x + u * y) : x = y :=
  mul_left_cancel₀ hu.ne' (by linear_combination h)

private lemma unloop' {u x y : ℝ} (hu : 0 < u) (h : u * (x - y) = 0) : x = y :=
  sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hu.ne')

private lemma prod_le {x y X Y : ℝ} (hx : 0 ≤ x) (hxX : x ≤ X) (hy : 0 ≤ y) (hyY : y ≤ Y) :
    x * y ≤ X * Y :=
  mul_le_mul hxX hyY hy (hx.trans hxX)

private lemma tp_mem {p : ℝ} (hd : 0 < d) (hp : p ∈ Set.Icc (0 : ℝ) (1 / 8)) :
    0 ≤ p * tauOf d ∧ p * tauOf d ≤ 1 / 16 ∧ p * tauOf d ≤ tauOf d := by
  have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h0 : 0 ≤ tauOf d := by unfold tauOf; positivity
  have h2 : tauOf d ≤ 1 / 2 := by
    unfold tauOf
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h3 := mul_le_mul hp.2 h2 h0 (by norm_num : (0 : ℝ) ≤ 1 / 8)
  exact ⟨mul_nonneg hp.1 h0, by linarith, mul_le_of_le_one_left h0 (by linarith [hp.2])⟩

private lemma bonferroni {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] (μ : Measure Ω)
    [IsFiniteMeasure μ] (X : ι → Set Ω) (hX : ∀ f, MeasurableSet (X f)) (s : Finset ι) :
    ∑ f ∈ s, μ.real (X f) - ∑ f ∈ s, ∑ g ∈ s.erase f, μ.real (X f ∩ X g)
      ≤ μ.real (⋃ f ∈ s, X f) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hU : MeasurableSet (⋃ f ∈ s, X f) := s.measurableSet_biUnion fun f _ => hX f
    have h1 := measureReal_union_add_inter (μ := μ) (s := X a) hU
      (measure_ne_top μ _) (measure_ne_top μ _)
    have h2 : μ.real (X a ∩ ⋃ f ∈ s, X f) ≤ ∑ g ∈ s, μ.real (X a ∩ X g) := by
      rw [Set.inter_iUnion₂]
      exact measureReal_biUnion_finset_le _ _
    have h3 : ∑ f ∈ s, ∑ g ∈ s.erase f, μ.real (X f ∩ X g)
        ≤ ∑ f ∈ s, ∑ g ∈ (insert a s).erase f, μ.real (X f ∩ X g) :=
      Finset.sum_le_sum fun f _ => Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset_erase f (Finset.subset_insert a s)) fun _ _ _ => measureReal_nonneg
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Finset.sum_insert ha,
      Finset.erase_insert ha]
    linarith

/-! ## Paths through `i` and `y` -/

/-- The three sites of a path `v, i, y`. -/
structure Path (v i y : Site d) : Prop where
  iv : i ≠ v
  yv : y ≠ v
  yi : y ≠ i
  toV : ∃ g, nbr i g = v
  toY : ∃ g, nbr i g = y
  toI : ∃ g, nbr y g = i
  far : ∀ g, nbr y g ≠ v

lemma path_of (v : Site d) (e f : Fin d × Bool) (h : nbr (nbr v e) f ≠ v) :
    Path v (nbr v e) (nbr (nbr v e) f) where
  iv := nbr_ne_self v e
  yv := h
  yi := nbr_ne_self _ f
  toV := ⟨_, nbr_back v e⟩
  toY := ⟨f, rfl⟩
  toI := ⟨_, nbr_back _ f⟩
  far g := ne_of_par <| by
    have : ∀ a : ZMod 2, a + 1 + 1 + 1 = a + 1 := by decide
    rw [par_nbr, par_nbr, par_nbr, this]

/-! ## States of the two sites -/

/-- The state with `v` emptied, the value `a` at `i` and the value `b` at `y`. -/
def st (η : Site d → Option ℕ) (v i y : Site d) (a b : Option ℕ) : Site d → Option ℕ :=
  Function.update (Function.update (Function.update η v (some 0)) i a) y b

section Values

variable {η : Site d → Option ℕ} {v i y : Site d} (P : Path v i y)
include P

lemma st_i (a b : Option ℕ) : st η v i y a b i = a := by
  simp [st, P.yi.symm]

omit P in
lemma st_y (a b : Option ℕ) : st η v i y a b y = b := by
  simp [st]

lemma st_v (a b : Option ℕ) : st η v i y a b v = some 0 := by
  simp [st, P.yv.symm, P.iv.symm]

end Values

/-- One particle less. -/
def dec (a : Option ℕ) : Option ℕ := some (actives a - 1)

/-! ## The one-step equations -/

section Equations

variable {η : Site d → Option ℕ} {v i y : Site d} (P : Path v i y)
include P

/-- The sites of `{i, y}` and `v` after a toppling of `i`. -/
private lemma step_i (a b : Option ℕ) (c : Instr d × Bool) :
    step i c (st η v i y a b) i = (match c.1 with | none => sleepTry a | some _ => dec a) ∧
    step i c (st η v i y a b) y
      = (match c.1 with
          | none => b
          | some g => if c.2 = true ∧ y = nbr i g then arrive b else b) ∧
    step i c (st η v i y a b) v
      = (match c.1 with
          | none => some 0
          | some g => if c.2 = true ∧ v = nbr i g then some 1 else some 0) := by
  obtain ⟨c1, k⟩ := c
  simp only [OneStep.step, useK_apply, st_i P, st_y, st_v P]
  cases c1 with
  | none => simp [act, P.yi, P.iv.symm]
  | some g => simp [act, P.yi, P.iv.symm, dec, arrive]

/-- The sites of `{i, y}` and `v` after a toppling of `y`. -/
private lemma step_y (a b : Option ℕ) (c : Instr d × Bool) :
    step y c (st η v i y a b) i
      = (match c.1 with
          | none => a
          | some g => if c.2 = true ∧ i = nbr y g then arrive a else a) ∧
    step y c (st η v i y a b) y = (match c.1 with | none => sleepTry b | some _ => dec b) ∧
    step y c (st η v i y a b) v = some 0 := by
  obtain ⟨c1, k⟩ := c
  simp only [OneStep.step, useK_apply, st_i P, st_y, st_v P]
  cases c1 with
  | none => simp [act, P.yi.symm, P.yv.symm]
  | some g =>
    have : v ≠ nbr y g := (P.far g).symm
    simp [act, P.yi.symm, P.yv.symm, dec, this]

/-- Toppling `i`, for the stacks which have `c` on top at `i`. -/
lemma reach_i {ξ : OneStep.Stacks d} {a b : Option ℕ} (ha : 0 < actives a) (c : Instr d × Bool) :
    Reach (st η v i y a b) (pre i c ξ) {i, y} v ↔
      match c.1 with
      | none => Reach (st η v i y (sleepTry a) b) ξ {i, y} v
      | some g =>
        if c.2 = true ∧ v = nbr i g then True
        else Reach (st η v i y (dec a)
          (if c.2 = true ∧ y = nbr i g then arrive b else b)) ξ {i, y} v := by
  rw [reach_pre_of_mem (Set.mem_insert i _) P.iv (by rwa [st_i P])]
  obtain ⟨h1, h2, h3⟩ := step_i (η := η) P a b c
  obtain ⟨c1, k⟩ := c
  cases c1 with
  | none =>
    refine reach_congr fun z hz => ?_
    rcases hz with (rfl | rfl) | rfl
    · rw [h1, st_i P]
    · rw [h2, st_y]
    · rw [h3, st_v P]
  | some g =>
    simp only at h1 h2 h3 ⊢
    split_ifs with hv
    · refine iff_true_intro (reach_of_active _ _ ?_)
      rw [h3, ite_eq_left hv]
      exact Nat.one_pos
    all_goals
      refine reach_congr fun z hz => ?_
      rcases hz with (rfl | rfl) | rfl
      · rw [h1, st_i P]
      · rw [h2, st_y]
        simp [*]
      · rw [h3, st_v P, ite_eq_right hv]

/-- Toppling `i` when only `i` is toppled. -/
lemma reach1_i {ξ : OneStep.Stacks d} {a b : Option ℕ} (ha : 0 < actives a)
    (c : Instr d × Bool) :
    Reach (st η v i y a b) (pre i c ξ) {i} v ↔
      match c.1 with
      | none => Reach (st η v i y (sleepTry a) b) ξ {i} v
      | some g =>
        if c.2 = true ∧ v = nbr i g then True
        else Reach (st η v i y (dec a) b) ξ {i} v := by
  rw [reach_pre_of_mem (Set.mem_singleton i) P.iv (by rwa [st_i P])]
  obtain ⟨h1, -, h3⟩ := step_i (η := η) P a b c
  obtain ⟨c1, k⟩ := c
  cases c1 with
  | none =>
    refine reach_congr fun z hz => ?_
    rcases hz with rfl | rfl
    · rw [h1, st_i P]
    · rw [h3, st_v P]
  | some g =>
    simp only at h1 h3
    change _ ↔ if k = true ∧ v = nbr i g then True else _
    split_ifs with hv
    · refine iff_true_intro (reach_of_active _ _ ?_)
      rw [h3, ite_eq_left hv]
      exact Nat.one_pos
    · refine reach_congr fun z hz => ?_
      rcases hz with rfl | rfl
      · rw [h1, st_i P]
      · rw [h3, st_v P, ite_eq_right hv]

/-- Toppling `y`, for the stacks which have `c` on top at `y`. -/
lemma reach_y {ξ : OneStep.Stacks d} {a b : Option ℕ} (hb : 0 < actives b) (c : Instr d × Bool) :
    Reach (st η v i y a b) (pre y c ξ) {i, y} v ↔
      match c.1 with
      | none => Reach (st η v i y a (sleepTry b)) ξ {i, y} v
      | some g =>
        Reach (st η v i y (if c.2 = true ∧ i = nbr y g then arrive a else a) (dec b))
          ξ {i, y} v := by
  rw [reach_pre_of_mem (Set.mem_insert_of_mem i (Set.mem_singleton y)) P.yv (by rwa [st_y])]
  obtain ⟨h1, h2, h3⟩ := step_y (η := η) P a b c
  obtain ⟨c1, k⟩ := c
  cases c1 with
  | none =>
    refine reach_congr fun z hz => ?_
    rcases hz with (rfl | rfl) | rfl
    · rw [h1, st_i P]
    · rw [h2, st_y]
    · rw [h3, st_v P]
  | some g =>
    refine reach_congr fun z hz => ?_
    rcases hz with (rfl | rfl) | rfl
    · rw [h1, st_i P]
    · rw [h2, st_y]
    · rw [h3, st_v P]

omit P in
private lemma not_reach_st (P : Path v i y) {ξ : OneStep.Stacks d} {a b : Option ℕ}
    (ha : actives a = 0) (hb : actives b = 0) : ¬Reach (st η v i y a b) ξ {i, y} v := by
  refine not_reach _ (fun x hx => ?_) (by rw [st_v P]; rfl)
  rcases hx with rfl | rfl
  · rwa [st_i P]
  · rwa [st_y]

end Equations

/-! ## The probabilities -/

/-- The event of reaching `v` by topplings of `i` and `y`. -/
def E2 (η : Site d → Option ℕ) (v i y : Site d) (a b : Option ℕ) : Set (OneStep.Stacks d) :=
  {ξ | Reach (st η v i y a b) ξ {i, y} v}

/-- The same by topplings of `i` only. -/
def E1 (η : Site d → Option ℕ) (v i y : Site d) (a b : Option ℕ) : Set (OneStep.Stacks d) :=
  {ξ | Reach (st η v i y a b) ξ {i} v}

variable {lam p : ℝ} {η : Site d → Option ℕ} {v i y : Site d}

/-- The probability of `E2`. -/
noncomputable def F (lam p : ℝ) (η : Site d → Option ℕ) (v i y : Site d) (a b : Option ℕ) : ℝ :=
  (stackLaw d lam p).real (E2 η v i y a b)

/-- The probability of `E1`. -/
noncomputable def B (lam p : ℝ) (η : Site d → Option ℕ) (v i y : Site d) (a b : Option ℕ) : ℝ :=
  (stackLaw d lam p).real (E1 η v i y a b)

private lemma F_mem (hd : 0 < d) (hlam : 0 < lam) (a b : Option ℕ) :
    0 ≤ F lam p η v i y a b ∧ F lam p η v i y a b ≤ 1 := by
  have := isProb (p := p) hd hlam
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

private lemma F_zero (P : Path v i y) {a b : Option ℕ} (ha : actives a = 0)
    (hb : actives b = 0) : F lam p η v i y a b = 0 := by
  have h : E2 η v i y a b = ∅ :=
    Set.eq_empty_of_forall_notMem fun ξ => not_reach_st P ha hb
  rw [F, h, measureReal_empty]

/-- The equation from a toppling of `i`. -/
private lemma F_i (P : Path v i y) (hd : 0 < d) (hlam : 0 < lam) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {a : Option ℕ} (ha : 0 < actives a) (b : Option ℕ) :
    F lam p η v i y a b
      = sOf lam * F lam p η v i y (sleepTry a) b + uOf lam * F lam p η v i y (dec a) b
        + uOf lam * tauOf d * p
          * ((1 - F lam p η v i y (dec a) b)
            + (F lam p η v i y (dec a) (arrive b) - F lam p η v i y (dec a) b)) := by
  have := isProb (p := p) hd hlam
  set V : Instr d × Bool → ℝ := fun c =>
    (stackLaw d lam p).real {ξ | pre i c ξ ∈ E2 η v i y a b} with hV
  have h0 : F lam p η v i y a b = ∫ c, V c ∂oneLaw d lam p :=
    real_split hd hlam i (measurableSet_reach _ _ _)
  have e : ∀ c, {ξ | pre i c ξ ∈ E2 η v i y a b} = {ξ | match c.1 with
      | none => Reach (st η v i y (sleepTry a) b) ξ {i, y} v
      | some g => if c.2 = true ∧ v = nbr i g then True
        else Reach (st η v i y (dec a)
          (if c.2 = true ∧ y = nbr i g then arrive b else b)) ξ {i, y} v} :=
    fun c => Set.ext fun ξ => reach_i P ha c
  have hn : ∀ k, V (none, k) = F lam p η v i y (sleepTry a) b := fun k => by
    simp only [hV, e]
    rfl
  have hf : ∀ g, V (some g, false) = F lam p η v i y (dec a) b := fun g => by
    simp only [hV, e, Bool.false_eq_true, false_and, ite_false]
    rfl
  have ht : ∀ g, V (some g, true) = if v = nbr i g then 1
      else if y = nbr i g then F lam p η v i y (dec a) (arrive b)
      else F lam p η v i y (dec a) b := fun g => by
    simp only [hV, e, true_and]
    split_ifs
    · simp
    · rfl
    · rfl
  obtain ⟨gv, hgv⟩ := P.toV
  obtain ⟨gy, hgy⟩ := P.toY
  have hne : gv ≠ gy := by
    rintro rfl
    exact P.yv (hgy.symm.trans hgv)
  have hv' : ∀ g, g ≠ gv → v ≠ nbr i g := fun g hg h => hg (nbr_inj i (h.symm.trans hgv.symm))
  have hy' : ∀ g, g ≠ gy → y ≠ nbr i g := fun g hg h => hg (nbr_inj i (h.symm.trans hgy.symm))
  rw [h0, avg hd hlam hp V _ _ hn hf, sum_two hne _ fun g h1 h2 => by
      rw [ht, ite_eq_right (hv' g h1), ite_eq_right (hy' g h2), sub_self],
    ht gv, ite_eq_left hgv.symm, ht gy, ite_eq_right (hv' gy hne.symm), ite_eq_left hgy.symm]

/-- The equation from a toppling of `y`. -/
private lemma F_y (P : Path v i y) (hd : 0 < d) (hlam : 0 < lam) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (a : Option ℕ) {b : Option ℕ} (hb : 0 < actives b) :
    F lam p η v i y a b
      = sOf lam * F lam p η v i y a (sleepTry b) + uOf lam * F lam p η v i y a (dec b)
        + uOf lam * tauOf d * p
          * (F lam p η v i y (arrive a) (dec b) - F lam p η v i y a (dec b)) := by
  have := isProb (p := p) hd hlam
  set V : Instr d × Bool → ℝ := fun c =>
    (stackLaw d lam p).real {ξ | pre y c ξ ∈ E2 η v i y a b} with hV
  have h0 : F lam p η v i y a b = ∫ c, V c ∂oneLaw d lam p :=
    real_split hd hlam y (measurableSet_reach _ _ _)
  have e : ∀ c, {ξ | pre y c ξ ∈ E2 η v i y a b} = {ξ | match c.1 with
      | none => Reach (st η v i y a (sleepTry b)) ξ {i, y} v
      | some g => Reach (st η v i y (if c.2 = true ∧ i = nbr y g then arrive a else a) (dec b))
          ξ {i, y} v} :=
    fun c => Set.ext fun ξ => reach_y P hb c
  have hn : ∀ k, V (none, k) = F lam p η v i y a (sleepTry b) := fun k => by
    simp only [hV, e]
    rfl
  have hf : ∀ g, V (some g, false) = F lam p η v i y a (dec b) := fun g => by
    simp only [hV, e, Bool.false_eq_true, false_and, ite_false]
    rfl
  have ht : ∀ g, V (some g, true) = if i = nbr y g then F lam p η v i y (arrive a) (dec b)
      else F lam p η v i y a (dec b) := fun g => by
    simp only [hV, e, true_and]
    split_ifs <;> rfl
  obtain ⟨gi, hgi⟩ := P.toI
  have hi' : ∀ g, g ≠ gi → i ≠ nbr y g := fun g hg h => hg (nbr_inj y (h.symm.trans hgi.symm))
  rw [h0, avg hd hlam hp V _ _ hn hf, sum_one _ fun g h1 => by
      rw [ht, ite_eq_right (hi' g h1), sub_self],
    ht gi, ite_eq_left hgi.symm]

/-- The equation for the topplings of `i` alone. -/
private lemma B_i (P : Path v i y) (hd : 0 < d) (hlam : 0 < lam) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {a : Option ℕ} (ha : 0 < actives a) (b : Option ℕ) :
    B lam p η v i y a b
      = sOf lam * B lam p η v i y (sleepTry a) b + uOf lam * B lam p η v i y (dec a) b
        + uOf lam * tauOf d * p * (1 - B lam p η v i y (dec a) b) := by
  have := isProb (p := p) hd hlam
  set V : Instr d × Bool → ℝ := fun c =>
    (stackLaw d lam p).real {ξ | pre i c ξ ∈ E1 η v i y a b} with hV
  have h0 : B lam p η v i y a b = ∫ c, V c ∂oneLaw d lam p :=
    real_split hd hlam i (measurableSet_reach _ _ _)
  have e : ∀ c, {ξ | pre i c ξ ∈ E1 η v i y a b} = {ξ | match c.1 with
      | none => Reach (st η v i y (sleepTry a) b) ξ {i} v
      | some g => if c.2 = true ∧ v = nbr i g then True
        else Reach (st η v i y (dec a) b) ξ {i} v} :=
    fun c => Set.ext fun ξ => reach1_i P ha c
  have hn : ∀ k, V (none, k) = B lam p η v i y (sleepTry a) b := fun k => by
    simp only [hV, e]
    rfl
  have hf : ∀ g, V (some g, false) = B lam p η v i y (dec a) b := fun g => by
    simp only [hV, e, Bool.false_eq_true, false_and, ite_false]
    rfl
  have ht : ∀ g, V (some g, true) = if v = nbr i g then 1
      else B lam p η v i y (dec a) b := fun g => by
    simp only [hV, e, true_and]
    split_ifs
    · simp
    · rfl
  obtain ⟨gv, hgv⟩ := P.toV
  have hv' : ∀ g, g ≠ gv → v ≠ nbr i g := fun g hg h => hg (nbr_inj i (h.symm.trans hgv.symm))
  rw [h0, avg hd hlam hp V _ _ hn hf, sum_one _ fun g h1 => by
      rw [ht, ite_eq_right (hv' g h1), sub_self],
    ht gv, ite_eq_left hgv.symm]

private lemma B_zero (P : Path v i y) {a b : Option ℕ} (ha : actives a = 0) :
    B lam p η v i y a b = 0 := by
  have h : E1 η v i y a b = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ξ =>
      not_reach _ (fun x hx => ?_) (by rw [st_v P]; rfl)
    rw [Set.mem_singleton_iff.1 hx, st_i P]
    exact ha
  rw [B, h, measureReal_empty]

/-! ## The chain, solved up to the fourth order -/

/-- The solution of the equations.  `a, b, ..., l` are the probabilities from the states
`(1,0), (0,1), (1,s), (0,2), (1,1), (s,1), (2,0), (2,s), (1,2), (s,2), (2,1), (0,3)` of
`(i, y)`, where `s` is a sleeper, and `t = p τ`. -/
private lemma solve {u t a b c dd e f g h m j k l : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 16)
    (ha : 0 ≤ a) (hb : 0 ≤ b ∧ b ≤ 1) (hdd : 0 ≤ dd ∧ dd ≤ 1) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hg : 0 ≤ g) (hm : 0 ≤ m) (hj : 0 ≤ j) (_ : 0 ≤ k) (hl : 0 ≤ l ∧ l ≤ 1)
    (hm1 : m ≤ 1) (he1 : e ≤ 1)
    (Ea : a = u * t * (1 + b)) (Eb : b = u * t * a) (Ec : c = u * t * (1 + dd))
    (Edd : dd = b * (1 - t) + t * e)
    (Ee : e = (1 - u) * f + u * (b + t * ((1 - b) + (dd - b))))
    (Ef : f = u * t * g) (Eg : g = a * (1 - 2 * t) + t * (1 + e))
    (Eh : h = c * (1 - 2 * t) + t * (1 + m))
    (Em : m = (1 - u) * j + u * (dd + t * ((1 - dd) + (l - dd))))
    (Ej : j = f * (1 - t) + t * k) (Ek : k = e * (1 - 2 * t) + t * (1 + m))
    (El : l = dd * (1 - t) + t * m) :
    (b ≤ 2 * t ^ 2 ∧ dd ≤ 10 * t ^ 2) ∧
    |a - u * t - (u ^ 2 + 0) * (u + 0) * t ^ 3| ≤ 200 * t ^ 4 ∧
    |c - u * t - (u ^ 2 + 0) * (u + 1) * t ^ 3| ≤ 200 * t ^ 4 ∧
    |g - (t + (1 - t) * (u * t)) - (u ^ 2 + 1) * (u + 0) * t ^ 3| ≤ 200 * t ^ 4 ∧
    |h - (t + (1 - t) * (u * t)) - (u ^ 2 + 1) * (u + 1) * t ^ 3| ≤ 200 * t ^ 4 := by
  have ht2 : (0 : ℝ) ≤ t ^ 2 := by positivity
  have ht3 : (0 : ℝ) ≤ t ^ 3 := by positivity
  have ht4 : (0 : ℝ) ≤ t ^ 4 := by positivity
  have h32 : t ^ 3 ≤ t ^ 2 := pow_le_pow_of_le_one ht0 (by linarith) (by norm_num)
  have h43 : t ^ 4 ≤ t ^ 3 := pow_le_pow_of_le_one ht0 (by linarith) (by norm_num)
  have h54 : 2 * t ^ 5 ≤ t ^ 4 := by
    have := mul_le_mul_of_nonneg_left (show 2 * t ≤ 1 by linarith) ht4
    linear_combination this
  have h21 : t ^ 2 ≤ t := by
    have := pow_le_pow_of_le_one ht0 (show t ≤ 1 by linarith) (show 1 ≤ 2 by norm_num)
    simpa using this
  have hut : 0 ≤ u * t := mul_nonneg hu0 ht0
  have hutt : u * t ≤ t := mul_le_of_le_one_left ht0 hu1
  have h1t : 0 ≤ 1 - t := by linarith
  have h2t : 0 ≤ 1 - 2 * t := by linarith
  have hs : 0 ≤ 1 - u := by linarith
  -- first bounds
  have a1 : a ≤ 2 * t := by
    have := prod_le hut hutt (show 0 ≤ 1 + b by linarith) (show 1 + b ≤ 2 by linarith)
    linarith
  have b1 : b ≤ 2 * t ^ 2 := by
    have := prod_le hut hutt ha a1
    linear_combination this + Eb
  have g1 : g ≤ 4 * t := by
    have h1 := mul_le_of_le_one_right ha (show 1 - 2 * t ≤ 1 by linarith)
    have h2 := mul_le_mul_of_nonneg_left (show 1 + e ≤ 2 by linarith) ht0
    linarith
  have f1 : f ≤ 4 * t ^ 2 := by
    have := prod_le hut hutt hg g1
    linear_combination this + Ef
  have e1 : e ≤ 8 * t := by
    have h1 := mul_le_of_le_one_left hf (show 1 - u ≤ 1 by linarith)
    have hx : 0 ≤ t * ((1 - b) + (dd - b)) ∨ t * ((1 - b) + (dd - b)) ≤ 0 := le_total _ _
    have h2 : t * ((1 - b) + (dd - b)) ≤ 2 * t := by
      have := mul_le_mul_of_nonneg_left (show (1 - b) + (dd - b) ≤ 2 by linarith [hdd.2, hb.1]) ht0
      linarith
    have h3 : u * (b + t * ((1 - b) + (dd - b))) ≤ 2 * t ^ 2 + 2 * t := by
      have h4 := mul_le_mul_of_nonneg_left (add_le_add b1 h2) hu0
      exact h4.trans (mul_le_of_le_one_left (by linarith) hu1)
    linarith
  have dd1 : dd ≤ 10 * t ^ 2 := by
    have h1 := mul_le_of_le_one_right hb.1 (show 1 - t ≤ 1 by linarith)
    have h2 := mul_le_mul_of_nonneg_left e1 ht0
    linear_combination Edd + h1 + h2 + b1
  have k1 : k ≤ 10 * t := by
    have h1 := mul_le_of_le_one_right he (show 1 - 2 * t ≤ 1 by linarith)
    have h2 := mul_le_mul_of_nonneg_left (show 1 + m ≤ 2 by linarith) ht0
    linarith
  have j1 : j ≤ 14 * t ^ 2 := by
    have h1 := mul_le_of_le_one_right hf (show 1 - t ≤ 1 by linarith)
    have h2 := mul_le_mul_of_nonneg_left k1 ht0
    linear_combination Ej + h1 + h2 + f1
  have m1 : m ≤ 26 * t := by
    have h1 := mul_le_of_le_one_left hj (show 1 - u ≤ 1 by linarith)
    have h2 : t * ((1 - dd) + (l - dd)) ≤ 2 * t := by
      have := mul_le_mul_of_nonneg_left
        (show (1 - dd) + (l - dd) ≤ 2 by linarith [hl.2, hdd.1]) ht0
      linarith
    have h3 : u * (dd + t * ((1 - dd) + (l - dd))) ≤ 10 * t ^ 2 + 2 * t := by
      have h4 := mul_le_mul_of_nonneg_left (add_le_add dd1 h2) hu0
      exact h4.trans (mul_le_of_le_one_left (by linarith) hu1)
    linarith
  have l1 : l ≤ 36 * t ^ 2 := by
    have h1 := mul_le_of_le_one_right hdd.1 (show 1 - t ≤ 1 by linarith)
    have h2 := mul_le_mul_of_nonneg_left m1 ht0
    linear_combination El + h1 + h2 + dd1
  -- small products
  have tb : t * b ≤ 2 * t ^ 3 := by linear_combination mul_le_mul_of_nonneg_left b1 ht0
  have tdd : t * dd ≤ 10 * t ^ 3 := by linear_combination mul_le_mul_of_nonneg_left dd1 ht0
  have tf : t * f ≤ 4 * t ^ 3 := by linear_combination mul_le_mul_of_nonneg_left f1 ht0
  have utb : 0 ≤ u * (t * b) ∧ u * (t * b) ≤ 2 * t ^ 3 :=
    ⟨mul_nonneg hu0 (mul_nonneg ht0 hb.1),
      (mul_le_of_le_one_left (mul_nonneg ht0 hb.1) hu1).trans tb⟩
  have utdd : 0 ≤ u * (t * dd) ∧ u * (t * dd) ≤ 10 * t ^ 3 :=
    ⟨mul_nonneg hu0 (mul_nonneg ht0 hdd.1),
      (mul_le_of_le_one_left (mul_nonneg ht0 hdd.1) hu1).trans tdd⟩
  have utl : 0 ≤ u * (t * l) ∧ u * (t * l) ≤ 36 * t ^ 3 := by
    refine ⟨mul_nonneg hu0 (mul_nonneg ht0 hl.1), ?_⟩
    refine (mul_le_of_le_one_left (mul_nonneg ht0 hl.1) hu1).trans ?_
    linear_combination mul_le_mul_of_nonneg_left l1 ht0
  -- the differences with one particle at `i`
  have D0 : a - u * t = u * t * b := by linear_combination Ea
  have D00 : 0 ≤ a - u * t ∧ a - u * t ≤ 2 * t ^ 3 := by
    rw [D0]
    exact ⟨mul_nonneg hut hb.1, by linear_combination prod_le hut hutt hb.1 b1⟩
  have hb2 : b - u ^ 2 * t ^ 2 = (u * t) ^ 2 * b := by
    linear_combination Eb + (u * t) * D0
  have B2 : 0 ≤ b - u ^ 2 * t ^ 2 ∧ b - u ^ 2 * t ^ 2 ≤ 2 * t ^ 4 := by
    rw [hb2]
    refine ⟨mul_nonneg (sq_nonneg _) hb.1, ?_⟩
    have := prod_le (sq_nonneg (u * t)) (pow_le_pow_left₀ hut hutt 2) hb.1 b1
    linear_combination this
  have R00 : |a - u * t - (u ^ 2 + 0) * (u + 0) * t ^ 3| ≤ t ^ 4 := by
    have h0 : a - u * t - (u ^ 2 + 0) * (u + 0) * t ^ 3 = (u * t) ^ 3 * b := by
      linear_combination D0 + (u * t) * hb2
    rw [h0, abs_of_nonneg (mul_nonneg (pow_nonneg hut 3) hb.1)]
    have := prod_le (pow_nonneg hut 3) (pow_le_pow_left₀ hut hutt 3) hb.1 b1
    linear_combination this + h54
  have E0 : e - u * t = (1 - u) * f + u * b - 2 * (u * (t * b)) + u * (t * dd) := by
    linear_combination Ee
  have E00 : 0 ≤ e - u * t ∧ e - u * t ≤ 16 * t ^ 2 := by
    have h1 : 0 ≤ (1 - u) * f ∧ (1 - u) * f ≤ 4 * t ^ 2 :=
      ⟨mul_nonneg hs hf, (mul_le_of_le_one_left hf (by linarith)).trans f1⟩
    have h2 : 0 ≤ u * (b * (1 - 2 * t)) ∧ u * (b * (1 - 2 * t)) ≤ 2 * t ^ 2 := by
      refine ⟨mul_nonneg hu0 (mul_nonneg hb.1 h2t), ?_⟩
      refine (mul_le_of_le_one_left (mul_nonneg hb.1 h2t) hu1).trans ?_
      exact (mul_le_of_le_one_right hb.1 (by linarith)).trans b1
    have h3 : e - u * t = (1 - u) * f + u * (b * (1 - 2 * t)) + u * (t * dd) := by
      linear_combination E0
    exact ⟨by linarith, by linarith⟩
  have Rdd : |dd - u * (1 + u) * t ^ 2| ≤ 20 * t ^ 3 := by
    have h0 : dd - u * (1 + u) * t ^ 2
        = (b - u ^ 2 * t ^ 2) - t * b + t * (e - u * t) := by
      linear_combination Edd
    have h1 : 0 ≤ t * (e - u * t) ∧ t * (e - u * t) ≤ 16 * t ^ 3 :=
      ⟨mul_nonneg ht0 E00.1, by linear_combination mul_le_mul_of_nonneg_left E00.2 ht0⟩
    have h2 := mul_nonneg ht0 hb.1
    rw [h0, abs_le]
    constructor <;> linarith [B2.1, B2.2]
  have C0 : c - u * t = u * t * dd := by linear_combination Ec
  have C00 : 0 ≤ c - u * t ∧ c - u * t ≤ 10 * t ^ 3 := by
    rw [C0]
    exact ⟨mul_nonneg hut hdd.1, by linear_combination prod_le hut hutt hdd.1 dd1⟩
  have R01 : |c - u * t - (u ^ 2 + 0) * (u + 1) * t ^ 3| ≤ 20 * t ^ 4 := by
    have h0 : c - u * t - (u ^ 2 + 0) * (u + 1) * t ^ 3
        = u * t * (dd - u * (1 + u) * t ^ 2) := by
      linear_combination C0
    rw [h0, abs_mul, abs_of_nonneg hut]
    have := prod_le hut hutt (abs_nonneg _) Rdd
    linear_combination this
  -- two particles at `i`
  have Rg : |g - (1 + u) * t| ≤ 14 * t ^ 2 := by
    have h0 : g - (1 + u) * t = (a - u * t) - 2 * (t * a) + t * e := by linear_combination Eg
    have h1 : 0 ≤ t * a ∧ t * a ≤ 2 * t ^ 2 :=
      ⟨mul_nonneg ht0 ha, by linear_combination mul_le_mul_of_nonneg_left a1 ht0⟩
    have h2 : 0 ≤ t * e ∧ t * e ≤ 8 * t ^ 2 :=
      ⟨mul_nonneg ht0 he, by linear_combination mul_le_mul_of_nonneg_left e1 ht0⟩
    rw [h0, abs_le]
    constructor <;> linarith [D00.1, D00.2]
  have Rf : |f - u * (1 + u) * t ^ 2| ≤ 14 * t ^ 3 := by
    have h0 : f - u * (1 + u) * t ^ 2 = u * t * (g - (1 + u) * t) := by linear_combination Ef
    rw [h0, abs_mul, abs_of_nonneg hut]
    have := prod_le hut hutt (abs_nonneg _) Rg
    linear_combination this
  have Re : |e - u * t - u * t ^ 2| ≤ 30 * t ^ 3 := by
    have h0 : e - u * t - u * t ^ 2
        = (1 - u) * (f - u * (1 + u) * t ^ 2) + u * (b - u ^ 2 * t ^ 2)
          - 2 * (u * (t * b)) + u * (t * dd) := by
      linear_combination E0
    have h1 : |(1 - u) * (f - u * (1 + u) * t ^ 2)| ≤ 14 * t ^ 3 := by
      rw [abs_mul, abs_of_nonneg hs]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans Rf
    have h2 : 0 ≤ u * (b - u ^ 2 * t ^ 2) ∧ u * (b - u ^ 2 * t ^ 2) ≤ 2 * t ^ 3 := by
      refine ⟨mul_nonneg hu0 B2.1, (mul_le_of_le_one_left B2.1 hu1).trans ?_⟩
      linarith [B2.2]
    rw [abs_le] at h1
    rw [h0, abs_le]
    constructor <;> linarith [h1.1, h1.2, utb.1, utb.2, utdd.1, utdd.2]
  have R10 : |g - (t + (1 - t) * (u * t)) - (u ^ 2 + 1) * (u + 0) * t ^ 3| ≤ 35 * t ^ 4 := by
    have h0 : g - (t + (1 - t) * (u * t)) - (u ^ 2 + 1) * (u + 0) * t ^ 3
        = (a - u * t - (u ^ 2 + 0) * (u + 0) * t ^ 3) - 2 * (t * (a - u * t))
          + t * (e - u * t - u * t ^ 2) := by
      linear_combination Eg
    have h1 : 0 ≤ t * (a - u * t) ∧ t * (a - u * t) ≤ 2 * t ^ 4 :=
      ⟨mul_nonneg ht0 D00.1, by linear_combination mul_le_mul_of_nonneg_left D00.2 ht0⟩
    have h2 : |t * (e - u * t - u * t ^ 2)| ≤ 30 * t ^ 4 := by
      rw [abs_mul, abs_of_nonneg ht0]
      linear_combination mul_le_mul_of_nonneg_left Re ht0
    rw [abs_le] at h2 R00
    rw [h0, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, R00.1, R00.2]
  have Rk : |k - (1 + u) * t| ≤ 42 * t ^ 2 := by
    have h0 : k - (1 + u) * t = (e - u * t) - 2 * (t * e) + t * m := by linear_combination Ek
    have h1 : 0 ≤ t * e ∧ t * e ≤ 8 * t ^ 2 :=
      ⟨mul_nonneg ht0 he, by linear_combination mul_le_mul_of_nonneg_left e1 ht0⟩
    have h2 : 0 ≤ t * m ∧ t * m ≤ 26 * t ^ 2 :=
      ⟨mul_nonneg ht0 hm, by linear_combination mul_le_mul_of_nonneg_left m1 ht0⟩
    rw [h0, abs_le]
    constructor <;> linarith [E00.1, E00.2]
  have Rj : |j - (1 + u) ^ 2 * t ^ 2| ≤ 60 * t ^ 3 := by
    have h0 : j - (1 + u) ^ 2 * t ^ 2
        = (f - u * (1 + u) * t ^ 2) - t * f + t * (k - (1 + u) * t) := by
      linear_combination Ej
    have h1 : |t * (k - (1 + u) * t)| ≤ 42 * t ^ 3 := by
      rw [abs_mul, abs_of_nonneg ht0]
      linear_combination mul_le_mul_of_nonneg_left Rk ht0
    have h2 := mul_nonneg ht0 hf
    rw [abs_le] at h1 Rf
    rw [h0, abs_le]
    constructor <;> linarith [h1.1, h1.2, Rf.1, Rf.2]
  have Rm : |m - u * t - (1 + u) * t ^ 2| ≤ 136 * t ^ 3 := by
    have h0 : m - u * t - (1 + u) * t ^ 2
        = (1 - u) * (j - (1 + u) ^ 2 * t ^ 2) + u * (dd - u * (1 + u) * t ^ 2)
          - 2 * (u * (t * dd)) + u * (t * l) := by
      linear_combination Em
    have h1 : |(1 - u) * (j - (1 + u) ^ 2 * t ^ 2)| ≤ 60 * t ^ 3 := by
      rw [abs_mul, abs_of_nonneg hs]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans Rj
    have h2 : |u * (dd - u * (1 + u) * t ^ 2)| ≤ 20 * t ^ 3 := by
      rw [abs_mul, abs_of_nonneg hu0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu1).trans Rdd
    rw [abs_le] at h1 h2
    rw [h0, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, utdd.1, utdd.2, utl.1, utl.2]
  have R11 : |h - (t + (1 - t) * (u * t)) - (u ^ 2 + 1) * (u + 1) * t ^ 3| ≤ 176 * t ^ 4 := by
    have h0 : h - (t + (1 - t) * (u * t)) - (u ^ 2 + 1) * (u + 1) * t ^ 3
        = (c - u * t - (u ^ 2 + 0) * (u + 1) * t ^ 3) - 2 * (t * (c - u * t))
          + t * (m - u * t - (1 + u) * t ^ 2) := by
      linear_combination Eh
    have h1 : 0 ≤ t * (c - u * t) ∧ t * (c - u * t) ≤ 10 * t ^ 4 :=
      ⟨mul_nonneg ht0 C00.1, by linear_combination mul_le_mul_of_nonneg_left C00.2 ht0⟩
    have h2 : |t * (m - u * t - (1 + u) * t ^ 2)| ≤ 136 * t ^ 4 := by
      rw [abs_mul, abs_of_nonneg ht0]
      linear_combination mul_le_mul_of_nonneg_left Rm ht0
    rw [abs_le] at h2 R01
    rw [h0, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, R01.1, R01.2]
  exact ⟨⟨b1, dd1⟩, R00.trans (by linarith), R01.trans (by linarith), R10.trans (by linarith),
    R11.trans (by linarith)⟩

/-- A sleeper at `x`. -/
noncomputable def bit (η : Site d → Option ℕ) (x : Site d) : ℝ := if η x = none then 1 else 0

/-- The return through `y` from the neighbour `i`, and the two bounds used for the overlaps. -/
private lemma main (P : Path v i y) (hd : 0 < d) (hlam : 0 < lam)
    (hp : p ∈ Set.Icc (0 : ℝ) (1 / 8)) (hi : η i = some 0 ∨ η i = none)
    (hy : η y = some 0 ∨ η y = none) :
    |F lam p η v i y (arrive (η i)) (η y) - B lam p η v i y (arrive (η i)) (η y)
        - (uOf lam ^ 2 + bit η i) * (uOf lam + bit η y) * (p * tauOf d) ^ 3|
      ≤ 200 * (p * tauOf d) ^ 4 ∧
    F lam p η v i y (some 0) (some 1) ≤ 2 * (p * tauOf d) ^ 2 ∧
    F lam p η v i y (some 0) (some 2) ≤ 10 * (p * tauOf d) ^ 2 := by
  have hp1 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.trans (by norm_num)⟩
  obtain ⟨hu0, hu1⟩ := uOf_mem hlam
  obtain ⟨ht0, ht1, -⟩ := tp_mem (d := d) hd hp
  have hut : uOf lam * tauOf d * p = uOf lam * (p * tauOf d) := by ring
  have Fi : ∀ {a : Option ℕ} (_ : 0 < actives a) (b : Option ℕ), _ :=
    fun ha b => F_i (η := η) P hd hlam hp1 ha b
  have Fy : ∀ (a : Option ℕ) {b : Option ℕ} (_ : 0 < actives b), _ :=
    fun a _ hb => F_y (η := η) P hd hlam hp1 a hb
  have z : ∀ a b : Option ℕ, actives a = 0 → actives b = 0 → F lam p η v i y a b = 0 :=
    fun a b ha hb => F_zero P ha hb
  have h1 : (0 : ℕ) < actives (some 1) := Nat.one_pos
  have h2 : (0 : ℕ) < actives (some 2) := Nat.two_pos
  have h3 : (0 : ℕ) < actives (some 3) := Nat.succ_pos 2
  have Ea := Fi h1 (some 0)
  have Eb := Fy (some 0) h1
  have Ec := Fi h1 none
  have Edd := Fy (some 0) h2
  have Ee := Fi h1 (some 1)
  have Ef := Fy none h1
  have Eg := Fi h2 (some 0)
  have Eh := Fi h2 none
  have Em := Fi h1 (some 2)
  have Ej := Fy none h2
  have Ek := Fi h2 (some 1)
  have El := Fy (some 0) h3
  simp only [sleepTry, dec, arrive, actives, Option.getD_some, Nat.sub_self, Nat.reduceSub,
    Nat.reduceAdd, hut, sOf_eq] at Ea Eb Ec Edd Ee Ef
  simp only [sleepTry, dec, arrive, actives, Option.getD_some, Nat.sub_self, Nat.reduceSub,
    Nat.reduceAdd, hut, sOf_eq] at Eg Eh Em Ej Ek El
  simp only [z (some 0) (some 0) rfl rfl, z none (some 0) rfl rfl, z (some 0) none rfl rfl,
    z none none rfl rfl] at Ea Eb Ec Edd Ee Ef
  have mem := F_mem (η := η) (v := v) (i := i) (y := y) (p := p) hd hlam
  obtain ⟨⟨b1, dd1⟩, R00, R01, R10, R11⟩ := solve (u := uOf lam) (t := p * tauOf d)
    (a := F lam p η v i y (some 1) (some 0)) (b := F lam p η v i y (some 0) (some 1))
    (c := F lam p η v i y (some 1) none) (dd := F lam p η v i y (some 0) (some 2))
    (e := F lam p η v i y (some 1) (some 1)) (f := F lam p η v i y none (some 1))
    (g := F lam p η v i y (some 2) (some 0)) (h := F lam p η v i y (some 2) none)
    (m := F lam p η v i y (some 1) (some 2)) (j := F lam p η v i y none (some 2))
    (k := F lam p η v i y (some 2) (some 1)) (l := F lam p η v i y (some 0) (some 3))
    hu0.le hu1 ht0 ht1 (mem _ _).1 (mem _ _) (mem _ _) (mem _ _).1 (mem _ _).1 (mem _ _).1
    (mem _ _).1 (mem _ _).1 (mem _ _).1 (mem _ _) (mem _ _).2 (mem _ _).2
    (by linear_combination Ea) (by linear_combination Eb) (by linear_combination Ec)
    (unloop' hu0 (by linear_combination Edd))
    (by linear_combination Ee) (by linear_combination Ef)
    (unloop' hu0 (by linear_combination Eg))
    (unloop' hu0 (by linear_combination Eh))
    (by linear_combination Em)
    (unloop' hu0 (by linear_combination Ej))
    (unloop' hu0 (by linear_combination Ek))
    (unloop' hu0 (by linear_combination El))
  refine ⟨?_, b1, dd1⟩
  -- the topplings of `i` alone
  have Bz : ∀ b, B lam p η v i y (some 0) b = 0 := fun b => B_zero P rfl
  have Bs : ∀ b, B lam p η v i y none b = 0 := fun b => B_zero P rfl
  have B1 : ∀ b, B lam p η v i y (some 1) b = uOf lam * (p * tauOf d) := by
    intro b
    have h := B_i (η := η) P hd hlam hp1 h1 b
    simp only [sleepTry, dec, actives, Option.getD_some, Nat.sub_self, hut, Bz, Bs] at h
    linear_combination h
  have B2 : ∀ b, B lam p η v i y (some 2) b
      = p * tauOf d + (1 - p * tauOf d) * (uOf lam * (p * tauOf d)) := by
    intro b
    have h := B_i (η := η) P hd hlam hp1 h2 b
    simp only [sleepTry, dec, actives, Option.getD_some, Nat.reduceSub, hut, B1, sOf_eq] at h
    exact unloop' hu0 (by linear_combination h)
  rcases hi with hi | hi <;> rcases hy with hy | hy <;>
    simp only [hi, hy, bit, arrive, B1, B2, reduceCtorEq, ite_true, ite_false, Nat.reduceAdd]
  · exact R00
  · exact R01
  · exact R10
  · exact R11

/-! ## Two different further sites -/

/-- Both further sites bring a particle back, `i` alone does not. -/
def R (η : Site d → Option ℕ) (v i y y' : Site d) (a b b' : Option ℕ) : Set (OneStep.Stacks d) :=
  (E2 η v i y a b ∩ E2 η v i y' a b') \ E1 η v i y a b

private lemma E2_empty (P : Path v i y) {a b : Option ℕ} (ha : actives a = 0)
    (hb : actives b = 0) : E2 η v i y a b = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ => not_reach_st P ha hb

private lemma R_empty {y' : Site d} (P : Path v i y) (P' : Path v i y') {a b b' : Option ℕ}
    (ha : actives a = 0) (h : actives b = 0 ∨ actives b' = 0) : R η v i y y' a b b' = ∅ := by
  unfold R
  rcases h with h | h
  · rw [E2_empty P ha h, Set.empty_inter, Set.empty_sdiff]
  · rw [E2_empty P' ha h, Set.inter_empty, Set.empty_sdiff]

private lemma measurableSet_R {y' : Site d} (a b b' : Option ℕ) :
    MeasurableSet (R η v i y y' a b b') :=
  ((measurableSet_reach _ _ _).inter (measurableSet_reach _ _ _)).diff (measurableSet_reach _ _ _)

/-- What `i` alone does depends neither on the further site nor on its value. -/
private lemma E1_congr {y' : Site d} (P : Path v i y) (P' : Path v i y') (a b b' : Option ℕ) :
    E1 η v i y a b = E1 η v i y' a b' := by
  refine Set.ext fun ξ => reach_congr fun z hz => ?_
  rcases hz with hz | rfl
  · rw [Set.mem_singleton_iff.1 hz, st_i P, st_i P']
  · rw [st_v P, st_v P']

section Overlap

variable {y' : Site d} (P : Path v i y) (P' : Path v i y')
include P P'

private lemma R_none {a : Option ℕ} (ha : 0 < actives a) (b b' : Option ℕ) (k : Bool) :
    {ξ | pre i (none, k) ξ ∈ R η v i y y' a b b'} = R η v i y y' (sleepTry a) b b' := by
  refine Set.ext fun ξ => ?_
  change (Reach (st η v i y a b) (pre i (none, k) ξ) {i, y} v
      ∧ Reach (st η v i y' a b') (pre i (none, k) ξ) {i, y'} v)
    ∧ ¬Reach (st η v i y a b) (pre i (none, k) ξ) {i} v ↔ _
  rw [reach_i P ha, reach_i P' ha, reach1_i P ha]
  exact Iff.rfl

omit P' in
private lemma R_hit {a : Option ℕ} (ha : 0 < actives a) (b b' : Option ℕ) {g : Fin d × Bool}
    (h : v = nbr i g) : {ξ | pre i (some g, true) ξ ∈ R η v i y y' a b b'} = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun ξ hξ => hξ.2 ?_
  change Reach (st η v i y a b) (pre i (some g, true) ξ) {i} v
  rw [reach1_i P ha]
  change if true = true ∧ v = nbr i g then True else _
  rw [ite_eq_left ⟨rfl, h⟩]
  trivial

private lemma R_miss {a : Option ℕ} (ha : 0 < actives a) (b b' : Option ℕ) {g : Fin d × Bool}
    {k : Bool} (h : ¬(k = true ∧ v = nbr i g)) :
    {ξ | pre i (some g, k) ξ ∈ R η v i y y' a b b'}
      = R η v i y y' (dec a) (if k = true ∧ y = nbr i g then arrive b else b)
          (if k = true ∧ y' = nbr i g then arrive b' else b') := by
  unfold R
  rw [E1_congr (η := η) P P (dec a) (if k = true ∧ y = nbr i g then arrive b else b) b]
  refine Set.ext fun ξ => ?_
  change (Reach (st η v i y a b) (pre i (some g, k) ξ) {i, y} v
      ∧ Reach (st η v i y' a b') (pre i (some g, k) ξ) {i, y'} v)
    ∧ ¬Reach (st η v i y a b) (pre i (some g, k) ξ) {i} v ↔ _
  rw [reach_i P ha, reach_i P' ha, reach1_i P ha]
  change ((if k = true ∧ v = nbr i g then True else _)
      ∧ (if k = true ∧ v = nbr i g then True else _))
    ∧ ¬(if k = true ∧ v = nbr i g then True else _) ↔ _
  rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
  exact Iff.rfl

variable (hd : 0 < d) (hlam : 0 < lam) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hyy : y ≠ y')
include hd hlam hyy

omit hp in
/-- With one particle at `i` and none at the further sites, only one of them can be used. -/
private lemma R_one {b b' : Option ℕ} (hb : actives b = 0) (hb' : actives b' = 0) :
    (stackLaw d lam p).real (R η v i y y' (some 1) b b') = 0 := by
  have h1 : 0 < actives (some 1) := Nat.one_pos
  have h : ∀ c, (stackLaw d lam p).real {ξ | pre i c ξ ∈ R η v i y y' (some 1) b b'} = 0 := by
    rintro ⟨_ | g, k⟩
    · rw [R_none P P' h1, R_empty P P' (show actives (sleepTry (some 1)) = 0 from rfl) (Or.inl hb),
        measureReal_empty]
    by_cases h : k = true ∧ v = nbr i g
    · obtain ⟨rfl, h⟩ := h
      rw [R_hit P h1 b b' h, measureReal_empty]
    rw [R_miss P P' h1 b b' h, R_empty P P' (show actives (dec (some 1)) = 0 from rfl),
      measureReal_empty]
    by_cases hg : k = true ∧ y = nbr i g
    · right
      rw [ite_eq_right fun h' => hyy (hg.2.trans h'.2.symm)]
      exact hb'
    · left
      rw [ite_eq_right hg]
      exact hb
  rw [real_split hd hlam i (measurableSet_R _ _ _)]
  simp only [h, integral_zero]

include hp

/-- One of the two further sites has a particle and `i` has one. -/
private lemma R_left {c b' : Option ℕ} (hb' : actives b' = 0) :
    (stackLaw d lam p).real (R η v i y y' (some 1) c b')
      = uOf lam * tauOf d * p
        * (stackLaw d lam p).real (R η v i y y' (some 0) c (arrive b')) := by
  have := isProb (p := p) hd hlam
  have h1 : 0 < actives (some 1) := Nat.one_pos
  have h0 : actives (dec (some 1)) = 0 := rfl
  obtain ⟨gy, hgy⟩ := P'.toY
  have hn : ∀ k, (stackLaw d lam p).real {ξ | pre i (none, k) ξ ∈ R η v i y y' (some 1) c b'}
      = 0 := fun k => by
    rw [R_none P P' h1, R_empty P P' (show actives (sleepTry (some 1)) = 0 from rfl) (Or.inr hb'),
      measureReal_empty]
  have hf : ∀ g, (stackLaw d lam p).real {ξ | pre i (some g, false) ξ ∈ R η v i y y' (some 1) c b'}
      = 0 := fun g => by
    rw [R_miss P P' h1 c b' (by simp), R_empty P P' h0 (Or.inr (by simpa using hb')),
      measureReal_empty]
  have ht : ∀ g, g ≠ gy → (stackLaw d lam p).real
      {ξ | pre i (some g, true) ξ ∈ R η v i y y' (some 1) c b'} = 0 := fun g hg => by
    by_cases h : v = nbr i g
    · rw [R_hit P h1 c b' h, measureReal_empty]
    have hy' : ¬(true = true ∧ y' = nbr i g) := fun h' =>
      hg (nbr_inj i (h'.2.symm.trans hgy.symm))
    rw [R_miss P P' h1 c b' (fun h' => h h'.2), R_empty P P' h0 (Or.inr ?_), measureReal_empty]
    rw [ite_eq_right hy']
    exact hb'
  have hv : v ≠ nbr i gy := fun h => P'.yv (hgy.symm.trans h.symm)
  have hy : ¬(true = true ∧ y = nbr i gy) := fun h => hyy (h.2.trans hgy)
  have hm : (stackLaw d lam p).real {ξ | pre i (some gy, true) ξ ∈ R η v i y y' (some 1) c b'}
      = (stackLaw d lam p).real (R η v i y y' (some 0) c (arrive b')) := by
    rw [R_miss P P' h1 c b' (fun h' => hv h'.2), ite_eq_right hy, ite_eq_left ⟨rfl, hgy.symm⟩]
    rfl
  rw [real_split hd hlam i (measurableSet_R _ _ _), avg hd hlam hp _ _ _ hn hf,
    sum_one _ fun g hg => by rw [ht g hg, sub_self], hm]
  ring

private lemma R_right {b c' : Option ℕ} (hb : actives b = 0) :
    (stackLaw d lam p).real (R η v i y y' (some 1) b c')
      = uOf lam * tauOf d * p
        * (stackLaw d lam p).real (R η v i y y' (some 0) (arrive b) c') := by
  have sw : ∀ a x x', R η v i y y' a x x' = R η v i y' y a x' x := fun a x x' => by
    rw [R, R, Set.inter_comm, E1_congr P P' a x x']
  rw [sw, sw]
  exact R_left P' P hd hlam hp hyy.symm hb

/-- Two particles at `i`: one for each further site. -/
private lemma R_two {b b' : Option ℕ} (hb : actives b = 0) (hb' : actives b' = 0) :
    (stackLaw d lam p).real (R η v i y y' (some 2) b b')
      = 2 * uOf lam * (p * tauOf d) ^ 2
        * (stackLaw d lam p).real (R η v i y y' (some 0) (arrive b) (arrive b')) := by
  have := isProb (p := p) hd hlam
  have h2 : 0 < actives (some 2) := Nat.two_pos
  have h1 : (stackLaw d lam p).real (R η v i y y' (some 1) b b') = 0 :=
    R_one P P' hd hlam hyy hb hb'
  obtain ⟨gy, hgy⟩ := P.toY
  obtain ⟨gy', hgy'⟩ := P'.toY
  have hne : gy ≠ gy' := by
    rintro rfl
    exact hyy (hgy.symm.trans hgy')
  have hn : ∀ k, (stackLaw d lam p).real {ξ | pre i (none, k) ξ ∈ R η v i y y' (some 2) b b'}
      = (stackLaw d lam p).real (R η v i y y' (some 2) b b') := fun k => by
    rw [R_none P P' h2]
    rfl
  have hf : ∀ g, (stackLaw d lam p).real {ξ | pre i (some g, false) ξ ∈ R η v i y y' (some 2) b b'}
      = 0 := fun g => by
    rw [R_miss P P' h2 b b' (by simp)]
    simpa [dec, actives] using h1
  have ht : ∀ g, g ≠ gy → g ≠ gy' → (stackLaw d lam p).real
      {ξ | pre i (some g, true) ξ ∈ R η v i y y' (some 2) b b'} = 0 := fun g hg hg' => by
    by_cases h : v = nbr i g
    · rw [R_hit P h2 b b' h, measureReal_empty]
    have e1 : ¬(true = true ∧ y = nbr i g) := fun h' => hg (nbr_inj i (h'.2.symm.trans hgy.symm))
    have e2 : ¬(true = true ∧ y' = nbr i g) := fun h' =>
      hg' (nbr_inj i (h'.2.symm.trans hgy'.symm))
    rw [R_miss P P' h2 b b' (fun h' => h h'.2), ite_eq_right e1, ite_eq_right e2]
    exact h1
  have hv : v ≠ nbr i gy := fun h => P.yv (hgy.symm.trans h.symm)
  have hv' : v ≠ nbr i gy' := fun h => P'.yv (hgy'.symm.trans h.symm)
  have m1 : (stackLaw d lam p).real {ξ | pre i (some gy, true) ξ ∈ R η v i y y' (some 2) b b'}
      = (stackLaw d lam p).real (R η v i y y' (some 1) (arrive b) b') := by
    have e : ¬(true = true ∧ y' = nbr i gy) := fun h => hyy (hgy.symm.trans h.2.symm)
    rw [R_miss P P' h2 b b' (fun h' => hv h'.2), ite_eq_left ⟨rfl, hgy.symm⟩, ite_eq_right e]
    rfl
  have m2 : (stackLaw d lam p).real {ξ | pre i (some gy', true) ξ ∈ R η v i y y' (some 2) b b'}
      = (stackLaw d lam p).real (R η v i y y' (some 1) b (arrive b')) := by
    have e : ¬(true = true ∧ y = nbr i gy') := fun h => hyy (h.2.trans hgy')
    rw [R_miss P P' h2 b b' (fun h' => hv' h'.2), ite_eq_right e, ite_eq_left ⟨rfl, hgy'.symm⟩]
    rfl
  have h : (stackLaw d lam p).real (R η v i y y' (some 2) b b')
      = sOf lam * (stackLaw d lam p).real (R η v i y y' (some 2) b b') + uOf lam * 0
        + uOf lam * tauOf d * p
          * (((stackLaw d lam p).real (R η v i y y' (some 1) (arrive b) b') - 0)
            + ((stackLaw d lam p).real (R η v i y y' (some 1) b (arrive b')) - 0)) := by
    conv_lhs => rw [real_split hd hlam i (measurableSet_R _ _ _)]
    rw [avg hd hlam hp _ _ _ hn hf, sum_two hne _ fun g hg hg' => by rw [ht g hg hg', sub_self],
      m1, m2]
  rw [R_left P P' hd hlam hp hyy hb', R_right P P' hd hlam hp hyy hb, sOf_eq] at h
  refine (unloop (uOf_mem hlam).1 (y := 2 * uOf lam * (p * tauOf d) ^ 2
    * (stackLaw d lam p).real (R η v i y y' (some 0) (arrive b) (arrive b'))) ?_)
  linear_combination h

omit P' in
/-- Both further sites used with particles already there. -/
private lemma G_le {c c' : Option ℕ} (hc : c = some 1 ∨ c = some 2) :
    (stackLaw d lam p).real (E2 η v i y (some 0) c ∩ E2 η v i y' (some 0) c')
      ≤ 2 * (p * tauOf d) * F lam p η v i y' (some 0) c' := by
  have := isProb (p := p) hd hlam
  set G : Option ℕ → ℝ := fun x =>
    (stackLaw d lam p).real (E2 η v i y (some 0) x ∩ E2 η v i y' (some 0) c') with hG
  set F' : ℝ := F lam p η v i y' (some 0) c' with hF'
  have hF0 : 0 ≤ F' := measureReal_nonneg
  have h0 : ∀ x, actives x = 0 → G x = 0 := fun x hx => by
    simp only [hG]
    rw [E2_empty P rfl hx, Set.empty_inter, measureReal_empty]
  have hyS : y ∉ ({i, y'} : Set (Site d)) := by
    rintro (h | h)
    exacts [P.yi h, hyy h]
  have e : ∀ x, 0 < actives x → ∀ c0 : Instr d × Bool,
      {ξ | pre y c0 ξ ∈ E2 η v i y (some 0) x ∩ E2 η v i y' (some 0) c'}
        = {ξ | match c0.1 with
            | none => Reach (st η v i y (some 0) (sleepTry x)) ξ {i, y} v
            | some g => Reach (st η v i y
                (if c0.2 = true ∧ i = nbr y g then arrive (some 0) else some 0) (dec x))
                ξ {i, y} v}
          ∩ E2 η v i y' (some 0) c' := fun x hx c0 => by
    refine Set.ext fun ξ => and_congr ?_ ?_
    · exact reach_y P hx c0
    · exact reach_pre_of_notMem hyS c0
  obtain ⟨gi, hgi⟩ := P.toI
  have hi' : ∀ g, g ≠ gi → ¬(true = true ∧ i = nbr y g) := fun g hg h =>
    hg (nbr_inj y (h.2.symm.trans hgi.symm))
  have eq : ∀ x, 0 < actives x → ∃ T : ℝ, 0 ≤ T ∧ T ≤ F' ∧
      G x = sOf lam * G (sleepTry x) + uOf lam * G (dec x)
        + uOf lam * tauOf d * p * (T - G (dec x)) := by
    intro x hx
    set V : Instr d × Bool → ℝ := fun c0 => (stackLaw d lam p).real
      {ξ | pre y c0 ξ ∈ E2 η v i y (some 0) x ∩ E2 η v i y' (some 0) c'} with hV
    have hn : ∀ k, V (none, k) = G (sleepTry x) := fun k => by
      simp only [hV, e x hx]
      rfl
    have hf : ∀ g, V (some g, false) = G (dec x) := fun g => by
      simp only [hV, e x hx, Bool.false_eq_true, false_and, ite_false]
      rfl
    have ht : ∀ g, g ≠ gi → V (some g, true) = G (dec x) := fun g hg => by
      simp only [hV, e x hx, true_and,
        ite_eq_right (show i ≠ nbr y g from fun h => hi' g hg ⟨rfl, h⟩)]
      rfl
    have htop : V (some gi, true) ≤ F' := by
      simp only [hV, e x hx]
      exact measureReal_mono Set.inter_subset_right
    refine ⟨V (some gi, true), measureReal_nonneg, htop, ?_⟩
    have hsp : G x = ∫ c0, V c0 ∂oneLaw d lam p :=
      real_split hd hlam y ((measurableSet_reach _ _ _).inter (measurableSet_reach _ _ _))
    rw [hsp, avg hd hlam hp V _ _ hn hf,
      sum_one _ fun g hg => by rw [ht g hg, sub_self]]
  obtain ⟨hu0, hu1⟩ := uOf_mem hlam
  have ht0 : 0 ≤ p * tauOf d := mul_nonneg hp.1 (by unfold tauOf; positivity)
  have hut : uOf lam * tauOf d * p = uOf lam * (p * tauOf d) := by ring
  have G1 : G (some 1) ≤ p * tauOf d * F' := by
    obtain ⟨T, hT0, hT, h⟩ := eq (some 1) Nat.one_pos
    rw [h0 (sleepTry (some 1)) rfl, h0 (dec (some 1)) rfl, hut] at h
    have h' : G (some 1) = uOf lam * (p * tauOf d * T) := by linear_combination h
    rw [h']
    exact (mul_le_of_le_one_left (mul_nonneg ht0 hT0) hu1).trans (mul_le_mul_of_nonneg_left hT ht0)
  change G c ≤ 2 * (p * tauOf d) * F'
  have hb := mul_nonneg ht0 hF0
  rcases hc with rfl | rfl
  · linarith
  obtain ⟨T, -, hT, h⟩ := eq (some 2) Nat.two_pos
  rw [show sleepTry (some 2) = some 2 from rfl, show dec (some 2) = some 1 from rfl, hut,
    sOf_eq] at h
  have h' : G (some 2) = G (some 1) + p * tauOf d * (T - G (some 1)) :=
    unloop hu0 (by linear_combination h)
  have h1 : 0 ≤ p * tauOf d * G (some 1) := mul_nonneg ht0 measureReal_nonneg
  have h2 := mul_le_mul_of_nonneg_left hT ht0
  rw [h']
  linear_combination G1 + h2 + h1

end Overlap

/-- Two further sites are both needed with probability `O(τ⁵)`. -/
private lemma overlap {y' : Site d} (P : Path v i y) (P' : Path v i y') (hyy : y ≠ y')
    (hd : 0 < d) (hlam : 0 < lam) (hp : p ∈ Set.Icc (0 : ℝ) (1 / 8))
    (hi : η i = some 0 ∨ η i = none) (hy : η y = some 0 ∨ η y = none)
    (hy' : η y' = some 0 ∨ η y' = none) :
    (stackLaw d lam p).real (R η v i y y' (arrive (η i)) (η y) (η y'))
      ≤ 40 * (p * tauOf d) ^ 5 := by
  have := isProb (p := p) hd hlam
  have hp1 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.trans (by norm_num)⟩
  obtain ⟨hu0, hu1⟩ := uOf_mem hlam
  obtain ⟨ht0, -, -⟩ := tp_mem (d := d) hd hp
  have ht5 : (0 : ℝ) ≤ (p * tauOf d) ^ 5 := pow_nonneg ht0 5
  have z : ∀ x : Option ℕ, x = some 0 ∨ x = none → actives x = 0 := by
    rintro x (rfl | rfl) <;> rfl
  have arr : ∀ x : Option ℕ, x = some 0 ∨ x = none → arrive x = some 1 ∨ arrive x = some 2 := by
    rintro x (rfl | rfl)
    exacts [Or.inl rfl, Or.inr rfl]
  rcases hi with hi | hi
  · rw [hi, show arrive (some 0) = some 1 from rfl,
      R_one P P' hd hlam hyy (z _ hy) (z _ hy')]
    linarith
  rw [hi, show arrive none = some 2 from rfl,
    R_two P P' hd hlam hp1 hyy (z _ hy) (z _ hy')]
  have hF : F lam p η v i y' (some 0) (arrive (η y')) ≤ 10 * (p * tauOf d) ^ 2 := by
    obtain ⟨-, h1, h2⟩ := main P' hd hlam hp (Or.inr hi) hy'
    rcases arr _ hy' with h | h <;> rw [h]
    · have := pow_nonneg ht0 2
      linarith
    · exact h2
  have h0 : (stackLaw d lam p).real (R η v i y y' (some 0) (arrive (η y)) (arrive (η y')))
      ≤ 20 * (p * tauOf d) ^ 3 := by
    refine (measureReal_mono Set.sdiff_subset).trans
      ((G_le P hd hlam hp1 hyy (arr _ hy)).trans ?_)
    linear_combination mul_le_mul_of_nonneg_left hF (mul_nonneg zero_le_two ht0)
  have h1 := mul_le_mul_of_nonneg_left h0 (show 0 ≤ 2 * uOf lam * (p * tauOf d) ^ 2 by positivity)
  have h2 : uOf lam * (p * tauOf d) ^ 5 ≤ (p * tauOf d) ^ 5 := mul_le_of_le_one_left ht5 hu1
  linear_combination h1 + 40 * h2

/-! ## All further sites of one neighbour -/

/-- The return from the neighbour `i` through one of the further sites. -/
private lemma local_i {ι : Type*} [DecidableEq ι] (Y : ι → Site d) (s : Finset ι)
    (P : ∀ f ∈ s, Path v i (Y f)) (hY : Set.InjOn Y s) (hd : 0 < d) (hlam : 0 < lam)
    (hp : p ∈ Set.Icc (0 : ℝ) (1 / 8)) (hi : η i = some 0 ∨ η i = none)
    (hy : ∀ f ∈ s, η (Y f) = some 0 ∨ η (Y f) = none) :
    |(stackLaw d lam p).real (⋃ f ∈ s, (E2 η v i (Y f) (arrive (η i)) (η (Y f))
          \ E1 η v i (Y f) (arrive (η i)) (η (Y f))))
        - ∑ f ∈ s, (uOf lam ^ 2 + bit η i) * (uOf lam + bit η (Y f)) * (p * tauOf d) ^ 3|
      ≤ (s.card : ℝ) * (200 * (p * tauOf d) ^ 4)
        + (s.card : ℝ) * ((s.card : ℝ) * (40 * (p * tauOf d) ^ 5)) := by
  have := isProb (p := p) hd hlam
  obtain ⟨ht0, -, -⟩ := tp_mem (d := d) hd hp
  set X : ι → Set (OneStep.Stacks d) := fun f =>
    E2 η v i (Y f) (arrive (η i)) (η (Y f)) \ E1 η v i (Y f) (arrive (η i)) (η (Y f)) with hX
  change |(stackLaw d lam p).real (⋃ f ∈ s, X f) - _| ≤ _
  have hm : ∀ f, MeasurableSet (X f) := fun f =>
    (measurableSet_reach _ _ _).diff (measurableSet_reach _ _ _)
  have hXr : ∀ f, (stackLaw d lam p).real (X f)
      = F lam p η v i (Y f) (arrive (η i)) (η (Y f))
        - B lam p η v i (Y f) (arrive (η i)) (η (Y f)) := fun f =>
    measureReal_sdiff (fun ξ h => reach_mono (by simp) h) (measurableSet_reach _ _ _)
  have h1 : |∑ f ∈ s, (stackLaw d lam p).real (X f)
      - ∑ f ∈ s, (uOf lam ^ 2 + bit η i) * (uOf lam + bit η (Y f)) * (p * tauOf d) ^ 3|
        ≤ (s.card : ℝ) * (200 * (p * tauOf d) ^ 4) := by
    rw [← Finset.sum_sub_distrib, ← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f hf => ?_)
    rw [hXr]
    exact (main (P f hf) hd hlam hp hi (hy f hf)).1
  have h2 : ∑ f ∈ s, ∑ g ∈ s.erase f, (stackLaw d lam p).real (X f ∩ X g)
      ≤ (s.card : ℝ) * ((s.card : ℝ) * (40 * (p * tauOf d) ^ 5)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun f hf => ?_
    have hc : ((s.erase f).card : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast Finset.card_erase_le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (mul_nonneg (by norm_num) (pow_nonneg ht0 5)))
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun g hg => ?_
    obtain ⟨hgf, hg⟩ := Finset.mem_erase.1 hg
    refine (measureReal_mono ?_).trans (overlap (P f hf) (P g hg)
      (fun h => hgf (hY hg hf h.symm)) hd hlam hp hi (hy f hf) (hy g hg))
    exact fun ξ h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩
  have hlo := bonferroni (stackLaw d lam p) X hm s
  have hhi : (stackLaw d lam p).real (⋃ f ∈ s, X f) ≤ ∑ f ∈ s, (stackLaw d lam p).real (X f) :=
    measureReal_biUnion_finset_le _ _
  have h3 : 0 ≤ (s.card : ℝ) * ((s.card : ℝ) * (40 * (p * tauOf d) ^ 5)) := by
    have := pow_nonneg ht0 5
    positivity
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

/-! ## The local statement -/

/-- The further sites: the steps from the neighbour which do not come back. -/
noncomputable def valid (v : Site d) (e : Fin d × Bool) : Finset (Fin d × Bool) :=
  Finset.univ.filter fun f => nbr (nbr v e) f ≠ v

lemma card_valid_le (v : Site d) (e : Fin d × Bool) : ((valid v e).card : ℝ) ≤ 2 * d := by
  refine le_trans (Nat.cast_le.2 (Finset.card_le_univ _)) ?_
  simp [Fintype.card_prod, mul_comm]

/-- The probability of the event of `SameRetStmt` for one state. -/
theorem real_local (hd : 0 < d) (hlam : 0 < lam) (hp : p ∈ Set.Icc (0 : ℝ) (1 / 8))
    (hη : HeldState v η) :
    |(stackLaw d lam p).real {ξ | (∃ e f : Fin d × Bool, nbr (nbr v e) f ≠ v ∧
            RetFrom η ξ v {nbr v e, nbr (nbr v e) f}) ∧ ¬∃ e : Fin d × Bool, RetFrom η ξ v
                {nbr v e}}
        - ∑ e : Fin d × Bool, ∑ f ∈ valid v e, uOf lam * p ^ 4
            * ((uOf lam ^ 2 + bit η (nbr v e)) * (uOf lam + bit η (nbr (nbr v e) f)))
            * tauOf d ^ 4|
      ≤ 240 * tauOf d ^ 3 := by
  have := isProb (p := p) hd hlam
  have hp1 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.trans (by norm_num)⟩
  obtain ⟨hu0, hu1⟩ := uOf_mem hlam
  obtain ⟨ht0, -, -⟩ := tp_mem (d := d) hd hp
  have hτ : 0 ≤ tauOf d := by unfold tauOf; positivity
  have hD : tauOf d * (2 * d) = 1 := by
    have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    unfold tauOf
    field_simp
  have hη0 : ∀ x, x ≠ v → η x = some 0 ∨ η x = none := fun x hx => by
    have h := hη.2 x hx
    rcases hx' : η x with _ | n
    · exact Or.inr rfl
    · rw [hx'] at h
      exact Or.inl (congrArg some h)
  have hv1 : 0 < actives (η v) := by rw [hη.1]; exact Nat.one_pos
  set E : Set (OneStep.Stacks d) := {ξ | (∃ e f : Fin d × Bool, nbr (nbr v e) f ≠ v ∧
    RetFrom η ξ v {nbr v e, nbr (nbr v e) f}) ∧ ¬∃ e : Fin d × Bool, RetFrom η ξ v {nbr v e}}
        with hE
  have hEm : MeasurableSet E := by
    have h : ∀ S : Set (Site d), MeasurableSet {ξ : OneStep.Stacks d | RetFrom η ξ v S} :=
      fun S => by
        let _ : MeasurableSpace (Option ℕ) := ⊤
        exact (RetReduce.measurableSet_retFrom v S).preimage (measurable_prodMk_left (x := η))
    have h1 : E = (⋃ e : Fin d × Bool, ⋃ f : Fin d × Bool, ⋃ _ : nbr (nbr v e) f ≠ v,
          {ξ | RetFrom η ξ v {nbr v e, nbr (nbr v e) f}})
        ∩ (⋃ e : Fin d × Bool, {ξ | RetFrom η ξ v {nbr v e}})ᶜ := by
      ext ξ
      simp only [hE, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_compl_iff,
        exists_prop]
    rw [h1]
    exact (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun _ => h _).inter (MeasurableSet.iUnion fun _ => h _).compl
  -- the first toppling, at `v`
  have hret : ∀ (c : Instr d × Bool) (ξ : OneStep.Stacks d) (S : Set (Site d)),
      RetFrom η (pre v c ξ) v S ↔ Reach (OneStep.step v c η) ξ S v := fun c ξ S => by
    rw [retFrom_iff_reach, top_pre, shiftAt_pre]
    exact and_iff_right hv1
  have hstep : ∀ (c : Instr d × Bool) (z : Site d),
      OneStep.step v c η z = act v c.1 c.2 z (η z) := fun c z => by
    rw [OneStep.step, useK_apply]
  have hstepv : ∀ c : Instr d × Bool, c.1 ≠ none → OneStep.step v c η v = some 0 := by
    rintro ⟨_ | g, k⟩ h
    · exact absurd rfl h
    · rw [hstep]
      simp only [act, ite_true, hη.1]
      rfl
  have hother : ∀ (g : Fin d × Bool) (k : Bool) (z : Site d), z ≠ v →
      ¬(k = true ∧ z = nbr v g) → OneStep.step v (some g, k) η z = η z := fun g k z hz h => by
    rw [hstep]
    simp only [act, ite_eq_right hz, ite_eq_right h]
  have dead : ∀ (c : Instr d × Bool) (S : Set (Site d)) (ξ : OneStep.Stacks d),
      (∀ x ∈ S, actives (OneStep.step v c η x) = 0) → actives (OneStep.step v c η v) = 0 →
        ¬RetFrom η (pre v c ξ) v S := fun c S ξ h1 h2 h =>
    not_reach ξ h1 h2 ((hret c ξ S).1 h)
  have hsleep : ∀ k z, actives (OneStep.step v (none, k) η z) = 0 := fun k z => by
    rw [hstep]
    by_cases hz : z = v
    · subst hz
      simp only [act, ite_true, hη.1]
      rfl
    · simp only [act, ite_eq_right hz]
      exact hη.2 z hz
  have z0 : ∀ c, (∀ ξ, pre v c ξ ∉ E) → (stackLaw d lam p).real {ξ | pre v c ξ ∈ E} = 0 :=
    fun c h => by
      rw [show {ξ | pre v c ξ ∈ E} = ∅ from Set.eq_empty_of_forall_notMem h, measureReal_empty]
  have hn : ∀ k, (stackLaw d lam p).real {ξ | pre v (none, k) ξ ∈ E} = 0 := fun k =>
    z0 _ fun ξ h => by
      obtain ⟨e, f, -, h⟩ := h.1
      exact dead _ _ _ (fun x _ => hsleep k x) (hsleep k v) h
  have hf : ∀ g, (stackLaw d lam p).real {ξ | pre v (some g, false) ξ ∈ E} = 0 := fun g =>
    z0 _ fun ξ h => by
      obtain ⟨e, f, hef, h⟩ := h.1
      have P := path_of v e f hef
      refine dead _ _ _ (fun x hx => ?_) (by rw [hstepv _ (by simp)]; rfl) h
      have hx' : x ≠ v := by
        rcases hx with rfl | rfl
        exacts [P.iv, P.yv]
      rw [hother g false x hx' (by simp)]
      exact hη.2 x hx'
  -- a retained jump to the neighbour `g`
  set Ag : Fin d × Bool → ℝ := fun g => (stackLaw d lam p).real (⋃ f ∈ valid v g,
    (E2 η v (nbr v g) (nbr (nbr v g) f) (arrive (η (nbr v g))) (η (nbr (nbr v g) f))
      \ E1 η v (nbr v g) (nbr (nbr v g) f) (arrive (η (nbr v g))) (η (nbr (nbr v g) f)))) with hAg
  have ht : ∀ g, (stackLaw d lam p).real {ξ | pre v (some g, true) ξ ∈ E} = Ag g := by
    intro g
    refine congrArg _ (Set.ext fun ξ => ?_)
    have P : ∀ f ∈ valid v g, Path v (nbr v g) (nbr (nbr v g) f) := fun f hf =>
      path_of v g f (Finset.mem_filter.1 hf).2
    have hg : nbr v g ≠ v := nbr_ne_self v g
    have hgi : OneStep.step v (some g, true) η (nbr v g) = arrive (η (nbr v g)) := by
      rw [hstep]
      simp only [act, ite_eq_right hg, and_self, ite_true]
    -- the other neighbours and the sites two steps away have nothing to topple
    have hnb : ∀ e, e ≠ g → actives (OneStep.step v (some g, true) η (nbr v e)) = 0 :=
      fun e he => by
        rw [hother g true _ (nbr_ne_self v e) (fun h => he (nbr_inj v h.2))]
        exact hη.2 _ (nbr_ne_self v e)
    have htwo : ∀ e f, nbr (nbr v e) f ≠ v → nbr (nbr v e) f ≠ nbr v g ∧
        actives (OneStep.step v (some g, true) η (nbr (nbr v e) f)) = 0 := fun e f hef => by
      have hne : nbr (nbr v e) f ≠ nbr v g := ne_of_par (by rw [par_nbr, par_nbr, par_nbr])
      refine ⟨hne, ?_⟩
      rw [hother g true _ hef (fun h => hne h.2)]
      exact hη.2 _ hef
    have hv0 : actives (OneStep.step v (some g, true) η v) = 0 := by
      rw [hstepv _ (by simp)]
      rfl
    have agree : ∀ f ∈ valid v g, ∀ z, z ∈ ({nbr v g, nbr (nbr v g) f} : Set (Site d)) ∨ z = v →
        OneStep.step v (some g, true) η z
          = st η v (nbr v g) (nbr (nbr v g) f) (arrive (η (nbr v g))) (η (nbr (nbr v g) f)) z := by
      intro f hf z hz
      rcases hz with (rfl | rfl) | rfl
      · rw [hgi, st_i (P f hf)]
      · rw [st_y, hother g true _ (P f hf).yv (fun h => (htwo g f (P f hf).yv).1 h.2)]
      · rw [hstepv _ (by simp), st_v (P f hf)]
    have h2 : ∀ f ∈ valid v g, (RetFrom η (pre v (some g, true) ξ) v {nbr v g, nbr (nbr v g) f}
        ↔ ξ ∈ E2 η v (nbr v g) (nbr (nbr v g) f) (arrive (η (nbr v g))) (η (nbr (nbr v g) f))) :=
      fun f hf => (hret _ _ _).trans (reach_congr (agree f hf))
    have h1 : ∀ f ∈ valid v g, (RetFrom η (pre v (some g, true) ξ) v {nbr v g}
        ↔ ξ ∈ E1 η v (nbr v g) (nbr (nbr v g) f) (arrive (η (nbr v g))) (η (nbr (nbr v g) f))) :=
      fun f hf => (hret _ _ _).trans (reach_congr fun z hz => agree f hf z (by
        rcases hz with hz | hz
        exacts [Or.inl (Or.inl hz), Or.inr hz]))
    have only : ∀ e, e ≠ g → ¬RetFrom η (pre v (some g, true) ξ) v {nbr v e} := fun e he =>
      dead _ _ _ (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hnb e he) hv0
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_sdiff, exists_prop, hE]
    constructor
    · rintro ⟨⟨e, f, hef, h⟩, hno⟩
      have he : e = g := by
        by_contra he
        refine dead _ _ _ (fun x hx => ?_) hv0 h
        rcases hx with rfl | rfl
        exacts [hnb e he, (htwo e f hef).2]
      subst he
      have hf : f ∈ valid v e := Finset.mem_filter.2 ⟨Finset.mem_univ _, hef⟩
      exact ⟨f, hf, (h2 f hf).1 h, fun h' => hno ⟨e, (h1 f hf).2 h'⟩⟩
    · rintro ⟨f, hf, h, hno⟩
      refine ⟨⟨g, f, (P f hf).yv, (h2 f hf).2 h⟩, ?_⟩
      rintro ⟨e, he⟩
      by_cases heg : e = g
      · subst heg
        exact hno ((h1 f hf).1 he)
      · exact only e heg he
  have hsplit : (stackLaw d lam p).real E = uOf lam * tauOf d * p * ∑ g, Ag g := by
    rw [real_split hd hlam v hEm, avg hd hlam hp1 _ 0 0 hn hf]
    simp only [ht, sub_zero, mul_zero, zero_add]
  have hA : ∀ g, |Ag g - ∑ f ∈ valid v g, (uOf lam ^ 2 + bit η (nbr v g))
      * (uOf lam + bit η (nbr (nbr v g) f)) * (p * tauOf d) ^ 3| ≤ 240 * tauOf d ^ 3 := by
    intro g
    have P : ∀ f ∈ valid v g, Path v (nbr v g) (nbr (nbr v g) f) := fun f hf =>
      path_of v g f (Finset.mem_filter.1 hf).2
    refine (local_i (fun f => nbr (nbr v g) f) (valid v g) P (nbr_inj _).injOn hd hlam hp
      (hη0 _ (nbr_ne_self v g)) (fun f hf => hη0 _ (P f hf).yv)).trans ?_
    have hc := card_valid_le v g
    have hc0 : (0 : ℝ) ≤ ((valid v g).card : ℝ) := Nat.cast_nonneg _
    have h2d : (0 : ℝ) ≤ 2 * d := by positivity
    have hpt : p * tauOf d ≤ tauOf d := (tp_mem hd hp).2.2
    have h4 := pow_le_pow_left₀ ht0 hpt 4
    have h5 := pow_le_pow_left₀ ht0 hpt 5
    have t4 : (0 : ℝ) ≤ 200 * (p * tauOf d) ^ 4 := mul_nonneg (by norm_num) (pow_nonneg ht0 4)
    have t5 : (0 : ℝ) ≤ 40 * (p * tauOf d) ^ 5 := mul_nonneg (by norm_num) (pow_nonneg ht0 5)
    have a : ((valid v g).card : ℝ) * (200 * (p * tauOf d) ^ 4) ≤ (2 * d) * (200 * tauOf d ^ 4) :=
      mul_le_mul hc (mul_le_mul_of_nonneg_left h4 (by norm_num)) t4 h2d
    have b : ((valid v g).card : ℝ) * (((valid v g).card : ℝ) * (40 * (p * tauOf d) ^ 5))
        ≤ (2 * d) * ((2 * d) * (40 * tauOf d ^ 5)) :=
      mul_le_mul hc (mul_le_mul hc (mul_le_mul_of_nonneg_left h5 (by norm_num)) t5 h2d)
        (mul_nonneg hc0 t5) h2d
    have a' : (2 * d : ℝ) * (200 * tauOf d ^ 4) = 200 * tauOf d ^ 3 := by
      linear_combination (200 * tauOf d ^ 3) * hD
    have b' : (2 * d : ℝ) * ((2 * d) * (40 * tauOf d ^ 5)) = 40 * tauOf d ^ 3 := by
      linear_combination (40 * tauOf d ^ 3 * (tauOf d * (2 * d) + 1)) * hD
    linarith
  rw [hsplit]
  have e : ∑ e : Fin d × Bool, ∑ f ∈ valid v e, uOf lam * p ^ 4
        * ((uOf lam ^ 2 + bit η (nbr v e)) * (uOf lam + bit η (nbr (nbr v e) f))) * tauOf d ^ 4
      = uOf lam * tauOf d * p * ∑ g : Fin d × Bool, ∑ f ∈ valid v g,
          (uOf lam ^ 2 + bit η (nbr v g)) * (uOf lam + bit η (nbr (nbr v g) f))
            * (p * tauOf d) ^ 3 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [e, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (mul_nonneg (mul_nonneg hu0.le hτ) hp.1)]
  have hsum : |∑ g, (Ag g - ∑ f ∈ valid v g, (uOf lam ^ 2 + bit η (nbr v g))
        * (uOf lam + bit η (nbr (nbr v g) f)) * (p * tauOf d) ^ 3)|
      ≤ (2 * d) * (240 * tauOf d ^ 3) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun g _ => hA g).trans ?_)
    simp [Fintype.card_prod, mul_comm, mul_assoc]
  refine (mul_le_mul_of_nonneg_left hsum (mul_nonneg (mul_nonneg hu0.le hτ) hp.1)).trans ?_
  have h : uOf lam * tauOf d * p * ((2 * d) * (240 * tauOf d ^ 3))
      = uOf lam * p * (240 * tauOf d ^ 3) := by
    linear_combination (uOf lam * p * (240 * tauOf d ^ 3)) * hD
  rw [h]
  have h3 : (0 : ℝ) ≤ 240 * tauOf d ^ 3 := by positivity
  exact mul_le_of_le_one_left h3 ((mul_le_of_le_one_left hp.1 hu1).trans hp1.2)

private lemma bit_eq {η : Site d → Option ℕ} {x : Site d} (h : actives (η x) = 0) :
    bit η x = ((occW η x).toNat : ℝ) := by
  rcases hx : η x with _ | n
  · simp [bit, occW, hx]
  · rw [hx] at h
    have hn : n = 0 := h
    simp [bit, occW, hx, hn]

end SameRet

open SameRet in
/-- The local statement for returns through one neighbour, with the constant `240`. -/
theorem sameRetCore_holds : SameRetCore := by
  refine ⟨240, fun d lam p hd hlam hp v η hη => ?_⟩
  have h := SameRet.real_local (v := v) (η := η) hd hlam hp hη
  have hs : (∑ e : Fin d × Bool, ∑ f ∈ valid v e, uOf lam * p ^ 4
        * ((uOf lam ^ 2 + bit η (nbr v e)) * (uOf lam + bit η (nbr (nbr v e) f)))
        * tauOf d ^ 4)
      = uOf lam * p ^ 4 * tauOf d ^ 4 * ∑ e : Fin d × Bool, ∑ f : Fin d × Bool,
        (if nbr (nbr v e) f = v then 0 else
          (uOf lam ^ 2 + ((occW η (nbr v e)).toNat : ℝ))
            * (uOf lam + ((occW η (nbr (nbr v e) f)).toNat : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [valid, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : nbr (nbr v e) f = v
    · rw [ite_eq_right (not_not.2 hf), ite_eq_left hf, mul_zero]
    · have P := path_of v e f hf
      rw [ite_eq_left hf, ite_eq_right hf, bit_eq (hη.2 _ P.iv), bit_eq (hη.2 _ P.yv)]
      ring
  rwa [hs] at h

end ArwHighDim.Seeded
