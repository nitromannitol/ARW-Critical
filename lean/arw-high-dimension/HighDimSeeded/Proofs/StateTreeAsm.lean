/-
The tree of the model, read through its states, is the branching tree of states.

Both sides are compared on the cylinders of the first generations. On the model side one more
generation is given by the probability statement `VLawStmt`, on the other side by independence.
-/
import HighDimSeeded.Proofs.TreeChain

set_option autoImplicit false

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace StateTree

variable {d h : ℕ}

open scoped Classical

/-! ### Linearity and locality of `explore` -/

lemma explore_sum {ι : Type*} (lam : ℝ) (S : Finset ι) (a : ι → MvPolynomial (Fin 3) ℝ)
    (Φ : ι → Forest h → MvPolynomial (Fin 3) ℝ) :
    ∀ (ks : List ℕ) (F : Forest h), explore lam (fun F' => ∑ i ∈ S, a i * Φ i F') ks F
      = ∑ i ∈ S, a i * explore lam (Φ i) ks F := by
  intro ks
  induction ks with
  | nil => intro F; simp only [explore]
  | cons k ks ih =>
    intro F
    simp only [explore]
    split_ifs
    · simp only [ih, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring
    · exact ih F

lemma addNode_of_ne (F : Forest h) (k : ℕ) (c : Draw h) (j : ℕ) (hj : j ≠ k) :
    addNode F k c j = F j := by
  unfold addNode
  exact Function.update_of_ne hj _ _

/-- `explore` reads `Φ` only at forests which agree with the start outside the processed
vertices. -/
lemma explore_congr (lam : ℝ) (Φ Φ' : Forest h → MvPolynomial (Fin 3) ℝ) :
    ∀ (ks : List ℕ) (F : Forest h), (∀ F', (∀ j ∉ ks, F' j = F j) → Φ F' = Φ' F') →
      explore lam Φ ks F = explore lam Φ' ks F := by
  intro ks
  induction ks with
  | nil =>
    intro F H
    simpa only [explore] using H F fun _ _ => rfl
  | cons k ks ih =>
    intro F H
    simp only [explore]
    split_ifs
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [ih (addNode F k c) fun F' hF' => H F' fun j hj => ?_]
      rw [List.mem_cons, not_or] at hj
      rw [hF' j hj.2, addNode_of_ne F k c j hj.1]
    · exact ih F fun F' hF' => H F' fun j hj => hF' j fun hm => hj (List.mem_cons_of_mem _ hm)

lemma explore_zero (lam : ℝ) : ∀ (ks : List ℕ) (F : Forest h),
    explore lam (fun _ => 0) ks F = 0 := by
  intro ks
  induction ks with
  | nil => intro F; simp only [explore]
  | cons k ks ih =>
    intro F
    simp only [explore, ih, mul_zero, Finset.sum_const_zero, ite_self]

/-! ### The weights of a draw sum to one -/

lemma sum_stepWeight (l : ℕ) (hl : l < 2 ^ (h + 1)) : ∑ e : Step h, stepWeight l e = 1 := by
  rw [Fintype.sum_prod_type]
  have key : ∀ i : Fin (2 ^ (h + 1)), ∑ b : Bool, stepWeight (h := h) l (i, b)
      = (if i.val < l then 2 * MvPolynomial.X 2 else 0)
        + (if i = ⟨l, hl⟩ then 1 - MvPolynomial.C (2 * l : ℝ) * MvPolynomial.X 2 else 0) := by
    intro i
    rw [Fintype.sum_bool]
    unfold stepWeight
    by_cases h1 : i.val < l
    · have h2 : i ≠ ⟨l, hl⟩ := fun H => by
        have := congrArg Fin.val H
        simp only at this
        omega
      simp only [h1, h2, ite_true, ite_false]
      ring
    · by_cases h2 : i.val = l
      · have h3 : i = ⟨l, hl⟩ := Fin.ext h2
        subst h3
        simp
      · have h3 : i ≠ ⟨l, hl⟩ := fun H => h2 (congrArg Fin.val H)
        simp [h1, h2, h3]
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
    ite_eq_left (Finset.mem_univ _), Fin.card_filter_val_lt, min_eq_right hl.le, nsmul_eq_mul,
    map_mul, map_ofNat, map_natCast]
  ring

lemma sum_drawWeight (lam : ℝ) (l : ℕ) (hl : l < 2 ^ (h + 1)) :
    ∑ c : Draw h, drawWeight lam l c = 1 := by
  rw [Fintype.sum_prod_type]
  have key : ∀ e : Step h, ∑ b : Bool × Bool × Bool × Bool, drawWeight lam l (e, b)
      = stepWeight l e := by
    intro e
    simp only [drawWeight, bitWeight, Fintype.sum_prod_type, Fintype.sum_bool, ite_true,
      Bool.false_eq_true, ite_false]
    ring
  rw [Finset.sum_congr rfl fun e _ => key e]
  exact sum_stepWeight l hl

lemma explore_one (lam : ℝ) : ∀ (ks : List ℕ) (F : Forest h) (B : ℕ),
    (∀ j n, F j = some n → n.step.1.val < B) → B + ks.length ≤ 2 ^ (h + 1) →
      explore lam (fun _ => 1) ks F = 1 := by
  intro ks
  induction ks with
  | nil => intro F B _ _; simp only [explore]
  | cons k ks ih =>
    intro F B hF hB
    rw [List.length_cons] at hB
    simp only [explore]
    split_ifs
    swap
    · exact ih F B hF (by omega)
    have hl : axesBefore F k ≤ B := by
      unfold axesBefore
      refine Finset.sup_le fun j _ => ?_
      split_ifs
      · exact Nat.zero_le _
      cases hj : F j with
      | none => exact Nat.zero_le _
      | some n => exact hF j n hj
    have hl' : axesBefore F k < 2 ^ (h + 1) := by omega
    conv_rhs => rw [← sum_drawWeight (h := h) lam _ hl']
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : c.1.1.val ≤ axesBefore F k
    · rw [ih (addNode F k c) (B + 1) (fun j n hj => ?_) (by omega), mul_one]
      by_cases hjk : j = k
      · subst hjk
        unfold addNode at hj
        rw [Function.update_self] at hj
        rw [← Option.some.inj hj]
        change c.1.1.val < B + 1
        omega
      · rw [addNode_of_ne F k c j hjk] at hj
        exact Nat.lt_succ_of_lt (hF j n hj)
    · have h0 : stepWeight (axesBefore F k) c.1 = 0 := by
        unfold stepWeight
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      simp only [drawWeight, h0, zero_mul]

lemma drawWeight_nonneg (hhd : 2 ^ (h + 1) ≤ d) {lam r p : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (l : ℕ) (c : Draw h) :
    0 ≤ ev (drawWeight lam l c) r p (tauOf d) := by
  have hs := sOf_mem_Icc hlam
  have h1 := ev_stepWeight_nonneg hhd l c.1 r p
  have h2 := ev_bitWeight_nonneg (MvPolynomial.C (sOf lam)) c.2.1 r p (tauOf d)
    (by simpa [ev] using hs.1) (by simpa [ev] using hs.2)
  have h3 := ev_bitWeight_nonneg (MvPolynomial.X 0) c.2.2.1 r p (tauOf d)
    (by simpa [ev] using hr.1) (by simpa [ev] using hr.2)
  have h4 := fun b => ev_bitWeight_nonneg (MvPolynomial.X 1) b r p (tauOf d)
    (by simpa [ev] using hp.1) (by simpa [ev] using hp.2)
  have h5 := h4 c.2.2.2.1
  have h6 := h4 c.2.2.2.2
  unfold drawWeight
  unfold ev at h1 h2 h3 h5 h6 ⊢
  simp only [map_mul]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h5) h6

/-! ### The offspring weights -/

/-- The vertices of the new generation. -/
abbrev newIx (h : ℕ) : List ℕ := List.range' (2 ^ h - 1) (2 ^ h)

lemma mem_newIx (j : ℕ) : j ∈ newIx h ↔ 2 ^ h - 1 ≤ j ∧ j < 2 ^ (h + 1) - 1 := by
  have h1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have h2 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
  rw [newIx, List.mem_range'_1]
  omega

lemma ofState_axes (t : State h) (j : ℕ) (n : Node h) (hj : ofState t.1 j = some n) :
    n.step.1.val < 2 ^ h := by
  unfold ofState at hj
  split_ifs at hj with hjn
  exact t.2.2 ⟨j, hjn⟩ n hj

lemma isOff_offAt (hhd : 2 ^ (h + 1) ≤ d) {lam r p : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsOff (offAt lam h r p (tauOf d)) := by
  have h2 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
  constructor
  · intro t c
    refine ev_explore_nonneg (fun l c => drawWeight_nonneg hhd hlam hr hp l c) _ (fun F => ?_) _ _
    split_ifs <;> simp [ev]
  · intro t
    have key : ∑ c : Option (State h) × Option (State h),
        explore lam (fun F => if (childSt F 0, childSt F 1) = c then 1 else 0) (newIx h)
          (ofState t.1) = 1 := by
      have := explore_sum lam (Finset.univ : Finset (Option (State h) × Option (State h)))
        (fun _ => 1) (fun c F => if (childSt F 0, childSt F 1) = c then 1 else 0) (newIx h)
        (ofState t.1)
      simp only [one_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
      rw [← this]
      refine explore_one lam _ _ (2 ^ h) (ofState_axes t) ?_
      rw [newIx, List.length_range']
      omega
    have := congrArg (fun P => ev P r p (tauOf d)) key
    unfold offAt
    simpa [ev, map_sum] using this

lemma childSt_eq_some (F : Forest h) (w : ℕ) (t : State h) :
    childSt F w = some t ↔ (F (w + 1)).isSome = true ∧ canon F (subIx w) = t.1 := by
  unfold childSt
  split_ifs with h1 h2
  · simp only [Option.some.injEq, h1, true_and, Subtype.ext_iff]
  · refine iff_of_false (by simp) fun H => h2 (H.2 ▸ t.2)
  · simp [h1]

lemma matAt_eq (lam r p τ : ℝ) (t t' : State h) :
    matAt lam h r p τ t t' = ∑ c, offAt lam h r p τ t c *
      ((if c.1 = some t' then 1 else 0) + (if c.2 = some t' then 1 else 0)) := by
  set k : Option (State h) × Option (State h) → MvPolynomial (Fin 3) ℝ := fun c =>
    (if c.1 = some t' then 1 else 0) + (if c.2 = some t' then 1 else 0) with hk
  have key : stateMat lam h t t' = ∑ c, k c *
      explore lam (fun F => if (childSt F 0, childSt F 1) = c then 1 else 0) (newIx h)
        (ofState t.1) := by
    rw [← explore_sum]
    unfold stateMat
    refine explore_congr lam _ _ _ _ fun F _ => ?_
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hk,
      Fin.sum_univ_two, childSt_eq_some, Fin.val_zero, Fin.val_one]
  unfold matAt
  rw [Matrix.map_apply, key]
  unfold offAt ev
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul, mul_comm]
  congr 1
  simp only [hk, map_add, apply_ite (MvPolynomial.eval ![r, p, τ]), map_one, map_zero]

/-! ### The pattern of a vertex -/

/-- A pattern depends on finitely many marks. -/
lemma vraw_agree (m : ℕ) (seed : Bool) (ω ω' : Marks d) (v K : ℕ)
    (hK : ∀ j < 2 ^ m - 1, 2 * (j + v * 2 ^ gen j) + 2 ≤ K) (hω : ∀ j ≤ K, ω j = ω' j) :
    vraw m seed h ω v = vraw m seed h ω' v := by
  funext j
  by_cases hj : j < 2 ^ m - 1
  · exact vraw_agree_lt m seed h ω ω' v K j (hK j hj) hω
  · rw [VStep.vraw_of_not seed h ω m v j fun H => hj H.1,
      VStep.vraw_of_not seed h ω' m v j fun H => hj H.1]

/-! ### The new layer of the pattern -/

/-- The forest below the last generation. -/
def trunc (G : Forest h) : Forest h := fun j => if j < 2 ^ h - 1 then G j else none

lemma trunc_vraw (seed : Bool) (ω : Marks d) (v : ℕ) :
    trunc (vraw (h + 1) seed h ω v) = vraw h seed h ω v := by
  funext j
  unfold trunc
  split_ifs with hj
  · have h2 : 2 ^ h ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ h)
    have hj' : j < 2 ^ (h + 1) - 1 := by omega
    unfold vraw
    simp only [hj, hj']
  · rw [VStep.vraw_of_not seed h ω h v j fun H => hj H.1]

/-- A forest with vertices only in the first `h + 1` generations. -/
def ext (s : Fin (2 ^ (h + 1) - 1) → Option (Node h)) : Forest h :=
  fun j => if hj : j < 2 ^ (h + 1) - 1 then s ⟨j, hj⟩ else none

/-- The patterns of depth `h + 1` which extend the state. -/
noncomputable def exts (o : Option (State h)) : Finset (Forest h) :=
  o.elim {fun _ => none} fun t =>
    (Finset.univ.image ext).filter fun G => trunc G = ofState t.1

lemma mem_exts (t : State h) (G : Forest h) :
    G ∈ exts (some t) ↔ (∀ j, ¬ j < 2 ^ (h + 1) - 1 → G j = none) ∧ trunc G = ofState t.1 := by
  simp only [exts, Option.elim_some, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and]
  refine and_congr_left fun _ => ⟨?_, fun H => ?_⟩
  · rintro ⟨s, rfl⟩ j hj
    unfold ext
    rw [dite_eq_right hj]
  · refine ⟨fun j => G j.val, funext fun j => ?_⟩
    unfold ext
    split_ifs with hj
    · rfl
    · exact (H j hj).symm

/-- The weight of the pattern `G` above the state. -/
noncomputable def wt (lam r p τ : ℝ) (o : Option (State h)) (G : Forest h) : ℝ :=
  o.elim 1 fun t => newWeight lam h r p τ (ofState t.1) G

/-- The offspring weight, also for a vertex which does not exist. -/
noncomputable def q (lam r p τ : ℝ) (o : Option (State h))
    (c : Option (State h) × Option (State h)) : ℝ :=
  o.elim (if c = (none, none) then 1 else 0) fun t => offAt lam h r p τ t c

lemma childSt_empty (w : ℕ) : childSt (h := h) (fun _ => none) w = none := by
  unfold childSt
  simp

lemma trunc_bound : 2 ^ h - 1 ≤ 2 ^ (h + 1) - 1 :=
  Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.le_succ h)) 1

lemma newWeight_zero (lam r p τ : ℝ) (F G : Forest h) (j : ℕ) (hj : j ∉ newIx h)
    (hne : G j ≠ F j) : newWeight lam h r p τ F G = 0 := by
  unfold newWeight
  rw [explore_congr lam _ (fun _ => 0) (newIx h) F fun F' hF' => ?_, explore_zero]
  · simp [ev]
  · exact ite_eq_right fun H => hne (by rw [← H]; exact hF' j hj)

lemma q_eq (lam r p τ : ℝ) (o : Option (State h)) (c : Option (State h) × Option (State h)) :
    q lam r p τ o c
      = ∑ G ∈ exts o, if (childSt G 0, childSt G 1) = c then wt lam r p τ o G else 0 := by
  cases o with
  | none =>
    simp only [q, wt, exts, Option.elim_none, Finset.sum_singleton, childSt_empty]
    exact if_congr eq_comm rfl rfl
  | some t =>
    have key : explore lam (fun F => if (childSt F 0, childSt F 1) = c then 1 else 0) (newIx h)
          (ofState t.1)
        = ∑ G ∈ exts (some t), (if (childSt G 0, childSt G 1) = c then 1 else 0) *
            explore lam (fun F => if F = G then 1 else 0) (newIx h) (ofState t.1) := by
      rw [← explore_sum]
      refine explore_congr lam _ _ _ _ fun F hF => ?_
      have hmem : F ∈ exts (some t) := by
        rw [mem_exts]
        have hb := trunc_bound (h := h)
        constructor
        · intro j hj
          rw [hF j fun H => hj ((mem_newIx j).1 H).2]
          unfold ofState
          rw [dite_eq_right (by omega)]
        · funext j
          unfold trunc
          split_ifs with hj
          · exact hF j fun H => by have := (mem_newIx j).1 H; omega
          · unfold ofState
            rw [dite_eq_right hj]
      rw [Finset.sum_eq_single_of_mem F hmem fun G _ hG => by
        rw [ite_eq_right (Ne.symm hG), mul_zero], ite_eq_left rfl, mul_one]
    change offAt lam h r p τ t c = _
    unfold offAt ev
    change MvPolynomial.eval ![r, p, τ] (explore lam
      (fun F => if (childSt F 0, childSt F 1) = c then 1 else 0) (newIx h) (ofState t.1)) = _
    rw [key, map_sum]
    refine Finset.sum_congr rfl fun G _ => ?_
    rw [map_mul]
    unfold wt newWeight ev
    simp only [Option.elim_some, apply_ite (MvPolynomial.eval ![r, p, τ]), map_one, map_zero,
      ite_mul, one_mul, zero_mul]

/-! ### The states on the first generations -/

/-- The states of the two children prescribed by `g`. -/
def pair (g : ℕ → Option (State h)) (v : ℕ) : Option (State h) × Option (State h) :=
  (g (2 * v + 1), g (2 * v + 2))

/-- The event that the generations up to `n` carry the states `g`. -/
def E (seed : Bool) (h : ℕ) (n : ℕ) (g : ℕ → Option (State h)) : Set (Marks d) :=
  {ω | ∀ k < 2 ^ (n + 1) - 1, vstate seed h ω k = g k}

lemma measurableSet_states (seed : Bool) (g : ℕ → Option (State h)) (N : ℕ) :
    MeasurableSet {ω : Marks d | ∀ k < N, vstate seed h ω k = g k} := by
  rw [show {ω : Marks d | ∀ k < N, vstate seed h ω k = g k}
      = ⋂ k ∈ Finset.range N, (fun ω => vstate seed h ω k) ⁻¹' {g k} by
    ext ω; simp]
  exact Finset.measurableSet_biInter _ fun k _ =>
    BranchLaplace.measurable_vstate seed h d k (MeasurableSet.of_discrete)

lemma measurableSet_pattern (seed : Bool) (n : ℕ) (f : ℕ → Forest h) :
    MeasurableSet {ω : Marks d | ∀ v ∈ genSet n, Alive seed h ω v →
      vraw (h + 1) seed h ω v = f v} := by
  set K := (genSet n).sup fun v =>
    (Finset.range (2 ^ (h + 1) - 1)).sup fun j => 2 * (j + v * 2 ^ gen j) + 2 with hK
  refine measurableSet_setOfPred.2 (BranchLaplace.measurable_of_agree _ K fun ω ω' hω => ?_)
  refine propext (forall₂_congr fun v hv => ?_)
  have hb : ∀ j < 2 ^ (h + 1) - 1, 2 * (j + v * 2 ^ gen j) + 2 ≤ K := fun j hj =>
    le_trans (Finset.le_sup (f := fun j => 2 * (j + v * 2 ^ gen j) + 2) (Finset.mem_range.2 hj))
      (Finset.le_sup (f := fun v => (Finset.range (2 ^ (h + 1) - 1)).sup
        fun j => 2 * (j + v * 2 ^ gen j) + 2) hv)
  have h0 : 0 < 2 ^ (h + 1) - 1 := by
    have := Nat.one_lt_two_pow (Nat.succ_ne_zero h)
    omega
  have hvK : v ≤ K := by
    have := hb 0 h0
    have e : 0 + v * 2 ^ gen 0 = v := VStep.sub_zero v
    omega
  have hAl : Alive seed h ω v = Alive seed h ω' v := by
    unfold Alive
    rw [(BranchLaplace.agree_pos_data seed h ω ω' v fun i hi => hω i (hi.trans hvK)).2]
  rw [hAl, vraw_agree (h + 1) seed ω ω' v K hb hω]

lemma states_agree (seed : Bool) (hh : 1 ≤ h) (n : ℕ) (ω ω' : Marks d)
    (hω : ∀ k < 2 ^ (n + h) - 1, ω k = ω' k) (k : ℕ) (hk : k < 2 ^ n - 1) :
    vstate seed h ω k = vstate seed h ω' k := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hk
    · exact hn
  set K := 2 ^ (n + h) - 2 with hKdef
  have hN : 4 ≤ 2 ^ (n + h) := by
    calc (4 : ℕ) = 2 ^ 2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
  have hK : ∀ j ≤ K, ω j = ω' j := fun j hj => hω j (by omega)
  have hb : ∀ j < 2 ^ h - 1, 2 * (j + k * 2 ^ gen j) + 2 ≤ K := by
    intro j hj
    have h1 : gen j < h := by
      unfold gen
      rw [Nat.log2_eq_log_two]
      exact Nat.log_lt_of_lt_pow (by omega) (by omega)
    have h2 : 2 ^ gen j ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right two_pos (by omega)
    have h3 : j + 1 < 2 ^ (gen j + 1) := by
      unfold gen
      rw [Nat.log2_eq_log_two]
      exact Nat.lt_pow_succ_log_self one_lt_two _
    have h4 : j + 2 ≤ 2 * 2 ^ (h - 1) := by
      have : 2 * 2 ^ (h - 1) = 2 ^ h := by
        rw [← pow_succ', Nat.sub_add_cancel hh]
      omega
    have h5 : (k + 2) * 2 ^ (h - 1) ≤ 2 ^ n * 2 ^ (h - 1) := Nat.mul_le_mul_right _ (by omega)
    have h6 : 2 ^ (n + h) = 2 * (2 ^ n * 2 ^ (h - 1)) := by
      rw [← pow_add, ← pow_succ']
      congr 1
      omega
    have h7 := Nat.mul_le_mul_left k h2
    rw [add_mul] at h5
    omega
  have hraw := vraw_agree (h := h) h seed ω ω' k K hb hK
  have hkK : k ≤ K := by
    have h1 : 2 ^ n ≤ 2 ^ (n + h) := Nat.pow_le_pow_right two_pos (by omega)
    have h2 : 2 ^ (n + h) = 2 ^ n * 2 ^ h := pow_add _ _ _
    have h3 : 2 ≤ 2 ^ h := by
      calc (2 : ℕ) = 2 ^ 1 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right two_pos hh
    have h4 := Nat.mul_le_mul_left (2 ^ n) h3
    omega
  have hAl : Alive seed h ω k = Alive seed h ω' k := by
    unfold Alive
    rw [(BranchLaplace.agree_pos_data seed h ω ω' k fun i hi => hK i (hi.trans hkK)).2]
  unfold vstate
  simp only [hraw, hAl]

section
variable (seed : Bool) (hh : 1 ≤ h) (hd : 2 ^ (h + 1) ≤ d)
include hh hd

lemma isSome_iff (ω : Marks d) (v : ℕ) :
    (vstate seed h ω v).isSome = true ↔ Alive seed h ω v :=
  (VStepStmt_holds d seed h ω v hh hd).1

lemma vstate_dead (ω : Marks d) (v : ℕ) (hv : ¬ Alive seed h ω v) : vstate seed h ω v = none := by
  rw [← Option.not_isSome_iff_eq_none]
  exact fun H => hv ((isSome_iff seed hh hd ω v).1 H)

/-- An existing vertex has the state `t` iff its pattern of depth `h` is that of `t`. -/
lemma vstate_eq_iff (ω : Marks d) (v : ℕ) (ha : Alive seed h ω v) (t : State h) :
    vstate seed h ω v = some t ↔ vraw h seed h ω v = ofState t.1 := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 ((isSome_iff seed hh hd ω v).2 ha)
  have hval : s.1 = fun j : Fin (2 ^ h - 1) => vraw h seed h ω v j.val := by
    have ht := hs
    unfold vstate at ht
    dsimp only at ht
    rw [ite_eq_left ha] at ht
    split_ifs at ht
    exact (congrArg Subtype.val (Option.some.inj ht)).symm
  have hraw : vraw h seed h ω v = ofState s.1 := by
    funext j
    unfold ofState
    split_ifs with hj
    · rw [hval]
    · rw [VStep.vraw_of_not seed h ω h v j fun H => hj H.1]
  rw [hs, Option.some.injEq, hraw]
  refine ⟨fun H => by rw [H], fun H => Subtype.ext (funext fun j => ?_)⟩
  have := congrFun H j.val
  unfold ofState at this
  rwa [dite_eq_left j.isLt, dite_eq_left j.isLt] at this

end

/-! ### One more generation on the model side -/

lemma mem_genSet (n v : ℕ) : v ∈ genSet n ↔ 2 ^ n - 1 ≤ v ∧ v < 2 ^ (n + 1) - 1 := by
  simp [genSet]

lemma E_succ (hV : VLawStmt) (lam : ℝ) (hlam : 0 < lam) (hh : 1 ≤ h) (hd : 2 ^ (h + 1) ≤ d)
    (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (seed : Bool)
    (n : ℕ) (g : ℕ → Option (State h)) :
    (marksLaw d lam r p).real (E seed h (n + 1) g)
      = (marksLaw d lam r p).real (E seed h n g)
        * ∏ v ∈ genSet n, q lam r p (tauOf d) (g v) (pair g v) := by
  set μ := marksLaw d lam r p with hμ
  have : IsProbabilityMeasure μ := by rw [hμ]; unfold marksLaw; infer_instance
  have h2n : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' _ _
  have h2n' : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := pow_succ' _ _
  have h1n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  set A : Set (Marks d) := {ω | ∀ k < 2 ^ n - 1, vstate seed h ω k = g k} ∩
    {ω | ∀ v ∈ genSet n, (Alive seed h ω v ↔ (g v).isSome = true)} with hAdef
  have hAm : MeasurableSet A := by
    refine (measurableSet_states seed g _).inter ?_
    rw [show {ω : Marks d | ∀ v ∈ genSet n, (Alive seed h ω v ↔ (g v).isSome = true)}
        = ⋂ v ∈ genSet n, (fun ω => vstate seed h ω v) ⁻¹' {o | o.isSome = (g v).isSome} by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
      refine forall₂_congr fun v _ => ?_
      rw [← isSome_iff seed hh hd ω v]
      exact Bool.coe_iff_coe]
    exact Finset.measurableSet_biInter _ fun v _ =>
      BranchLaplace.measurable_vstate seed h d v (MeasurableSet.of_discrete)
  have hAdep : ∀ ω ω' : Marks d, (∀ k < 2 ^ (n + h) - 1, ω k = ω' k) → (ω ∈ A ↔ ω' ∈ A) := by
    intro ω ω' hω
    refine and_congr (forall₂_congr fun k hk => ?_) (forall₂_congr fun v hv => ?_)
    · rw [states_agree seed hh n ω ω' hω k hk]
    · rw [mem_genSet] at hv
      have hle : 2 ^ (n + 1) ≤ 2 ^ (n + h) := Nat.pow_le_pow_right two_pos (by omega)
      have : Alive seed h ω v = Alive seed h ω' v := by
        unfold Alive
        rw [(BranchLaplace.agree_pos_data seed h ω ω' v fun i hi => hω i (by omega)).2]
      rw [this]
  set ext' : (genSet n → Forest h) → ℕ → Forest h := fun φ v =>
    if hv : v ∈ genSet n then φ ⟨v, hv⟩ else fun _ => none with hext
  have hext' : ∀ (φ : genSet n → Forest h) (v : ℕ) (hv : v ∈ genSet n),
      ext' φ v = φ ⟨v, hv⟩ := fun φ v hv => dite_eq_left hv
  set T := (Fintype.piFinset fun v : genSet n => exts (g v.val)).filter fun φ =>
    ∀ v : genSet n, (childSt (φ v) 0, childSt (φ v) 1) = pair g v.val with hT
  set D : (genSet n → Forest h) → Set (Marks d) := fun φ =>
    E seed h n g ∩ {ω | ∀ v ∈ genSet n, Alive seed h ω v →
      vraw (h + 1) seed h ω v = ext' φ v} with hD
  have hEm : MeasurableSet (E (d := d) seed h n g) := measurableSet_states seed g _
  have hDm : ∀ φ, MeasurableSet (D φ) := fun φ => hEm.inter (measurableSet_pattern seed n _)
  have hEv : ∀ ω ∈ E (d := d) seed h n g, ∀ v ∈ genSet n, vstate seed h ω v = g v :=
    fun ω hω v hv => hω v ((mem_genSet n v).1 hv).2
  have halive : ∀ ω ∈ E (d := d) seed h n g, ∀ v ∈ genSet n, ∀ t, g v = some t →
      Alive seed h ω v := by
    intro ω hω v hv t ht
    rw [← isSome_iff seed hh hd ω v, hEv ω hω v hv, ht]
    rfl
  -- the event as a disjoint union over the patterns of the next depth
  have hunion : E (d := d) seed h (n + 1) g = ⋃ φ ∈ T, D φ := by
    ext ω
    simp only [Set.mem_iUnion]
    constructor
    · intro hω
      have hωn : ω ∈ E (d := d) seed h n g := fun k hk => hω k (by omega)
      set φ : genSet n → Forest h := fun v =>
        if Alive seed h ω v.val then vraw (h + 1) seed h ω v.val else fun _ => none with hφ
      refine ⟨φ, ?_, hωn, fun v hv ha => ?_⟩
      swap
      · rw [hext' φ v hv]
        exact (ite_eq_left ha).symm
      rw [hT, Finset.mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨v, hv⟩
        have hs := hEv ω hωn v hv
        dsimp only [φ]
        cases ht : g v with
        | none =>
          rw [ht] at hs
          have ha : ¬ Alive seed h ω v := fun ha => by
            rw [← isSome_iff seed hh hd ω v, hs] at ha
            simp at ha
          rw [ite_eq_right ha]
          exact Finset.mem_singleton_self _
        | some t =>
          have ha := halive ω hωn v hv t ht
          rw [ite_eq_left ha, mem_exts]
          refine ⟨fun j hj => VStep.vraw_of_not seed h ω (h + 1) v j fun H => hj H.1, ?_⟩
          rw [trunc_vraw]
          exact (vstate_eq_iff seed hh hd ω v ha t).1 (hs.trans ht)
      · rintro ⟨v, hv⟩
        have hv' := (mem_genSet n v).1 hv
        have h1 : vstate seed h ω (2 * v + 1) = g (2 * v + 1) := hω _ (by omega)
        have h2 : vstate seed h ω (2 * v + 2) = g (2 * v + 2) := hω _ (by omega)
        dsimp only [φ, pair]
        by_cases ha : Alive seed h ω v
        · have H := (VStepStmt_holds d seed h ω v hh hd).2 ha
          have H0 := H 0
          have H1 := H 1
          simp only [Fin.val_zero, Fin.val_one, add_zero] at H0 H1
          rw [ite_eq_left ha, H0, H1, h1, show 2 * v + 1 + 1 = 2 * v + 2 by ring, h2]
        · have hdead : ∀ c, c = 2 * v + 1 ∨ c = 2 * v + 2 → vstate seed h ω c = none := by
            intro c hc
            refine vstate_dead seed hh hd ω c fun H => ha ?_
            have := VStep.alive_parent seed h ω c (by omega) H
            rwa [show parent c = v by unfold parent; omega] at this
          rw [ite_eq_right ha, childSt_empty, childSt_empty, ← h1, ← h2,
            hdead _ (Or.inl rfl), hdead _ (Or.inr rfl)]
    · rintro ⟨φ, hφT, hωn, hpat⟩ k hk
      rw [hT, Finset.mem_filter, Fintype.mem_piFinset] at hφT
      by_cases hk' : k < 2 ^ (n + 1) - 1
      · exact hωn k hk'
      obtain ⟨v, w, hw, rfl⟩ : ∃ v w, w < 2 ∧ k = 2 * v + 1 + w :=
        ⟨(k - 1) / 2, (k - 1) % 2, Nat.mod_lt _ two_pos, by omega⟩
      have hv : v ∈ genSet n := (mem_genSet n v).2 (by omega)
      have hc := hφT.2 ⟨v, hv⟩
      simp only [pair, Prod.mk.injEq] at hc
      have hg : childSt (φ ⟨v, hv⟩) w = g (2 * v + 1 + w) := by
        interval_cases w
        · exact hc.1
        · exact hc.2
      by_cases ha : Alive seed h ω v
      · have H := (VStepStmt_holds d seed h ω v hh hd).2 ha ⟨w, hw⟩
        rw [← hg, ← hext' φ v hv, ← hpat v hv ha]
        exact H.symm
      · have hs := hEv ω hωn v hv
        rw [vstate_dead seed hh hd ω v ha] at hs
        have hm := hφT.1 ⟨v, hv⟩
        rw [← hs] at hm
        have hm' : φ ⟨v, hv⟩ = fun _ => none := Finset.mem_singleton.1 hm
        rw [← hg, hm', childSt_empty]
        refine vstate_dead seed hh hd ω _ fun H => ha ?_
        have := VStep.alive_parent seed h ω _ (by omega) H
        rwa [show parent (2 * v + 1 + w) = v by unfold parent; omega] at this
  have hdisj : (T : Set (genSet n → Forest h)).PairwiseDisjoint D := by
    intro φ hφ ψ hψ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    refine hne (funext fun v => ?_)
    rw [hT, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hφ hψ
    have a := hφ.1 v
    have b := hψ.1 v
    cases ht : g v.val with
    | none =>
      rw [ht] at a b
      exact (Finset.mem_singleton.1 a).trans (Finset.mem_singleton.1 b).symm
    | some t =>
      have ha := halive ω h1.1 v.val v.2 t ht
      have e1 := h1.2 v.val v.2 ha
      have e2 := h2.2 v.val v.2 ha
      rw [hext' φ v.val v.2] at e1
      rw [hext' ψ v.val v.2] at e2
      exact e1.symm.trans e2
  have hDval : ∀ φ ∈ T, μ.real (D φ)
      = μ.real (E seed h n g) * ∏ v : genSet n, wt lam r p (tauOf d) (g v.val) (φ v) := by
    intro φ hφ
    rw [hT, Finset.mem_filter, Fintype.mem_piFinset] at hφ
    have hDA : D φ = A ∩ {ω | ∀ v ∈ genSet n, Alive seed h ω v →
        vraw (h + 1) seed h ω v = ext' φ v} := by
      ext ω
      constructor
      · rintro ⟨hω, hpat⟩
        refine ⟨⟨fun k hk => hω k (by omega), fun v hv => ?_⟩, hpat⟩
        rw [← isSome_iff seed hh hd ω v, hEv ω hω v hv]
      · rintro ⟨⟨hlow, hal⟩, hpat⟩
        refine ⟨fun k hk => ?_, hpat⟩
        by_cases hk' : k < 2 ^ n - 1
        · exact hlow k hk'
        have hkg : k ∈ genSet n := (mem_genSet n k).2 (by omega)
        have hm := hφ.1 ⟨k, hkg⟩
        dsimp only at hm
        cases ht : g k with
        | none =>
          refine vstate_dead seed hh hd ω k fun ha => ?_
          have := (hal k hkg).1 ha
          rw [ht] at this
          simp at this
        | some t =>
          have ha : Alive seed h ω k := (hal k hkg).2 (by rw [ht]; rfl)
          rw [vstate_eq_iff seed hh hd ω k ha t, ← trunc_vraw, hpat k hkg ha, hext' φ k hkg]
          rw [ht, mem_exts] at hm
          exact hm.2
    rw [hDA, hμ, hV lam hlam h hh d hd r hr p hp seed n A hAm hAdep (ext' φ), ← hμ]
    set C := ∏ v : genSet n, wt lam r p (tauOf d) (g v.val) (φ v) with hC
    have hint : Set.EqOn
        (fun ω => ∏ v ∈ genSet n, if Alive seed h ω v then
          newWeight lam h r p (tauOf d) (vraw h seed h ω v) (ext' φ v) else 1)
        ((E seed h n g).indicator fun _ => C) A := by
      intro ω hω
      have hterm : ∀ v : genSet n, (if Alive seed h ω v.val then
            newWeight lam h r p (tauOf d) (vraw h seed h ω v.val) (ext' φ v.val) else 1)
          = if vstate seed h ω v.val = g v.val then wt lam r p (tauOf d) (g v.val) (φ v)
            else 0 := by
        rintro ⟨v, hv⟩
        have hm := hφ.1 ⟨v, hv⟩
        have hal := hω.2 v hv
        dsimp only at hm ⊢
        rw [hext' φ v hv]
        cases ht : g v with
        | none =>
          rw [ht] at hal
          have ha : ¬ Alive seed h ω v := fun ha => by simpa using hal.1 ha
          rw [ite_eq_right ha, ite_eq_left (vstate_dead seed hh hd ω v ha)]
          rfl
        | some t =>
          rw [ht] at hal hm
          have ha : Alive seed h ω v := hal.2 rfl
          rw [ite_eq_left ha]
          rw [mem_exts] at hm
          by_cases he : vstate seed h ω v = some t
          · rw [ite_eq_left he, (vstate_eq_iff seed hh hd ω v ha t).1 he]
            rfl
          · rw [ite_eq_right he]
            rw [vstate_eq_iff seed hh hd ω v ha t] at he
            obtain ⟨j, hj⟩ := Function.ne_iff.1 he
            have hjlt : j < 2 ^ h - 1 := by
              by_contra H
              refine hj ?_
              rw [VStep.vraw_of_not seed h ω h v j fun K => H K.1]
              unfold ofState
              rw [dite_eq_right H]
            refine newWeight_zero _ _ _ _ _ _ j (fun H => ?_) ?_
            · have := (mem_newIx j).1 H
              omega
            · have := congrFun hm.2 j
              unfold trunc at this
              rw [ite_eq_left hjlt] at this
              rw [this]
              exact Ne.symm hj
      dsimp only
      rw [← Finset.prod_coe_sort (genSet n), Finset.prod_congr rfl fun v _ => hterm v,
        Finset.prod_ite_zero]
      by_cases he : ω ∈ E (d := d) seed h n g
      · rw [Set.indicator_of_mem he, ite_eq_left (show ∀ v ∈ (Finset.univ : Finset (genSet n)),
            vstate seed h ω v.val = g v.val from fun v _ => hEv ω he v.val v.2)]
      · rw [Set.indicator_of_notMem he, ite_eq_right]
        intro H
        refine he fun k hk => ?_
        by_cases hk' : k < 2 ^ n - 1
        · exact hω.1 k hk'
        exact H ⟨k, (mem_genSet n k).2 (by omega)⟩ (Finset.mem_univ _)
    rw [setIntegral_congr_fun hAm hint, setIntegral_indicator hEm, setIntegral_const,
      smul_eq_mul]
    congr 2
    refine Set.inter_eq_right.2 fun ω hω => ⟨fun k hk => hω k (by omega), fun v hv => ?_⟩
    rw [← isSome_iff seed hh hd ω v, hEv ω hω v hv]
  rw [hunion, measureReal_biUnion_finset hdisj fun φ _ => hDm φ, Finset.sum_congr rfl hDval,
    ← Finset.mul_sum]
  congr 1
  rw [← Finset.prod_coe_sort (genSet n),
    Finset.prod_congr rfl fun (v : genSet n) _ => q_eq lam r p (tauOf d) (g v.val) (pair g v.val),
    Finset.prod_univ_sum, hT, Finset.sum_filter]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, forall_const]

/-! ### The two laws on the cylinders -/

lemma range_succ_gen (n : ℕ) :
    Finset.range (2 ^ (n + 1) - 1) = Finset.range (2 ^ n - 1) ∪ genSet n := by
  have h1 : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' _ _
  have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  ext v
  rw [Finset.mem_union, Finset.mem_range, Finset.mem_range, mem_genSet]
  omega

lemma E_val (hV : VLawStmt) (lam : ℝ) (hlam : 0 < lam) (hh : 1 ≤ h) (hd : 2 ^ (h + 1) ≤ d)
    (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (seed : Bool)
    (g : ℕ → Option (State h)) (n : ℕ) :
    (marksLaw d lam r p).real (E seed h n g)
      = (marksLaw d lam r p).real {ω | vstate seed h ω 0 = g 0}
        * ∏ v ∈ Finset.range (2 ^ n - 1), q lam r p (tauOf d) (g v) (pair g v) := by
  induction n with
  | zero =>
    have : E (d := d) seed h 0 g = {ω | vstate seed h ω 0 = g 0} := by
      ext ω
      refine ⟨fun H => H 0 (by norm_num), fun H k hk => ?_⟩
      obtain rfl : k = 0 := by omega
      exact H
    rw [this]
    simp
  | succ n ih =>
    rw [E_succ hV lam hlam hh hd r hr p hp seed n g, ih, range_succ_gen n,
      Finset.prod_union, mul_assoc]
    rw [Finset.disjoint_left]
    intro v hv hv'
    rw [Finset.mem_range] at hv
    rw [mem_genSet] at hv'
    omega

/-- The event that the generations up to `n` of the branching tree carry the states `g`. -/
def G (t : State h) (n : ℕ) (g : ℕ → Option (State h)) : Set (ℕ → State h → Off (State h)) :=
  {ξ | ∀ k < 2 ^ (n + 1) - 1, gwType t ξ k = g k}

lemma G_eq (t : State h) (n : ℕ) (g : ℕ → Option (State h)) :
    G t n g = {_ξ | g 0 = some t} ∩ Set.pi (Finset.range (2 ^ n - 1) : Set ℕ) (fun v =>
      {y : State h → Off (State h) |
        ((g v).bind fun s => (y s).1) = g (2 * v + 1) ∧
        ((g v).bind fun s => (y s).2) = g (2 * v + 2)}) := by
  have h1 : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' _ _
  have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have c0 : ∀ (ξ : ℕ → State h → Off (State h)) v,
      gwType t ξ (2 * v + 1) = (gwType t ξ v).bind fun s => (ξ v s).1 :=
    fun ξ v => TreeChain.gwType_child t ξ v 0 two_pos
  have c1 : ∀ (ξ : ℕ → State h → Off (State h)) v,
      gwType t ξ (2 * v + 2) = (gwType t ξ v).bind fun s => (ξ v s).2 :=
    fun ξ v => TreeChain.gwType_child t ξ v 1 one_lt_two
  have root : ∀ ξ : ℕ → State h → Off (State h), gwType t ξ 0 = some t := fun ξ => by
    simp only [gwType]
  ext ξ
  simp only [G, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
  constructor
  · intro H
    refine ⟨by rw [← H 0 (by omega), root], fun v hv => ?_⟩
    rw [← H v (by omega), ← H (2 * v + 1) (by omega), ← H (2 * v + 2) (by omega)]
    exact ⟨(c0 ξ v).symm, (c1 ξ v).symm⟩
  · rintro ⟨H0, H⟩ k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [root, H0]
      obtain ⟨v, w, hw, rfl⟩ : ∃ v w, w < 2 ∧ k = 2 * v + 1 + w :=
        ⟨(k - 1) / 2, (k - 1) % 2, Nat.mod_lt _ two_pos, by omega⟩
      have hv : v < 2 ^ n - 1 := by omega
      have e := ih v (by omega) (by omega)
      have Hv := H v hv
      interval_cases w
      · rw [add_zero, c0, e]
        exact Hv.1
      · rw [show 2 * v + 1 + 1 = 2 * v + 2 by ring, c1, e]
        exact Hv.2

lemma sum_smul_dirac_singleton {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (s : Finset α) (w : α → ℝ≥0∞) (c : α) (hc : c ∈ s) :
    (∑ x ∈ s, w x • Measure.dirac x) {c} = w c := by
  rw [Measure.coe_finsetSum, Finset.sum_apply,
    Finset.sum_eq_single_of_mem c hc fun x _ hx => ?_]
  · rw [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton c), smul_eq_mul,
      mul_one]
  · rw [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton c),
      Set.indicator_of_notMem (by simpa using hx), smul_zero]

lemma vLaw_val {off : State h → Option (State h) × Option (State h) → ℝ} (hoff : IsOff off)
    (o : Option (State h)) (c : Option (State h) × Option (State h)) :
    TreeChain.vLaw off {y | (o.bind fun s => (y s).1) = c.1 ∧ (o.bind fun s => (y s).2) = c.2}
      = ENNReal.ofReal (o.elim (if c = (none, none) then 1 else 0) fun t => off t c) := by
  have := TreeChain.isProbabilityMeasure_child hoff
  have : IsProbabilityMeasure (TreeChain.vLaw off) := by unfold TreeChain.vLaw; infer_instance
  cases o with
  | none =>
    simp only [Option.bind_none, Option.elim_none]
    by_cases hc : c = (none, none)
    · subst hc
      simp
    · have : ¬ (none = c.1 ∧ none = c.2) := fun H => hc (Prod.ext H.1.symm H.2.symm)
      simp [this, hc]
  | some t =>
    have e : {y : State h → Off (State h) |
          ((some t).bind fun s => (y s).1) = c.1 ∧ ((some t).bind fun s => (y s).2) = c.2}
        = (fun y : State h → Off (State h) => y t) ⁻¹' {c} := by
      ext y
      exact (Prod.ext_iff (x := y t) (y := c)).symm
    have h1 := (measurePreserving_eval (fun t : State h =>
      ∑ c : Option (State h) × Option (State h),
        ENNReal.ofReal (off t c) • Measure.dirac (α := Off (State h)) c) t).measure_preimage
      (s := ({c} : Set (Off (State h)))) (MeasurableSet.of_discrete).nullMeasurableSet
    rw [e, Option.elim_some]
    unfold TreeChain.vLaw
    rw [h1]
    refine sum_smul_dirac_singleton (α := Off (State h)) _
      (fun c => ENNReal.ofReal (off t c)) c ?_
    exact Finset.mem_univ (α := Option (State h) × Option (State h)) c

lemma G_val {off : State h → Option (State h) × Option (State h) → ℝ} (hoff : IsOff off)
    (t : State h) (n : ℕ) (g : ℕ → Option (State h)) :
    gwLaw off (G t n g) = if g 0 = some t then
      ∏ v ∈ Finset.range (2 ^ n - 1), ENNReal.ofReal
        ((g v).elim (if pair g v = (none, none) then 1 else 0) fun t => off t (pair g v))
      else 0 := by
  have := TreeChain.isProbabilityMeasure_child hoff
  have : IsProbabilityMeasure (TreeChain.vLaw off) := by unfold TreeChain.vLaw; infer_instance
  rw [G_eq]
  split_ifs with h0
  · simp only [h0, Set.ofPred_true, Set.univ_inter]
    rw [TreeChain.gwLaw_eq, Measure.infinitePi_pi _ fun v _ => MeasurableSet.of_discrete]
    exact Finset.prod_congr rfl fun v _ => vLaw_val hoff (g v) (pair g v)
  · simp only [h0, Set.ofPred_false, Set.empty_inter, measure_empty]

/-! ### Cylinders determine the law -/

lemma measure_ext_cyl {β : Type*} [Finite β] [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (μ ν : Measure (ℕ → β)) [IsFiniteMeasure μ]
    (hc : ∀ (n : ℕ) (g : ℕ → β), μ {x | ∀ k < 2 ^ (n + 1) - 1, x k = g k}
      = ν {x | ∀ k < 2 ^ (n + 1) - 1, x k = g k}) : μ = ν := by
  have := Fintype.ofFinite β
  set C : Set (Set (ℕ → β)) :=
    {s | ∃ (n : ℕ) (g : ℕ → β), s = {x | ∀ k < 2 ^ (n + 1) - 1, x k = g k}} with hC
  have hmono : ∀ {n m : ℕ}, n ≤ m → 2 ^ (n + 1) - 1 ≤ 2 ^ (m + 1) - 1 := fun hnm =>
    Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (by omega)) 1
  have hcm : ∀ s ∈ C, MeasurableSet s := by
    rintro s ⟨n, g, rfl⟩
    rw [show {x : ℕ → β | ∀ k < 2 ^ (n + 1) - 1, x k = g k}
        = ⋂ k ∈ Finset.range (2 ^ (n + 1) - 1), (fun x => x k) ⁻¹' {g k} by ext x; simp]
    exact Finset.measurableSet_biInter _ fun k _ =>
      measurable_pi_apply k (MeasurableSet.of_discrete)
  have hgen : (inferInstance : MeasurableSpace (ℕ → β)) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le hcm)
    refine iSup_le fun k => ?_
    rintro s ⟨u, -, rfl⟩
    have hk : k < 2 ^ (k + 1) - 1 := by
      have : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
      omega
    set N := 2 ^ (k + 1) - 1 with hN
    rcases isEmpty_or_nonempty β with hb | ⟨⟨b⟩⟩
    · have : (fun x : ℕ → β => x k) ⁻¹' u = ∅ :=
        Set.eq_empty_of_forall_notMem fun x _ => hb.false (x 0)
      rw [this]
      exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom C)
    set e : (Fin N → β) → ℕ → β := fun a j => if hj : j < N then a ⟨j, hj⟩ else b with he
    have : (fun x : ℕ → β => x k) ⁻¹' u
        = ⋃ a ∈ {a : Fin N → β | a ⟨k, hk⟩ ∈ u}, {x | ∀ j < 2 ^ (k + 1) - 1, x j = e a j} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      constructor
      · intro hx
        refine ⟨fun j => x j.val, hx, fun j hj => ?_⟩
        simp only [e, dite_eq_left (show j < N from hj)]
      · rintro ⟨a, ha, hx⟩
        rw [hx k hk]
        have : e a k = a ⟨k, hk⟩ := dite_eq_left hk
        rwa [this]
    rw [this]
    exact MeasurableSet.biUnion (Set.to_countable _) fun a _ =>
      MeasurableSpace.measurableSet_generateFrom ⟨k, e a, rfl⟩
  have hpi : IsPiSystem C := by
    have key : ∀ (n m : ℕ) (g g' : ℕ → β), n ≤ m →
        ({x : ℕ → β | ∀ k < 2 ^ (n + 1) - 1, x k = g k} ∩
          {x | ∀ k < 2 ^ (m + 1) - 1, x k = g' k}).Nonempty →
        {x : ℕ → β | ∀ k < 2 ^ (n + 1) - 1, x k = g k} ∩
          {x | ∀ k < 2 ^ (m + 1) - 1, x k = g' k}
          = {x | ∀ k < 2 ^ (m + 1) - 1, x k = g' k} := by
      rintro n m g g' hnm ⟨y, hy, hy'⟩
      refine Set.inter_eq_right.2 fun x hx k hk => ?_
      have hk' := hk.trans_le (hmono hnm)
      rw [hx k hk', ← hy' k hk', hy k hk]
    rintro s ⟨n, g, rfl⟩ u ⟨m, g', rfl⟩ hne
    rcases le_total n m with hnm | hnm
    · rw [key n m g g' hnm hne]
      exact ⟨m, g', rfl⟩
    · rw [Set.inter_comm] at hne ⊢
      rw [key m n g' g hnm hne]
      exact ⟨n, g, rfl⟩
  refine ext_of_generate_finite C hgen hpi (by rintro s ⟨n, g, rfl⟩; exact hc n g) ?_
  have h0 : ∀ a : β, (fun x : ℕ → β => x 0) ⁻¹' {a} = {x | ∀ k < 2 ^ (0 + 1) - 1, x k = a} := by
    intro a
    ext x
    refine ⟨fun H k hk => ?_, fun H => H 0 (by norm_num)⟩
    obtain rfl : k = 0 := by
      have : 2 ^ (0 + 1) - 1 = 1 := by norm_num
      omega
    exact H
  have hsum : ∀ κ : Measure (ℕ → β), κ Set.univ = ∑ a : β, κ ((fun x => x 0) ⁻¹' {a}) := by
    intro κ
    have H := sum_measure_preimage_singleton (μ := κ) (Finset.univ : Finset β)
      (f := fun x : ℕ → β => x 0) fun a _ =>
        measurable_pi_apply 0 (MeasurableSet.of_discrete)
    rw [Finset.coe_univ, Set.preimage_univ] at H
    exact H.symm
  rw [hsum μ, hsum ν]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h0 a]
  exact hc 0 fun _ => a

end StateTree

open StateTree in
theorem StateTreeAsmStmt_holds : StateTreeAsmStmt := by
  classical
  intro _ hV hI lam hlam h hh d hd r hr p hp seed
  have hoff := isOff_offAt (d := d) (h := h) hd hlam hr hp
  refine ⟨hoff, matAt_eq lam r p (tauOf d), ?_⟩
  set μ := marksLaw d lam r p with hμ
  have : IsProbabilityMeasure μ := by rw [hμ]; unfold marksLaw; infer_instance
  have hX : Measurable fun (ω : Marks d) (k : ℕ) => vstate seed h ω k :=
    Measurable.of_eval fun k => BranchLaplace.measurable_vstate seed h d k
  have hY : ∀ t : State h, Measurable fun (ξ : ℕ → State h → Off (State h)) (k : ℕ) =>
      gwType t ξ k := fun t => Measurable.of_eval fun k => BranchLaplace.measurable_gwType t k
  refine measure_ext_cyl _ _ fun n g => ?_
  have hS : MeasurableSet {x : ℕ → Option (State h) | ∀ k < 2 ^ (n + 1) - 1, x k = g k} := by
    rw [show {x : ℕ → Option (State h) | ∀ k < 2 ^ (n + 1) - 1, x k = g k}
        = ⋂ k ∈ Finset.range (2 ^ (n + 1) - 1), (fun x => x k) ⁻¹' {g k} by ext x; simp]
    exact Finset.measurableSet_biInter _ fun k _ =>
      measurable_pi_apply k (MeasurableSet.of_discrete)
  have hL : (μ.map fun ω k => vstate seed h ω k) {x | ∀ k < 2 ^ (n + 1) - 1, x k = g k}
      = μ (E seed h n g) := by
    rw [Measure.map_apply hX hS]
    rfl
  have hR : ∀ t : State h, ((gwLaw (offAt lam h r p (tauOf d))).map fun ξ k => gwType t ξ k)
        {x | ∀ k < 2 ^ (n + 1) - 1, x k = g k}
      = gwLaw (offAt lam h r p (tauOf d)) (G t n g) := by
    intro t
    rw [Measure.map_apply (hY t) hS]
    rfl
  have hq : ∀ v, 0 ≤ q lam r p (tauOf d) (g v) (pair g v) := by
    intro v
    cases g v with
    | none =>
      change (0 : ℝ) ≤ ite _ 1 0
      split_ifs <;> norm_num
    | some t => exact hoff.1 t _
  rw [hL, Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, hR, G_val hoff]
  rw [← ofReal_measureReal (measure_ne_top μ _), hμ,
    E_val hV lam hlam hh hd r hr p hp seed g n, ← hμ,
    ENNReal.ofReal_mul measureReal_nonneg, ENNReal.ofReal_prod_of_nonneg fun v _ => hq v]
  change _ = ∑ t : State h, ENNReal.ofReal (initAt lam h seed r p (tauOf d) t) *
    (if g 0 = some t then ∏ v ∈ Finset.range (2 ^ n - 1),
      ENNReal.ofReal (q lam r p (tauOf d) (g v) (pair g v)) else 0)
  cases h0 : g 0 with
  | none =>
    have : {ω : Marks d | vstate seed h ω 0 = none} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
      have ha : Alive seed h ω 0 := by
        unfold Alive
        rw [data]
        simp
      rw [← isSome_iff seed hh hd ω 0, hω] at ha
      simp at ha
    simp [this]
  | some t =>
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _) fun s _ hs => by
      rw [ite_eq_right fun H => hs (Option.some.inj H).symm, mul_zero], ite_eq_left rfl,
      hμ, hI lam hlam h hh d hd r hr p hp seed t]

end ArwHighDim.Seeded
