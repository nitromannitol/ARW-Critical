/-
The operators at real parameters as restrictions of the complex ones, and the vanishing of
`M ^ h` at a state with no pending visit.
-/
import LongRange.StageBTree

open ArwMonotonicity

namespace ArwLongrange
namespace StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ}

/-! ## Real parameters -/

lemma visit_cast (P : G → ℝ) (s r p : ℝ) (m : ℕ) (g : (ℕ → TCell G) → ℝ) (t : ℕ → TCell G) :
    visit P s (r : ℂ) (p : ℂ) m (fun T => (g T : ℂ)) t = ((visit P s r p m g t : ℝ) : ℂ) := by
  unfold visit
  split_ifs with hm
  · rw [Complex.ofReal_tsum]
    refine tsum_congr fun x => ?_
    cases hb : lastBit t m (posOf t (m / 2) + x) <;>
      simp [oldSum, emitSum, bern, binw]
  · rfl

lemma visits_cast (P : G → ℝ) (s r p : ℝ) (l : List ℕ) (g : (ℕ → TCell G) → ℝ) :
    visits P s (r : ℂ) (p : ℂ) l (fun T => (g T : ℂ))
      = fun t => ((visits P s r p l g t : ℝ) : ℂ) := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    funext t
    simp only [visits]
    rw [ih, visit_cast]

lemma meanOp_cast (P : G → ℝ) (s r p : ℝ) (f : TState G h → ℝ) :
    meanOp P s (r : ℂ) (p : ℂ) (fun x => (f x : ℂ))
      = fun t => ((meanOp P s r p f t : ℝ) : ℂ) := by
  funext t
  unfold meanOp
  have e : (fun T : ℕ → TCell G => ∑ j : Fin 2,
        if (j : ℕ) < ((T 1).kids : ℕ) then (f (childState h T j) : ℂ) else 0)
      = fun T => ((∑ j : Fin 2,
        if (j : ℕ) < ((T 1).kids : ℕ) then f (childState h T j) else 0 : ℝ) : ℂ) := by
    funext T
    simp [apply_ite ((↑) : ℝ → ℂ)]
  rw [e, visits_cast]

lemma iterate_meanOp_cast (P : G → ℝ) (s r p : ℝ) (f : TState G h → ℝ) (n : ℕ) :
    (meanOp P s (r : ℂ) (p : ℂ))^[n] (fun x => (f x : ℂ))
      = fun t => (((meanOp P s r p)^[n] f t : ℝ) : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, meanOp_cast]
    funext t
    rw [Function.iterate_succ_apply']

lemma nu_cast (P : G → ℝ) (s r p : ℝ) (f : TState G h → ℝ) :
    nu P s (r : ℂ) (p : ℂ) (fun x => (f x : ℂ)) = ((nu P s r p f : ℝ) : ℂ) := by
  unfold nu rootMean
  simp [oldSum, emitSum, bern, binw, visits_cast]

omit [DecidableEq G] in
lemma Wfun_cast (t : TState G h) : (Wfun t : ℂ) = ((Wfun t : ℝ) : ℂ) := by
  simp [Wfun]

lemma bOf_cast (lam r p : ℝ) : bOf lam (r : ℂ) (p : ℂ) = ((bOf lam r p : ℝ) : ℂ) := by
  simp [bOf]

omit [DecidableEq G] in
lemma frontier_le_two_pow (t : TState G h) : frontier t ≤ 2 ^ h * 2 := by
  unfold frontier
  refine (Finset.sum_le_card_nsmul _ _ 2 fun i _ => ?_).trans ?_
  · split_ifs
    · exact Nat.le_of_lt_succ (Fin.is_lt _)
    · exact Nat.zero_le _
  · rw [smul_eq_mul, Nat.card_Ico]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

/-! ## States with no pending visit -/

/-- No vertex of depth `k` of `t` has a child. -/
def Ends (k : ℕ) (t : TState G h) : Prop :=
  ∀ i, Present t.tree i → Nat.log2 i = k → ((t.tree i).kids : ℕ) = 0

omit [DecidableEq G] in
lemma ends_of_frontier_zero {t : TState G h} (ht : frontier t = 0) : Ends (h - 1) t := by
  intro i hi hlog
  have h0 : i ≠ 0 := Nat.one_le_iff_ne_zero.1 hi.1
  obtain ⟨h1, h2⟩ := (Nat.log2_eq_iff h0).1 hlog
  by_cases hih : i < 2 ^ h
  · have := (Finset.sum_eq_zero_iff.1 ht) i (Finset.mem_Ico.2 ⟨h1, hih⟩)
    rwa [ite_eq_left hi] at this
  · simp [TState.tree, hih, blank]

lemma log2_div_pow (m j : ℕ) : Nat.log2 (m / 2 ^ j) = Nat.log2 m - j := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, Nat.log_div_base_pow]

omit [AddCommGroup G] [DecidableEq G] in
lemma present_div {t : ℕ → TCell G} {m j : ℕ} (hm : Present t m) (hj : j ≤ Nat.log2 m) :
    Present t (m / 2 ^ j) := by
  have h0 : m ≠ 0 := Nat.one_le_iff_ne_zero.1 hm.1
  refine ⟨?_, fun k hk => ?_⟩
  · rw [Nat.one_le_div_iff (by positivity)]
    exact (Nat.pow_le_pow_right two_pos hj).trans (Nat.log2_self_le h0)
  · rw [log2_div_pow] at hk
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add, ← add_assoc]
    exact hm.2 (j + k) (by omega)

omit [DecidableEq G] in
/-- A vertex of depth `h` is not there. -/
lemma not_present_of_ends {t : TState G h} {k : ℕ} (hk : k < h) (ht : Ends k t) {m : ℕ}
    (hm : Nat.log2 m = h) : ¬ Present t.tree m := by
  intro hp
  have ha : Present t.tree (m / 2 ^ (h - k)) := present_div hp (by omega)
  have h1 := ht _ ha (by rw [log2_div_pow]; omega)
  have h2 := hp.2 (h - k - 1) (by omega)
  rw [show h - k - 1 + 1 = h - k by omega, h1] at h2
  exact absurd h2 (Nat.not_lt_zero _)

lemma visits_of_absent (P : G → ℝ) (s r p : ℝ) (l : List ℕ) (g : (ℕ → TCell G) → ℝ)
    (t : ℕ → TCell G) (hl : ∀ m ∈ l, ¬ Present t m) : visits P s r p l g t = g t := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    simp only [visits, visit]
    rw [ite_eq_right (hl m List.mem_cons_self)]
    exact ih fun x hx => hl x (List.mem_cons_of_mem _ hx)

lemma meanOp_of_ends (P : G → ℝ) (s r p : ℝ) {t : TState G h} {k : ℕ} (hk : k < h)
    (ht : Ends k t) (g : TState G h → ℝ) :
    meanOp P s r p g t = ∑ j : Fin 2,
      if (j : ℕ) < ((t.tree 1).kids : ℕ) then g (childState h t.tree j) else 0 := by
  unfold meanOp
  refine visits_of_absent P s r p _ _ _ fun m hm => ?_
  obtain ⟨h1, h2⟩ := List.mem_range'_1.1 hm
  have h0 : m ≠ 0 := by
    have : 0 < 2 ^ h := by positivity
    omega
  refine not_present_of_ends hk ht ((Nat.log2_eq_iff h0).2 ⟨h1, ?_⟩)
  rw [pow_succ]
  omega

omit [DecidableEq G] in
lemma childState_tree {t : ℕ → TCell G} {j : Fin 2} {i : ℕ} (h0 : i ≠ 0) (hi : i < 2 ^ h) :
    (((childState h t j).tree i).kids : ℕ)
      = ((t (i + (1 + (j : ℕ)) * 2 ^ Nat.log2 i)).kids : ℕ) := by
  simp only [TState.tree, dite_eq_left hi, childState, ite_eq_right h0]
  split_ifs <;> rfl

omit [DecidableEq G] in
lemma ends_child {t : TState G h} {k : ℕ} (ht : Ends (k + 1) t) (j : Fin 2)
    (hj : (j : ℕ) < ((t.tree 1).kids : ℕ)) : Ends k (childState h t.tree j) := by
  intro i hi hlog
  have h0 : i ≠ 0 := Nat.one_le_iff_ne_zero.1 hi.1
  by_cases hih : i < 2 ^ h
  swap
  · simp [TState.tree, hih, blank]
  rw [childState_tree h0 hih]
  obtain ⟨hlo, hhi⟩ := (Nat.log2_eq_iff h0).1 hlog
  have hj2 : (j : ℕ) < 2 := j.isLt
  -- the vertex of `t` which becomes `i`
  set i' := i + (1 + (j : ℕ)) * 2 ^ k with hi'
  have hlog' : Nat.log2 i' = k + 1 := by
    have h1 : 1 * 2 ^ k ≤ (1 + (j : ℕ)) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
    have h2 : (1 + (j : ℕ)) * 2 ^ k ≤ 2 * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
    have e1 : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
    have e2 : 2 ^ (k + 1 + 1) = 2 ^ k * 4 := by rw [pow_succ, pow_succ]; ring
    rw [pow_succ] at hhi
    refine (Nat.log2_eq_iff (by omega)).2 ⟨by omega, by omega⟩
  have hp : Present t.tree i' := by
    refine ⟨by omega, fun a ha => ?_⟩
    rw [hlog'] at ha
    by_cases hak : a < k
    · have e1 : i' / 2 ^ a = i / 2 ^ a + (1 + (j : ℕ)) * 2 ^ (k - a) := by
        have : (1 + (j : ℕ)) * 2 ^ k = (1 + (j : ℕ)) * 2 ^ (k - a) * 2 ^ a := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hak.le]
        rw [hi', this, Nat.add_mul_div_right _ _ (by positivity)]
      have e2 : i' / 2 ^ (a + 1) = i / 2 ^ (a + 1) + (1 + (j : ℕ)) * 2 ^ (k - (a + 1)) := by
        have : (1 + (j : ℕ)) * 2 ^ k
            = (1 + (j : ℕ)) * 2 ^ (k - (a + 1)) * 2 ^ (a + 1) := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hak]
        rw [hi', this, Nat.add_mul_div_right _ _ (by positivity)]
      have hmod : i' / 2 ^ a % 2 = i / 2 ^ a % 2 := by
        have : (1 + (j : ℕ)) * 2 ^ (k - a) = (1 + (j : ℕ)) * 2 ^ (k - a - 1) * 2 := by
          rw [mul_assoc, ← pow_succ, show k - a - 1 + 1 = k - a by omega]
        rw [e1, this, Nat.add_mul_mod_self_right]
      have hb := hi.2 a (by rw [hlog]; exact hak)
      set c := i / 2 ^ (a + 1) with hc
      have hc0 : c ≠ 0 := by
        have : 2 ^ (a + 1) ≤ i := (Nat.pow_le_pow_right two_pos hak).trans hlo
        exact Nat.one_le_iff_ne_zero.1 ((Nat.one_le_div_iff (by positivity)).2 this)
      have hch : c < 2 ^ h := lt_of_le_of_lt (Nat.div_le_self _ _) hih
      have hclog : Nat.log2 c = k - (a + 1) := by rw [hc, log2_div_pow, hlog]
      rw [childState_tree hc0 hch, hclog] at hb
      rw [hmod, e2]
      exact hb
    · have hak' : a = k := by omega
      subst hak'
      have e1 : i' / 2 ^ a = 2 + (j : ℕ) := by
        have h1 : i / 2 ^ a = 1 := by
          refine Nat.div_eq_of_lt_le (by simpa using hlo) ?_
          rw [show (1 + 1) * 2 ^ a = 2 ^ (a + 1) by rw [pow_succ]; ring]
          exact hhi
        rw [hi', Nat.add_mul_div_right _ _ (by positivity), h1]
        omega
      have e2 : i' / 2 ^ (a + 1) = 1 := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul, e1]
        omega
      rw [e1, e2, show (2 + (j : ℕ)) % 2 = j by omega]
      exact hj
  rw [hlog]
  exact ht i' hp hlog'

lemma iterate_of_ends (P : G → ℝ) (s r p : ℝ) (g : TState G h → ℝ) :
    ∀ k < h, ∀ t : TState G h, Ends k t → (meanOp P s r p)^[k + 1] g t = 0 := by
  intro k
  induction k with
  | zero =>
    intro hk t ht
    have h1 : Present t.tree 1 :=
      ⟨le_rfl, fun a ha => by
        rw [(Nat.log2_eq_iff one_ne_zero).2 (show 2 ^ 0 ≤ 1 ∧ 1 < 2 ^ (0 + 1) by norm_num)] at ha
        exact absurd ha (Nat.not_lt_zero _)⟩
    have h2 := ht 1 h1 ((Nat.log2_eq_iff one_ne_zero).2 (by norm_num))
    rw [Function.iterate_one, meanOp_of_ends P s r p hk ht]
    simp [h2]
  | succ k ih =>
    intro hk t ht
    rw [Function.iterate_succ_apply', meanOp_of_ends P s r p hk ht]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hj
    · exact ih (by omega) _ (ends_child ht j hj)
    · rfl

lemma iterate_of_frontier_zero (P : G → ℝ) (s r p : ℝ) (g : TState G h → ℝ) (hh : 1 ≤ h)
    {t : TState G h} (ht : frontier t = 0) : (meanOp P s r p)^[h] g t = 0 := by
  have := iterate_of_ends P s r p g (h - 1) (by omega) t (ends_of_frontier_zero ht)
  rwa [Nat.sub_add_cancel hh] at this

end StageB
end ArwLongrange
