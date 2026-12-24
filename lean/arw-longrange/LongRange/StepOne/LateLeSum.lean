/-
The visits of the pending jumps: a jump pending at depth `m` contributes at most the sum of
`(2p)^(k-1) P^k(x, j)` over `k ≥ max 1 (D + 2 - m)`.
-/
import LongRange.StageBStepOne

open Filter ArwMonotonicity
open scoped Topology

namespace ArwLongrange.StepOne

universe u

namespace LateLeAux

variable {V : Type u} [Fintype V] [DecidableEq V] (P : V → V → ℝ) (p : ℝ) (j : V)

/-! ## The series -/

/-- The terms with `k ≥ d`. -/
noncomputable def term (d : ℕ) (x : V) (k : ℕ) : ℝ :=
  if d ≤ k then (2 * p) ^ (k - 1) * (Matrix.of P ^ k) x j else 0

noncomputable def phi (d : ℕ) (x : V) : ℝ := ∑' k : ℕ, term P p j d x k

variable (h0 : ∀ x y, 0 ≤ P x y) (h1 : ∀ x, ∑ y, P x y = 1) (hp : 0 < p) (hp8 : p ≤ 1 / 8)

include h0 h1 in
lemma pow_stoch (k : ℕ) :
    (∀ x y, 0 ≤ (Matrix.of P ^ k) x y) ∧ ∀ x, ∑ y, (Matrix.of P ^ k) x y = 1 := by
  induction k with
  | zero =>
    constructor
    · intro x y
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    · intro x
      simp [Matrix.one_apply]
  | succ k ih =>
    constructor
    · intro x y
      rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (h0 x z) (ih.1 z y)
    · intro x
      simp only [pow_succ', Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, ih.2, mul_one]
      exact h1 x

include h0 h1 hp in
lemma term_nonneg (d : ℕ) (x : V) (k : ℕ) : 0 ≤ term P p j d x k := by
  unfold term
  split_ifs
  · exact mul_nonneg (pow_nonneg (by linarith) _) ((pow_stoch P h0 h1 k).1 x j)
  · exact le_rfl

include h0 h1 hp in
lemma phi_nonneg (d : ℕ) (x : V) : 0 ≤ phi P p j d x :=
  tsum_nonneg (term_nonneg P p j h0 h1 hp d x)

include h0 h1 hp hp8 in
lemma term_summable (d : ℕ) (x : V) : Summable (term P p j d x) := by
  have hg : Summable fun k : ℕ => (2 * p) ^ (k - 1) := by
    refine (summable_nat_add_iff 1).1 ?_
    simp only [Nat.add_sub_cancel]
    exact summable_geometric_of_lt_one (by linarith) (by linarith)
  refine Summable.of_nonneg_of_le (term_nonneg P p j h0 h1 hp d x) (fun k => ?_) hg
  unfold term
  split_ifs
  · refine mul_le_of_le_one_right (pow_nonneg (by linarith) _) ?_
    rw [← (pow_stoch P h0 h1 k).2 x]
    exact Finset.single_le_sum (fun y _ => (pow_stoch P h0 h1 k).1 x y) (Finset.mem_univ j)
  · exact pow_nonneg (by linarith) _

include h0 h1 hp hp8 in
/-- One delivery takes one step of the series. -/
lemma phi_succ (d : ℕ) (hd : 1 ≤ d) (x : V) :
    phi P p j (d + 1) x = 2 * p * ∑ y, P x y * phi P p j d y := by
  have hs := term_summable P p j h0 h1 hp hp8
  have hz : term P p j (d + 1) x 0 = 0 := by simp [term]
  have hk : ∀ k, term P p j (d + 1) x (k + 1) = 2 * p * ∑ y, P x y * term P p j d y k := by
    intro k
    unfold term
    by_cases h : d ≤ k
    · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      simp only [ite_eq_left h, ite_eq_left (Nat.succ_le_succ h), Nat.add_sub_cancel]
      rw [pow_succ' (Matrix.of P), Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.of_apply, pow_succ' (2 * p)]
      ring
    · have h' : ¬ d + 1 ≤ k + 1 := by omega
      simp [h, h']
  rw [phi, (hs (d + 1) x).tsum_eq_zero_add, hz, zero_add, tsum_congr hk, tsum_mul_left,
    Summable.tsum_finsetSum fun y _ => (hs d y).mul_left (P x y)]
  exact congrArg _ (Finset.sum_congr rfl fun y _ => tsum_mul_left)

include h0 h1 hp hp8 in
lemma phi_one (x : V) :
    phi P p j 1 x = P x j + 2 * p * ∑ y, P x y * phi P p j 1 y := by
  have ht : ∀ k, term P p j 1 x k = (if k = 1 then P x j else 0) + term P p j 2 x k := by
    intro k
    match k with
    | 0 => simp [term]
    | 1 => simp [term]
    | k + 2 => simp [term]
  rw [← phi_succ P p j h0 h1 hp hp8 1 le_rfl, phi, tsum_congr ht,
    Summable.tsum_add (hasSum_ite_eq 1 (P x j)).summable (term_summable P p j h0 h1 hp hp8 2 x),
    tsum_ite_eq]
  rfl

/-! ## The end value: a superharmonic function -/

/-- The share of one site. -/
noncomputable def share (y : V) (o : Option ℕ) : ℝ :=
  if y = j then (if 0 < actives o then 1 else 0) else actives o * (p * phi P p j 1 y)

noncomputable def bar (η : Conf V) : ℝ := ∑ y, share P p j y (η y)

/-- What one arriving particle can add. -/
noncomputable def cost (y : V) : ℝ := if y = j then 1 else 2 * (p * phi P p j 1 y)

lemma bar_update (η : Conf V) (k : V) (o : Option ℕ) :
    bar P p j (Function.update η k o) = bar P p j η + (share P p j k o - share P p j k (η k)) := by
  have h : ∀ y, share P p j y (Function.update η k o y)
      = share P p j y (η y) + if y = k then share P p j k o - share P p j k (η k) else 0 := by
    intro y
    by_cases hy : y = k
    · subst hy
      simp
    · simp [hy]
  unfold bar
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

include h0 h1 hp in
lemma bar_nonneg (η : Conf V) : 0 ≤ bar P p j η := by
  refine Finset.sum_nonneg fun y _ => ?_
  unfold share
  split_ifs
  · norm_num
  · norm_num
  · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hp.le (phi_nonneg P p j h0 h1 hp 1 y))

include h0 h1 hp in
lemma share_mono (y : V) {o o' : Option ℕ} (h : actives o ≤ actives o') :
    share P p j y o ≤ share P p j y o' := by
  unfold share
  split_ifs with hy ha hb
  · exact le_rfl
  · exact absurd (ha.trans_le h) hb
  · norm_num
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h)
      (mul_nonneg hp.le (phi_nonneg P p j h0 h1 hp 1 y))

include h0 h1 hp in
lemma bar_add (η : Conf V) (k : V) : bar P p j (addParticle η k) ≤ bar P p j η + cost P p j k := by
  have ha : actives (arrive (η k)) ≤ actives (η k) + 2 := by
    cases η k <;> simp [arrive, actives]
  have hs : share P p j k (arrive (η k)) ≤ share P p j k (η k) + cost P p j k := by
    unfold share cost
    by_cases hk : k = j
    · simp only [ite_eq_left hk]
      split_ifs <;> norm_num
    · simp only [ite_eq_right hk]
      have hc : 0 ≤ p * phi P p j 1 k := mul_nonneg hp.le (phi_nonneg P p j h0 h1 hp 1 k)
      have : (actives (arrive (η k)) : ℝ) ≤ actives (η k) + 2 := by exact_mod_cast ha
      nlinarith
  rw [addParticle, bar_update]
  linarith

include h0 h1 hp hp8 in
/-- The expected cost of one jump from `x` is at most the series from `x`. -/
lemma cost_le (x : V) : ∑ y, P x y * cost P p j y ≤ phi P p j 1 x := by
  have h : ∀ y, P x y * cost P p j y
      ≤ (if y = j then P x j else 0) + 2 * p * (P x y * phi P p j 1 y) := by
    intro y
    unfold cost
    by_cases hy : y = j
    · subst hy
      simp only [ite_true, mul_one]
      exact le_add_of_nonneg_right (mul_nonneg (by linarith)
        (mul_nonneg (h0 x y) (phi_nonneg P p y h0 h1 hp 1 y)))
    · simp only [ite_eq_right hy, zero_add]
      exact le_of_eq (by ring)
  refine (Finset.sum_le_sum fun y _ => h y).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.mul_sum]
  simp only [Finset.mem_univ, ite_true]
  exact (phi_one P p j h0 h1 hp hp8 x).symm

include h0 h1 hp hp8 in
lemma topple_bar {lam : ℝ} (hN : Admissible (chain P p lam)) (η : Conf V) (i : V) (hi : i ≠ j)
    (ha : 0 < actives (η i)) : topple (chain P p lam) i (bar P p j) η ≤ bar P p j η := by
  set N := chain P p lam with hNdef
  set c := p * phi P p j 1 i with hc
  have hc0 : 0 ≤ c := mul_nonneg hp.le (phi_nonneg P p j h0 h1 hp 1 i)
  have hPN : ∀ k, N.P i k = p * P i k := fun k => rfl
  have hatt : bar P p j (attempt η i) ≤ bar P p j η := by
    have : actives (sleepTry (η i)) ≤ actives (η i) := by
      unfold sleepTry
      split <;> simp [actives]
    have := share_mono P p j h0 h1 hp i this
    rw [attempt, bar_update]
    linarith
  have hleave : bar P p j (leave η i) = bar P p j η - c := by
    obtain ⟨n, hn⟩ : ∃ n, actives (η i) = n + 1 := ⟨actives (η i) - 1, by omega⟩
    rw [leave, bar_update]
    have : ∀ m : ℕ, actives (some m) = m := fun m => rfl
    simp only [share, ite_eq_right hi, this, hn, Nat.add_sub_cancel]
    push_cast
    ring
  have hjump : ∀ k, bar P p j (jump η i k) ≤ bar P p j η - c + cost P p j k := fun k => by
    rw [← hleave]
    exact bar_add P p j h0 h1 hp (leave η i) k
  have hsum : ∑ k, N.P i k = p := by simp only [hPN, ← Finset.mul_sum, h1, mul_one]
  have hmain : ∑ k, N.P i k * bar P p j (jump η i k) + (1 - ∑ k, N.P i k) * bar P p j (leave η i)
      ≤ bar P p j η := by
    have h2 : ∑ k, N.P i k * bar P p j (jump η i k)
        ≤ ∑ k, N.P i k * (bar P p j η - c + cost P p j k) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hjump k)
        (by rw [hPN]; exact mul_nonneg hp.le (h0 i k))
    have h3 : ∑ k, N.P i k * (bar P p j η - c + cost P p j k)
        = p * (bar P p j η - c) + p * ∑ k, P i k * cost P p j k := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum]
      simp only [hPN, mul_assoc, ← Finset.mul_sum]
    have h4 : p * ∑ k, P i k * cost P p j k ≤ c :=
      mul_le_mul_of_nonneg_left (cost_le P p j h0 h1 hp hp8 i) hp.le
    rw [hsum, hleave]
    linarith
  have hs0 := (sleepProb_pos hN i).le
  have hs1 : 0 ≤ 1 - sleepProb N i := by
    have h : sleepProb N i < 1 := by
      unfold sleepProb
      rw [div_lt_one (by linarith [hN.lam_pos i])]
      linarith
    linarith
  unfold topple
  refine (add_le_add (mul_le_mul_of_nonneg_left hatt hs0)
    (mul_le_mul_of_nonneg_left hmain hs1)).trans_eq ?_
  ring

end LateLeAux

end ArwLongrange.StepOne
