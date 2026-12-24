/-
The count behind `TreeSecondPiece`: the states with lookback `2`. The number of new vertices which
the closed forms give for a state solves the recursion of the mean operator, up to an error with
small mean.
-/
import LongRange.Ident.TreeSecondTwo
import LongRange.Tree.TreeStatePiece

namespace ArwLongrange.TreeSecond

open ArwLongrange ArwLongrange.TreeVisits

set_option linter.unusedSectionVars false

variable {G : Type} [AddCommGroup G] [DecidableEq G] (Q : Par G)

/-! ## The mass of two steps -/

/-- The probability that two independent steps differ by `u`. -/
noncomputable def Par.q (u : G) : ℝ := ∑' x, Q.P x * Q.P (x + u)

lemma summable_q (u : G) : Summable fun x => Q.P x * Q.P (x + u) :=
  sum_P Q (B := 1) fun _ => abs_P Q _

lemma hasSum_q (u : G) : HasSum (fun x => Q.P x * Q.P (x + u)) (Q.q u) := (summable_q Q u).hasSum

lemma q_nonneg (u : G) : 0 ≤ Q.q u := tsum_nonneg fun _ => mul_nonneg (Q.hP0 _) (Q.hP0 _)

lemma q_le_one (u : G) : Q.q u ≤ 1 := by
  refine ((summable_q Q u).tsum_le_tsum (fun x => ?_) Q.hP.summable).trans_eq Q.hP.tsum_eq
  exact mul_le_of_le_one_right (Q.hP0 _) (P_le_one Q _)

lemma hasSum_sub (a : G) : HasSum (fun x => Q.P x * Q.P (a - x)) (Q.q (-a)) :=
  (hasSum_q Q (-a)).congr_fun fun x => by
    rw [← Q.hsym (a - x), neg_sub, sub_eq_add_neg]

/-! ## The error of one child -/

/-- The bound for the error at a child `v` of the root of a state. -/
noncomputable def Par.envKid (v : ℕ) (T : ℕ → TCell G) : ℝ :=
  (if 1 ≤ ((T v).kids : ℕ) then 7 * Q.δ * Q.P (T (2 * v)).step + 3 * Q.pi * Q.δ else 0)
    + (if 2 ≤ ((T v).kids : ℕ) then
        7 * Q.δ * Q.P (T (2 * v + 1)).step + 3 * Q.pi * Q.δ
          + 80 * Q.P ((T (2 * v)).step - (T (2 * v + 1)).step)
          + 80 * Q.q ((T (2 * v + 1)).step - (T (2 * v)).step)
      else 0)

lemma delta_nonneg : 0 ≤ Q.δ := (Q.hP0 0).trans (Q.hδ 0)

lemma envKid_nonneg (v : ℕ) (T : ℕ → TCell G) : 0 ≤ Q.envKid v T := by
  have hd := delta_nonneg Q
  have hpi := pi_nonneg Q
  have h1 := Q.hP0
  have h2 := q_nonneg Q
  have a : ∀ x, 0 ≤ 7 * Q.δ * Q.P x + 3 * Q.pi * Q.δ := fun x =>
    add_nonneg (mul_nonneg (by positivity) (h1 x)) (by positivity)
  refine add_nonneg ?_ ?_ <;> split_ifs
  all_goals first
    | exact le_rfl
    | exact a _
    | exact add_nonneg (add_nonneg (a _) (mul_nonneg (by norm_num) (h1 _)))
        (mul_nonneg (by norm_num) (h2 _))

lemma bdd_envKid (v : ℕ) : IsBdd (Q.envKid v) := by
  have hd := delta_nonneg Q
  have hpi := pi_nonneg Q
  have a : ∀ x, 7 * Q.δ * Q.P x + 3 * Q.pi * Q.δ ≤ 7 * Q.δ + 3 * Q.pi * Q.δ := fun x =>
    add_le_add (mul_le_of_le_one_right (by positivity) (P_le_one Q x)) le_rfl
  have hB : 0 ≤ 7 * Q.δ + 3 * Q.pi * Q.δ := by positivity
  refine ⟨(7 * Q.δ + 3 * Q.pi * Q.δ) + (7 * Q.δ + 3 * Q.pi * Q.δ + 80 + 80), fun T => ?_⟩
  rw [Real.norm_of_nonneg (envKid_nonneg Q v T)]
  refine add_le_add ?_ ?_ <;> split_ifs
  · exact a _
  · exact hB
  · refine add_le_add (add_le_add (a _) ?_) ?_
    · exact mul_le_of_le_one_right (by norm_num) (P_le_one Q _)
    · exact mul_le_of_le_one_right (by norm_num) (q_le_one Q _)
  · linarith

/-! ## The mean of the bound over the steps of the children -/

lemma vis_const (m : ℕ) (c : ℝ) (t : ℕ → TCell G) : Q.vis m (fun _ => c) t = c :=
  vis_keep Q fun _ => rfl

lemma envKid_mean {κ : ℝ} (hq0 : (∑' x, Q.P x * Q.q x) ≤ κ)
    (hq1 : ∀ a : G, (∑' x, Q.P x * Q.q (x - a)) ≤ κ) {t : ℕ → TCell G} {v : ℕ} (hv : 1 ≤ v)
    (hpv : Present t v) :
    Q.vis (2 * v) (Q.vis (2 * v + 1) (Q.envKid v)) t ≤ 20 * Q.pi * Q.δ + 160 * κ := by
  have hd := delta_nonneg Q
  have hpi := pi_nonneg Q
  have hpd : 0 ≤ Q.pi * Q.δ := mul_nonneg hpi hd
  have hκ : 0 ≤ κ :=
    (tsum_nonneg fun x => mul_nonneg (Q.hP0 x) (q_nonneg Q x)).trans hq0
  have hv0 : ∀ (T : ℕ → TCell G) (c : TCell G), Function.update T (2 * v) c v = T v :=
    fun T c => Function.update_of_ne (by omega) _ _
  have hv1 : ∀ (T : ℕ → TCell G) (c : TCell G), Function.update T (2 * v + 1) c v = T v :=
    fun T c => Function.update_of_ne (by omega) _ _
  have h01 : ∀ (T : ℕ → TCell G) (c : TCell G),
      Function.update T (2 * v + 1) c (2 * v) = T (2 * v) :=
    fun T c => Function.update_of_ne (by omega) _ _
  have hk3 := (t v).kids.isLt
  have hsq : HasSum (fun x => Q.P x * (7 * Q.δ * Q.P x)) (7 * Q.δ * Q.pi) :=
    ((summable_sq Q).hasSum.mul_left (7 * Q.δ)).congr_fun fun x => by ring
  obtain hk | hk | hk : ((t v).kids : ℕ) = 0 ∨ ((t v).kids : ℕ) = 1 ∨ ((t v).kids : ℕ) = 2 := by
    omega
  · have h0 : ∀ T : ℕ → TCell G, T v = t v → Q.envKid v T = 0 := fun T hT => by
      simp [Par.envKid, hT, hk]
    have hin : ∀ T : ℕ → TCell G, T v = t v → Q.vis (2 * v + 1) (Q.envKid v) T = 0 :=
      fun T hT => by
        rw [vis_keep Q fun c => by rw [h0 T hT, h0 _ ((hv1 T c).trans hT)], h0 T hT]
    rw [vis_keep Q fun c => by rw [hin t rfl, hin _ (hv0 t c)], hin t rfl]
    positivity
  · have hpm : Present t (2 * v) :=
      (present_child t hv (c := 0) (by norm_num)).2 ⟨hpv, by omega⟩
    have h1 : ∀ T : ℕ → TCell G, T v = t v →
        Q.envKid v T = 7 * Q.δ * Q.P (T (2 * v)).step + 3 * Q.pi * Q.δ := fun T hT => by
      simp [Par.envKid, hT, hk]
    have hin : ∀ T : ℕ → TCell G, T v = t v → Q.vis (2 * v + 1) (Q.envKid v) T
        = 7 * Q.δ * Q.P (T (2 * v)).step + 3 * Q.pi * Q.δ := fun T hT => by
      rw [vis_keep Q fun c => by rw [h1 T hT, h1 _ ((hv1 T c).trans hT), h01], h1 T hT]
    have hs : HasSum (fun x => Q.P x * (7 * Q.δ * Q.P x + 3 * Q.pi * Q.δ))
        (7 * Q.δ * Q.pi + 3 * Q.pi * Q.δ) := by
      have h := hsq.add (Q.hP.mul_right (3 * Q.pi * Q.δ))
      rw [one_mul] at h
      exact h.congr_fun fun x => by ring
    rw [vis_step Q hpm (f := fun x => 7 * Q.δ * Q.P x + 3 * Q.pi * Q.δ) fun x b n k => by
      rw [hin _ (hv0 _ _), Function.update_self], hs.tsum_eq]
    linarith
  · have hpm : Present t (2 * v) :=
      (present_child t hv (c := 0) (by norm_num)).2 ⟨hpv, by omega⟩
    set F : G → ℝ := fun a => 7 * Q.δ * Q.P a + 6 * Q.pi * Q.δ + 7 * Q.δ * Q.pi
      + 80 * Q.q (-a) + 80 * ∑' x, Q.P x * Q.q (x - a) with hF
    have hin : ∀ T : ℕ → TCell G, T v = t v → Present T (2 * v + 1) →
        Q.vis (2 * v + 1) (Q.envKid v) T = F (T (2 * v)).step := fun T hT hpT => by
      set a := (T (2 * v)).step with ha
      have hsum : Summable fun x => Q.P x * Q.q (x - a) :=
        sum_P Q (B := 1) fun x => by
          rw [abs_of_nonneg (q_nonneg Q _)]
          exact q_le_one Q _
      have hs : HasSum (fun x => Q.P x * ((7 * Q.δ * Q.P a + 3 * Q.pi * Q.δ)
          + (7 * Q.δ * Q.P x + 3 * Q.pi * Q.δ + 80 * Q.P (a - x) + 80 * Q.q (x - a)))) (F a) := by
        have h := ((((Q.hP.mul_right (7 * Q.δ * Q.P a + 6 * Q.pi * Q.δ)).add hsq).add
          ((hasSum_sub Q a).mul_left 80)).add (hsum.hasSum.mul_left 80))
        rw [one_mul] at h
        exact h.congr_fun fun x => by ring
      rw [vis_step Q hpT (f := fun x => (7 * Q.δ * Q.P a + 3 * Q.pi * Q.δ)
          + (7 * Q.δ * Q.P x + 3 * Q.pi * Q.δ + 80 * Q.P (a - x) + 80 * Q.q (x - a)))
          fun x b n k => ?_, hs.tsum_eq]
      simp only [Par.envKid, hv1, hT, hk, h01, Function.update_self, ← ha]
      rw [ite_eq_left (by norm_num : 1 ≤ 2), ite_eq_left (by norm_num : 2 ≤ 2)]
    have hp1 : ∀ c : TCell G, Present (Function.update t (2 * v) c) (2 * v + 1) := fun c => by
      rw [present_update t c (by omega), present_child t hv (by norm_num : 1 < 2)]
      exact ⟨hpv, by omega⟩
    rw [vis_step Q hpm (f := F) fun x b n k => by
      rw [hin _ (hv0 _ _) (hp1 _), Function.update_self]]
    have hq2 : ∀ a : G, (∑' x, Q.P x * Q.q (x - a)) ≤ κ := hq1
    have hsF : Summable fun a => Q.P a * F a := by
      refine sum_P Q (B := 7 * Q.δ + 6 * Q.pi * Q.δ + 7 * Q.δ * Q.pi + 80 + 80 * κ) fun a => ?_
      have h0 : 0 ≤ ∑' x, Q.P x * Q.q (x - a) :=
        tsum_nonneg fun x => mul_nonneg (Q.hP0 x) (q_nonneg Q _)
      have h1 : 0 ≤ 7 * Q.δ * Q.P a := mul_nonneg (by positivity) (Q.hP0 a)
      have h2 : 7 * Q.δ * Q.P a ≤ 7 * Q.δ :=
        mul_le_of_le_one_right (by positivity) (P_le_one Q a)
      have h3 := q_nonneg Q (-a)
      have h4 := q_le_one Q (-a)
      have h5 := hq2 a
      have h6 : 0 ≤ 7 * Q.δ * Q.pi := by positivity
      simp only [hF]
      rw [abs_of_nonneg (by nlinarith)]
      linarith
    have hs1 : HasSum (fun a => Q.P a * (7 * Q.δ * Q.P a + 6 * Q.pi * Q.δ + 7 * Q.δ * Q.pi
        + 80 * κ) + 80 * (Q.P a * Q.q (-a)))
        ((7 * Q.δ * Q.pi + (6 * Q.pi * Q.δ + 7 * Q.δ * Q.pi + 80 * κ))
          + 80 * ∑' a, Q.P a * Q.q (-a)) := by
      have hs2 : Summable fun a => Q.P a * Q.q (-a) := sum_P Q (B := 1) fun a => by
        rw [abs_of_nonneg (q_nonneg Q _)]
        exact q_le_one Q _
      have h := hsq.add (Q.hP.mul_right (6 * Q.pi * Q.δ + 7 * Q.δ * Q.pi + 80 * κ))
      rw [one_mul] at h
      exact (h.add (hs2.hasSum.mul_left 80)).congr_fun fun a => by ring
    have hneg : (∑' a, Q.P a * Q.q (-a)) = ∑' a, Q.P a * Q.q a := by
      rw [← (Equiv.neg G).tsum_eq fun a => Q.P a * Q.q a]
      exact tsum_congr fun a => by rw [Equiv.neg_apply, Q.hsym]
    refine (hsF.tsum_le_tsum (fun a => ?_) hs1.summable).trans ?_
    · have h5 := mul_le_mul_of_nonneg_left (hq2 a) (Q.hP0 a)
      simp only [hF]
      nlinarith
    · rw [hs1.tsum_eq, hneg]
      nlinarith

end ArwLongrange.TreeSecond
