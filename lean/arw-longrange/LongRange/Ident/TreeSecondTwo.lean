/-
The count behind `TreeSecondPiece`: the two children of one vertex together.
-/
import LongRange.Ident.TreeSecondPair

namespace ArwLongrange.TreeSecond

open ArwLongrange ArwLongrange.TreeVisits

set_option linter.unusedSectionVars false

variable {G : Type} [AddCommGroup G] [DecidableEq G] (Q : Par G)

/-! ## The two children together -/

/-- The sum of `W` over the children of `v`. -/
noncomputable def Par.kidSum (v : ℕ) (T : ℕ → TCell G) : ℝ :=
  (if 1 ≤ ((T v).kids : ℕ) then Q.W (T v).bit (T (2 * v)) else 0)
    + (if 2 ≤ ((T v).kids : ℕ) then Q.W (T v).bit (T (2 * v + 1)) else 0)

/-- The leading value of the sum over `k` children. -/
noncomputable def Par.Z (y : G) (rb β : Bool) (k : ℕ) : ℝ :=
  k * (Q.A β + Q.P y * Q.g rb) - (if k = 2 then Q.pi else 0)

lemma bdd_kidSum (v : ℕ) : IsBdd (Q.kidSum v) := by
  refine ⟨20, fun T => ?_⟩
  rw [Real.norm_eq_abs, show (20 : ℝ) = 10 + 10 by norm_num]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> split_ifs
  all_goals first | exact abs_W Q _ _ | norm_num

lemma vis_congr {t : ℕ → TCell G} {m : ℕ} {g g' : (ℕ → TCell G) → ℝ}
    (hu : ∀ c, g (Function.update t m c) = g' (Function.update t m c)) (ht : g t = g' t) :
    Q.vis m g t = Q.vis m g' t :=
  visitW_congr m t hu ht

lemma mean_g : Q.s * Q.g true + (1 - Q.s) * Q.g false = -1 := by
  simp only [Par.g, Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero]
  ring

/-- **The visits to the children of `v`.** The root is at a step `-posOf t v` from `v`; `z₁`, `z₂`,
`z₃` are the steps to the other earlier vertices which are neither parent nor sibling. -/
lemma pair_bound (t : ℕ → TCell G) {v : ℕ} (hv : 1 ≤ v) (hpv : Present t v) (rb : Bool)
    (z₁ z₂ z₃ : G)
    (H0 : 1 ≤ ((t v).kids : ℕ) → ∀ x, x ≠ z₁ → x ≠ z₂ → x ≠ z₃ → x ≠ 0 →
      rd t (2 * v) x = if x = -(posOf t v) then some rb else none)
    (H1 : 2 ≤ ((t v).kids : ℕ) → ∀ (c : TCell G) x, x ≠ z₁ → x ≠ z₂ → x ≠ z₃ → x ≠ 0 →
      rd (Function.update t (2 * v) c) (2 * v + 1) x
        = if x = c.step then some c.bit else if x = -(posOf t v) then some rb else none) :
    |Q.vis (2 * v) (Q.vis (2 * v + 1) (Q.kidSum v)) t
        - Q.Z (posOf t v) rb (t v).bit ((t v).kids : ℕ)|
      ≤ 40 * (Q.P z₁ + Q.P z₂ + Q.P z₃) + 7 * Q.δ * Q.P (posOf t v) + 3 * Q.pi * Q.δ := by
  set y := posOf t v with hy
  set β := (t v).bit with hβ
  have hZ : 0 ≤ Q.P z₁ + Q.P z₂ + Q.P z₃ :=
    add_nonneg (add_nonneg (Q.hP0 _) (Q.hP0 _)) (Q.hP0 _)
  have hPy := Q.hP0 y
  have hPyd := Q.hδ y
  have hpi := pi_nonneg Q
  have hpid := pi_le Q
  have hd : 0 ≤ Q.δ := hPy.trans hPyd
  have hyy : Q.P y * (Q.P y + Q.pi) ≤ 2 * Q.δ * Q.P y := by
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hPyd hpid) hPy]
  have hdy : 0 ≤ Q.δ * Q.P y := mul_nonneg hd hPy
  have hpd : 0 ≤ Q.pi * Q.δ := mul_nonneg hpi hd
  have hv0 : ∀ (T : ℕ → TCell G) (c : TCell G),
      Function.update T (2 * v) c v = T v := fun T c => Function.update_of_ne (by omega) _ _
  have hv1 : ∀ (T : ℕ → TCell G) (c : TCell G),
      Function.update T (2 * v + 1) c v = T v := fun T c => Function.update_of_ne (by omega) _ _
  have h01 : ∀ (T : ℕ → TCell G) (c : TCell G),
      Function.update T (2 * v + 1) c (2 * v) = T (2 * v) :=
    fun T c => Function.update_of_ne (by omega) _ _
  have hp1 : ∀ c : TCell G, Present (Function.update t (2 * v) c) (2 * v + 1)
      ↔ 1 < ((t v).kids : ℕ) := fun c => by
    rw [present_update t c (by omega), present_child t hv (by norm_num : 1 < 2)]
    exact and_iff_right hpv
  have hk3 := (t v).kids.isLt
  obtain hk | hk | hk : ((t v).kids : ℕ) = 0 ∨ ((t v).kids : ℕ) = 1 ∨ ((t v).kids : ℕ) = 2 := by
    omega
  · have h0 : ∀ T : ℕ → TCell G, T v = t v → Q.kidSum v T = 0 := fun T hT => by
      simp [Par.kidSum, hT, hk]
    have hin : ∀ T : ℕ → TCell G, T v = t v → Q.vis (2 * v + 1) (Q.kidSum v) T = 0 :=
      fun T hT => by
        rw [vis_keep Q fun c => by rw [h0 T hT, h0 _ ((hv1 T c).trans hT)], h0 T hT]
    have e : Q.vis (2 * v) (Q.vis (2 * v + 1) (Q.kidSum v)) t = 0 := by
      rw [vis_keep Q fun c => by rw [hin t rfl, hin _ (hv0 t c)], hin t rfl]
    rw [e, hk]
    simp only [Par.Z, Nat.cast_zero, zero_mul, show (0 : ℕ) ≠ 2 by norm_num, ite_false,
      sub_self, abs_zero]
    nlinarith
  · have hpm : Present t (2 * v) :=
      (present_child t hv (c := 0) (by norm_num)).2 ⟨hpv, by omega⟩
    have hna : ∀ c : TCell G, ¬Present (Function.update t (2 * v) c) (2 * v + 1) := fun c => by
      rw [hp1]
      omega
    have hna0 : ¬Present t (2 * v + 1) := by
      rw [present_child t hv (by norm_num : 1 < 2)]
      omega
    have e : Q.vis (2 * v) (Q.vis (2 * v + 1) (Q.kidSum v)) t
        = ∑' x, Q.P x * Q.val β x (rd t (2 * v) x) := by
      rw [vis_congr Q (g' := Q.kidSum v) (fun c => vis_absent Q (hna c) _) (vis_absent Q hna0 _),
        vis_present Q hpm]
      refine tsum_congr fun x => ?_
      have : ∀ b n k, Q.kidSum v (Function.update t (2 * v) ⟨x, b, n, k⟩)
          = Q.W β ⟨x, b, n, k⟩ := fun b n k => by
        simp [Par.kidSum, hv0, hk, hβ]
      simp only [this, Par.val]
    have B1 := sum_replace Q β (o := rd t (2 * v))
      (o' := fun x => if x = -y then some rb else none) (H0 (by omega))
    have B2 := sum_first Q y rb β
    rw [e, hk]
    have eZ : Q.Z y rb β 1 = Q.A β + Q.P y * Q.g rb := by simp [Par.Z]
    rw [eZ]
    refine (abs_sub_le _ (∑' x, Q.P x * Q.val β x (if x = -y then some rb else none)) _).trans ?_
    nlinarith
  · have hpm : Present t (2 * v) :=
      (present_child t hv (c := 0) (by norm_num)).2 ⟨hpv, by omega⟩
    set S : (ℕ → TCell G) → ℝ := fun T => ∑' x, Q.P x * Q.val β x (rd T (2 * v + 1) x) with hS
    have hin : ∀ T : ℕ → TCell G, T v = t v → Present T (2 * v + 1) →
        Q.vis (2 * v + 1) (Q.kidSum v) T = Q.W β (T (2 * v)) + S T := fun T hT hpT => by
      rw [vis_present Q hpT]
      have : ∀ x, (Q.P x * Q.av (rd T (2 * v + 1) x) fun b n k =>
            Q.kidSum v (Function.update T (2 * v + 1) ⟨x, b, n, k⟩))
          = Q.P x * Q.W β (T (2 * v)) + Q.P x * Q.val β x (rd T (2 * v + 1) x) := fun x => by
        have e : ∀ b n k, Q.kidSum v (Function.update T (2 * v + 1) ⟨x, b, n, k⟩)
            = Q.W β (T (2 * v)) + Q.W β ⟨x, b, n, k⟩ := fun b n k => by
          simp [Par.kidSum, hv1, hT, hk, hβ]
        simp only [e, av_add, av_const, Par.val, mul_add]
      rw [tsum_congr this, (Q.hP.summable.mul_right _).tsum_add (sum_val Q β _), tsum_mul_right,
        Q.hP.tsum_eq, one_mul]
    set M : G → ℝ := fun x => Q.A β + Q.P y * Q.g rb - Q.P x with hM
    set a : G → ℝ := fun x => Q.av (rd t (2 * v) x) fun b n k =>
      S (Function.update t (2 * v) ⟨x, b, n, k⟩) with ha
    set Zz := Q.P z₁ + Q.P z₂ + Q.P z₃ with hZz
    set e' : G → ℝ := fun x => 20 * Zz + Q.P y * (Q.P y + Q.pi) + Q.P x * (Q.δ + Q.pi)
      + (if x = -y then 2 * Q.P y else 0) with he'
    have hSb : ∀ T, |S T| ≤ 10 := fun T => by
      have h := tsum_of_norm_bounded (f := fun x => Q.P x * Q.val β x (rd T (2 * v + 1) x))
        (Q.hP.mul_right 10) fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Q.hP0 x)]
          exact mul_le_mul_of_nonneg_left (abs_val Q _ _ _) (Q.hP0 x)
      rwa [Real.norm_eq_abs, one_mul] at h
    have hab : ∀ x, |a x| ≤ 10 := fun x => av_abs Q _ fun _ _ _ => hSb _
    have hsa : Summable fun x => Q.P x * a x := sum_P Q hab
    have eF : Q.vis (2 * v) (Q.vis (2 * v + 1) (Q.kidSum v)) t
        = (∑' x, Q.P x * Q.val β x (rd t (2 * v) x)) + ∑' x, Q.P x * a x := by
      rw [vis_present Q hpm, ← (sum_val Q β _).tsum_add hsa]
      refine tsum_congr fun x => ?_
      have : ∀ b n k, Q.vis (2 * v + 1) (Q.kidSum v) (Function.update t (2 * v) ⟨x, b, n, k⟩)
          = Q.W β ⟨x, b, n, k⟩ + S (Function.update t (2 * v) ⟨x, b, n, k⟩) := fun b n k => by
        rw [hin _ (hv0 _ _) ((hp1 _).2 (by omega)), Function.update_self]
      simp only [this, av_add, ha, Par.val, mul_add]
    have hae : ∀ x, |a x - M x| ≤ e' x := fun x => by
      have hb : Q.av (rd t (2 * v) x) (fun b _ _ => Q.A β + Q.P y * Q.g rb + Q.P x * Q.g b)
          = M x := by
        rw [av_bit Q _ fun b => Q.A β + Q.P y * Q.g rb + Q.P x * Q.g b]
        simp only [hM]
        linear_combination Q.P x * mean_g Q
      rw [← hb]
      refine av_abs_sub Q _ fun b n k => ?_
      have B1 := sum_replace Q β (o := rd (Function.update t (2 * v) ⟨x, b, n, k⟩) (2 * v + 1))
        (o' := fun x' => if x' = x then some b else if x' = -y then some rb else none)
        (H1 (by omega) ⟨x, b, n, k⟩)
      have B2 := sum_second Q y x rb β b
      have B3 : Q.P x * (Q.P x + Q.pi) ≤ Q.P x * (Q.δ + Q.pi) :=
        mul_le_mul_of_nonneg_left (by linarith [Q.hδ x]) (Q.hP0 x)
      refine (abs_sub_le _ (∑' x', Q.P x' * Q.val β x'
        (if x' = x then some b else if x' = -y then some rb else none)) _).trans ?_
      simp only [he']
      linarith
    have hF2 : |(∑' x, Q.P x * a x) - (Q.A β + Q.P y * Q.g rb - Q.pi)|
        ≤ 20 * Zz + Q.P y * (Q.P y + Q.pi) + Q.pi * (Q.δ + Q.pi) + Q.P (-y) * (2 * Q.P y) := by
      have hM' : HasSum (fun x => Q.P x * M x) (Q.A β + Q.P y * Q.g rb - Q.pi) := by
        have h := (Q.hP.mul_right (Q.A β + Q.P y * Q.g rb)).sub (summable_sq Q).hasSum
        rw [one_mul] at h
        exact h.congr_fun fun x => by simp only [hM]; ring
      have he : HasSum (fun x => Q.P x * e' x)
          (20 * Zz + Q.P y * (Q.P y + Q.pi) + Q.pi * (Q.δ + Q.pi) + Q.P (-y) * (2 * Q.P y)) := by
        have h := ((Q.hP.mul_right (20 * Zz + Q.P y * (Q.P y + Q.pi))).add
          ((summable_sq Q).hasSum.mul_right (Q.δ + Q.pi))).add
          (hasSum_ite_eq (-y) (Q.P (-y) * (2 * Q.P y)))
        rw [one_mul] at h
        refine h.congr_fun fun x => ?_
        by_cases hx : x = -y
        · simp only [he', hx, ite_true]
          ring
        · simp only [he', ite_eq_right hx]
          ring
      rw [← hM'.tsum_eq, ← hsa.tsum_sub hM'.summable, ← Real.norm_eq_abs]
      refine tsum_of_norm_bounded he fun x => ?_
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (Q.hP0 x)]
      exact mul_le_mul_of_nonneg_left (hae x) (Q.hP0 x)
    have B1 := sum_replace Q β (o := rd t (2 * v))
      (o' := fun x => if x = -y then some rb else none) (H0 (by omega))
    have B2 := sum_first Q y rb β
    have hF1 : |(∑' x, Q.P x * Q.val β x (rd t (2 * v) x)) - (Q.A β + Q.P y * Q.g rb)|
        ≤ 20 * Zz + Q.P y * (Q.P y + Q.pi) :=
      (abs_sub_le _ (∑' x, Q.P x * Q.val β x (if x = -y then some rb else none)) _).trans
        (add_le_add B1 B2)
    have eZ : Q.Z y rb β 2 = (Q.A β + Q.P y * Q.g rb) + (Q.A β + Q.P y * Q.g rb - Q.pi) := by
      simp only [Par.Z, ite_true, Nat.cast_ofNat]
      ring
    have h3 : Q.P (-y) * (2 * Q.P y) ≤ 2 * Q.δ * Q.P y := by
      rw [Q.hsym]
      nlinarith [mul_le_mul_of_nonneg_left hPyd hPy]
    have h4 : Q.pi * (Q.δ + Q.pi) ≤ 2 * Q.pi * Q.δ := by
      nlinarith [mul_le_mul_of_nonneg_left hpid hpi]
    rw [eF, hk, eZ, add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add hF1 hF2).trans ?_)
    nlinarith

end ArwLongrange.TreeSecond
