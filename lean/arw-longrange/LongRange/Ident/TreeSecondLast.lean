/-
The last step of `TreeSecondPiece`: the value of the closed forms at the root is the reciprocal of
the expansion of the statement, up to `O(π δ)`.
-/
import LongRange.Ident.TreeSecondState

namespace ArwLongrange.TreeSecond

open ArwLongrange ArwLongrange.StageB

set_option linter.unusedSectionVars false

variable {G : Type} [AddCommGroup G] [DecidableEq G] (Q : Par G)

lemma conv_one : convPow Q.P 1 = Q.P := by
  funext x
  show ∑' y, Q.P y * (if x - y = 0 then (1 : ℝ) else 0) = Q.P x
  rw [tsum_eq_single x fun y hy => by simp [sub_eq_zero, hy.symm]]
  simp

lemma q_conv (u : G) : convPow Q.P 2 (-u) = Q.q u := by
  show ∑' y, Q.P y * convPow Q.P 1 (-u - y) = _
  rw [conv_one]
  exact tsum_congr fun x => by rw [← Q.hsym (x + u), neg_add']; congr 2; abel

lemma pi_conv : convPow Q.P 2 0 = Q.pi := by
  rw [← neg_zero, q_conv Q 0]
  exact tsum_congr fun x => by rw [add_zero]

/-- The closed form at the root, averaged over the root. -/
lemma root_value :
    Q.av none (fun b _ k => Q.W true ⟨0, b, true, k⟩) = Q.d + Q.pi * Q.cst := by
  have h := av_none Q true (0 : G)
  rw [Q.hz, mul_zero, zero_mul, add_zero] at h
  exact h

/-- The correction of the root value relative to `1 / (1 - p)`. -/
private noncomputable def Par.x : ℝ := Q.p ^ 2 * (1 + Q.s * (1 - Q.s) * Q.d)

private lemma x_bounds : 0 ≤ Q.x ∧ Q.x ≤ 1 / 40 := by
  have hsu0 : 0 ≤ Q.s * (1 - Q.s) := mul_nonneg Q.hs0 (by linarith [Q.hs1])
  have hsu : Q.s * (1 - Q.s) ≤ 1 / 4 := by nlinarith [sq_nonneg (Q.s - 1 / 2)]
  have h5 : 0 ≤ Q.s * (1 - Q.s) * Q.d := mul_nonneg hsu0 (d_nonneg Q)
  refine ⟨mul_nonneg (sq_nonneg _) (by linarith), ?_⟩
  have h2 : Q.p ^ 2 ≤ 1 / 64 := by nlinarith [Q.hp0, Q.hp1]
  have h4 : Q.s * (1 - Q.s) * Q.d ≤ 1 / 4 * (8 / 7) :=
    mul_le_mul hsu (d_le Q) (d_nonneg Q) (by norm_num)
  exact (mul_le_mul h2 (add_le_add le_rfl h4) (by linarith) (by norm_num)).trans (by norm_num)

private lemma value_eq : Q.d + Q.pi * Q.cst = Q.d * (1 - Q.pi * Q.x) := by
  simp only [Par.cst, Par.x]
  ring

private lemma pi_x (hδ : Q.δ ≤ 1) : 0 ≤ Q.pi * Q.x ∧ Q.pi * Q.x ≤ 1 / 40 := by
  obtain ⟨hx0, hx1⟩ := x_bounds Q
  refine ⟨mul_nonneg (pi_nonneg Q) hx0, ?_⟩
  have := mul_le_mul ((pi_le Q).trans hδ) hx1 hx0 zero_le_one
  linarith

lemma value_ge (hδ : Q.δ ≤ 1) : 1 / 2 ≤ Q.d + Q.pi * Q.cst := by
  have hd1 : 1 ≤ Q.d := by
    have := d_mul Q
    nlinarith [mul_nonneg Q.hp0 (d_nonneg Q)]
  have h := (pi_x Q hδ).2
  rw [value_eq]
  nlinarith [mul_le_mul hd1 (show 39 / 40 ≤ 1 - Q.pi * Q.x by linarith) (by norm_num)
    (d_nonneg Q)]

/-- **The last step**: the terms of the closed form are those of the statement. -/
lemma last_step (lam : ℝ) (hs : Q.s = sOf lam) (hδ : Q.δ ≤ 1) (Ts : ℝ)
    (hTs : Ts = Q.av none fun b _ k => Q.W true ⟨0, b, true, k⟩) :
    |1 / Ts - ((1 - Q.p) * (1 + (1 + sOf lam * uOf lam) * Q.p ^ 2 * convPow Q.P 2 0)
      + sOf lam * uOf lam * Q.p ^ 3 * convPow Q.P 2 0)| ≤ Q.pi * Q.δ := by
  obtain ⟨hpix0, hpix⟩ := pi_x Q hδ
  obtain ⟨hx0, hx1⟩ := x_bounds Q
  have hpi0 : 0 ≤ Q.pi := pi_nonneg Q
  have hpiδ : Q.pi ≤ Q.δ := pi_le Q
  have hδ0 : 0 ≤ Q.δ := hpi0.trans hpiδ
  have hp1 : (0 : ℝ) < 1 - Q.p := by linarith [Q.hp1]
  have h1x : 0 < 1 - Q.pi * Q.x := by linarith
  have ed : Q.d = (1 - Q.p)⁻¹ := rfl
  have eR : (1 - Q.p) * (1 + (1 + sOf lam * uOf lam) * Q.p ^ 2 * convPow Q.P 2 0)
      + sOf lam * uOf lam * Q.p ^ 3 * convPow Q.P 2 0 = (1 - Q.p) * (1 + Q.pi * Q.x) := by
    rw [pi_conv, uOf, ← hs, Par.x, ed]
    have := hp1.ne'
    field_simp
    ring
  have eI : 1 / Ts - (1 - Q.p) * (1 + Q.pi * Q.x)
      = (1 - Q.p) * (Q.pi * Q.x) ^ 2 / (1 - Q.pi * Q.x) := by
    rw [hTs, root_value, value_eq, ed]
    have := h1x.ne'
    have := hp1.ne'
    field_simp
    ring
  rw [eR, eI, abs_of_nonneg (div_nonneg (mul_nonneg hp1.le (sq_nonneg _)) h1x.le),
    div_le_iff₀ h1x]
  have h2 : (Q.pi * Q.x) ^ 2 ≤ Q.pi * Q.δ * (1 / 1600) := by
    have a : Q.x ^ 2 ≤ 1 / 1600 :=
      (pow_le_pow_left₀ hx0 hx1 2).trans (by norm_num)
    have b : Q.pi ^ 2 ≤ Q.pi * Q.δ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hpiδ hpi0
    rw [mul_pow]
    exact mul_le_mul b a (sq_nonneg _) (mul_nonneg hpi0 hδ0)
  have h3' : (1 - Q.p) * (Q.pi * Q.x) ^ 2 ≤ (Q.pi * Q.x) ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (by linarith [Q.hp0])
  have h4 := mul_le_mul_of_nonneg_left (show 39 / 40 ≤ 1 - Q.pi * Q.x by linarith)
    (mul_nonneg hpi0 hδ0)
  linarith [mul_nonneg hpi0 hδ0]

end ArwLongrange.TreeSecond
