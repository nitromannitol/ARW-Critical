/-
Activated random walk in dimension one, section 8: the sum of the errors.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.RunningMaxima.Statements

open Filter
open scoped Topology

namespace ArwHyper.RunningMaxima

/-- The square of the logarithm is eventually a small multiple of the index. -/
private lemma EndPiece_log {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, Real.log (2 + L) ^ 2 ≤ ε * L := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 2 one_ne_zero
  have h2 : Tendsto (fun L : ℕ => 2 + (L : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  filter_upwards [(h.comp h2).eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with L hL hL1
  have hpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have e : 1 * (2 + (L : ℝ)) + -2 = L := by ring
  simp only [Function.comp_apply, e] at hL
  exact ((div_lt_iff₀ hpos).1 hL).le

/-- The number of residue classes is positive and at most a multiple of the logarithm. -/
private lemma EndPiece_classes (L : ℕ) :
    (1 : ℝ) ≤ classes L ∧ (classes L : ℝ) ≤ 20 * Real.log (2 + L) := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have h69 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hℓ : Real.log 2 ≤ Real.log (2 + L) := Real.log_le_log two_pos (by linarith)
  have hb : (1 : ℝ) ≤ Real.logb 2 (2 + L) := by
    rw [Real.logb, le_div_iff₀ h2, one_mul]
    exact hℓ
  have hlo : 12 * Real.logb 2 (2 + L) ≤ classes L := Nat.le_ceil _
  have hhi : (classes L : ℝ) < 12 * Real.logb 2 (2 + L) + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  refine ⟨by linarith, ?_⟩
  have h13 : 13 * Real.logb 2 (2 + L) ≤ 20 * Real.log (2 + L) := by
    rw [Real.logb, ← mul_div_assoc, div_le_iff₀ h2]
    nlinarith
  linarith

/-- The sum of the errors. -/
theorem EndPiece_holds : EndPiece := by
  intro κs p C c₁ hκ hp hp1 hC hc₁
  set d : ℝ := 3 * p * κs / 80 with hd
  have hd0 : 0 < d := by positivity
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  set c : ℝ := min (d / 2) (min (c₁ * Real.log 2) (Real.log 2)) with hc
  have hc0 : 0 < c := lt_min (by positivity) (lt_min (by positivity) h2)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (EndPiece_log (show 0 < d / 40 by positivity))
  refine ⟨c, 1 + 2 * C, max L₀ 2, hc0, by positivity, fun L hL => ?_⟩
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast le_trans (le_max_right _ _) hL
  have hL0 : (0 : ℝ) ≤ L := by linarith
  set ℓ := Real.log (2 + L) with hℓdef
  have hℓ2 : Real.log 2 ≤ ℓ := Real.log_le_log two_pos (by linarith)
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le h2 hℓ2
  have hsq : ℓ ^ 2 ≤ d / 40 * L := hL₀ L (le_trans (le_max_left _ _) hL)
  obtain ⟨hK1, hK2⟩ := EndPiece_classes L
  rw [← hℓdef] at hK2
  have hK0 : (0 : ℝ) < classes L := by linarith
  set E : ℝ := Real.exp (-(c * L / ℓ)) with hE
  have hbound : ∀ b : ℝ, c * L / ℓ ≤ b → Real.exp (-b) ≤ E := fun b hb =>
    Real.exp_le_exp.2 (neg_le_neg hb)
  have hcl : c * L / ℓ * Real.log 2 ≤ c * L := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hℓ0]
    exact mul_le_mul_of_nonneg_left hℓ2 (by positivity)
  have hfirst : (classes L : ℝ) * (1 - p) ^ ((⌈3 * κs * L / 4⌉₊ : ℝ) / classes L) ≤ E := by
    set x : ℝ := (⌈3 * κs * L / 4⌉₊ : ℝ) / classes L with hx
    have hx0 : 0 ≤ x := by positivity
    have h1 : (1 - p) ^ x ≤ Real.exp (-(p * x)) := by
      have hbase : 1 - p ≤ Real.exp (-p) := by
        have := Real.add_one_le_exp (-p)
        linarith
      refine (Real.rpow_le_rpow (by linarith) hbase hx0).trans_eq ?_
      rw [← Real.exp_mul, neg_mul]
    have h3 : 3 * κs * L / 80 / ℓ ≤ x := by
      have h4 : 3 * κs * L / 4 ≤ (⌈3 * κs * L / 4⌉₊ : ℝ) := Nat.le_ceil _
      have e : 3 * κs * L / 80 / ℓ = 3 * κs * L / 4 / (20 * ℓ) := by
        field_simp
        ring
      rw [e, hx]
      exact div_le_div₀ (Nat.cast_nonneg _) h4 hK0 hK2
    have h5 : d * L / ℓ ≤ p * x := by
      have e : d * L / ℓ = p * (3 * κs * L / 80 / ℓ) := by
        rw [hd]
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_left h3 hp.le
    have h6 : Real.log (20 * ℓ) ≤ d * L / ℓ / 2 := by
      refine (Real.log_le_self (by positivity)).trans ?_
      rw [div_div, le_div_iff₀ (by positivity)]
      nlinarith
    have h7 : (classes L : ℝ) ≤ Real.exp (d * L / ℓ / 2) := by
      refine hK2.trans ?_
      rw [← Real.exp_log (show 0 < 20 * ℓ by positivity)]
      exact Real.exp_le_exp.2 h6
    have h8 : (1 - p) ^ x ≤ Real.exp (-(d * L / ℓ)) :=
      h1.trans (Real.exp_le_exp.2 (neg_le_neg h5))
    refine (mul_le_mul h7 h8 (Real.rpow_nonneg (by linarith) _) (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    have e : d * L / ℓ / 2 + -(d * L / ℓ) = -(d * L / ℓ / 2) := by ring
    rw [e]
    refine hbound _ ?_
    have h9 : c * L ≤ d / 2 * L := mul_le_mul_of_nonneg_right (min_le_left _ _) hL0
    have e2 : d * L / ℓ / 2 = d / 2 * L / ℓ := by ring
    rw [e2]
    gcongr
  have hsecond : C * L * Real.exp (-(L : ℝ) ^ 2) ≤ C * E := by
    have h1 : (L : ℝ) * Real.exp (-(L : ℝ) ^ 2) ≤ E := by
      have h3 : (L : ℝ) ≤ Real.exp L := by
        have := Real.add_one_le_exp (L : ℝ)
        linarith
      refine (mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)).trans ?_
      rw [← Real.exp_add]
      have e : (L : ℝ) + -(L : ℝ) ^ 2 = -((L : ℝ) ^ 2 - L) := by ring
      rw [e]
      refine hbound _ ?_
      have h4 : c * L / ℓ ≤ L := by
        rw [div_le_iff₀ hℓ0]
        have : c ≤ ℓ := le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) hℓ2
        nlinarith
      nlinarith
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hC.le
  have hthird : C * Real.exp (-(c₁ * L)) ≤ C * E := by
    refine mul_le_mul_of_nonneg_left (hbound _ ?_) hC.le
    have h3 : c ≤ c₁ * Real.log 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have h4 : c ≤ c₁ * ℓ := h3.trans (mul_le_mul_of_nonneg_left hℓ2 hc₁.le)
    rw [div_le_iff₀ hℓ0]
    calc c * L ≤ c₁ * ℓ * L := mul_le_mul_of_nonneg_right h4 hL0
      _ = c₁ * L * ℓ := by ring
  calc _ ≤ E + C * E + C * E := add_le_add (add_le_add hfirst hsecond) hthird
    _ = (1 + 2 * C) * E := by ring

end ArwHyper.RunningMaxima
