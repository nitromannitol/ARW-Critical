import StoredChipsShape.Claims
import ArwPoint.ProfileSolves

/-!
Facts on the radial profile `F` (S l.67-71, 387-391): it is nonnegative and tends to infinity at the
origin for `d ≥ 2`; for `d = 1` it is `(r - |x|)_+^2 / (2 r)` and solves the singular equation on
the line, by two integrations by parts on each of the intervals `[-r, 0]` and `[0, r]`.
-/

open MeasureTheory Filter
open scoped Classical Topology
open StoredChips.Shape

namespace HeightStacks.Shape

lemma ballVol_pos (d : ℕ) : 0 < ballVol d :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Pt d) one_pos).ne'
    measure_ball_lt_top.ne

lemma radius_pos (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) : 0 < radius d ρ :=
  Real.rpow_pos_of_pos (mul_pos (ballVol_pos d) hρ) _

lemma profile_nonneg {d : ℕ} {ρ : ℝ} (x : Pt d) : 0 ≤ profile d ρ x := by
  unfold profile
  split_ifs with h
  · refine mul_nonneg (div_nonneg zero_le_two (ballVol_pos d).le)
      (intervalIntegral.integral_nonneg h.le fun t ht => ?_)
    have ht0 : 0 ≤ t := (norm_nonneg x).trans ht.1
    rcases ht0.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, sub_zero]
      exact zpow_nonneg le_rfl _
    · have e : t ^ ((1 : ℤ) - d) = t * (t ^ d)⁻¹ := by
        rw [zpow_sub₀ h0.ne', zpow_one, zpow_natCast, div_eq_mul_inv]
      rw [e, ← mul_sub]
      exact mul_nonneg ht0
        (sub_nonneg.2 (inv_anti₀ (pow_pos h0 d) (pow_le_pow_left₀ ht0 ht.2 d)))
  · exact le_rfl

/-! ### The pole for `d ≥ 2` -/

/-- For `|x| < r` the profile is at least a multiple of `log (r / |x|)` minus a constant. -/
private lemma profile_lower {k : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {x : Pt (k + 2)} (hx : x ≠ 0)
    (hxr : ‖x‖ < radius (k + 2) ρ) :
    2 / ballVol (k + 2) * ((radius (k + 2) ρ ^ k)⁻¹ *
        (Real.log (radius (k + 2) ρ) - Real.log ‖x‖)
      - radius (k + 2) ρ * (radius (k + 2) ρ ^ (k + 2))⁻¹ * radius (k + 2) ρ)
      ≤ profile (k + 2) ρ x := by
  have e0 : profile (k + 2) ρ x = 2 / ballVol (k + 2) * ∫ t in ‖x‖..radius (k + 2) ρ,
      (t ^ ((1 : ℤ) - ((k + 2 : ℕ) : ℤ)) - t * (radius (k + 2) ρ ^ (k + 2))⁻¹) := by
    unfold profile
    exact ite_eq_left hxr
  have hr : 0 < radius (k + 2) ρ := radius_pos (k + 2) hρ
  rw [e0]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_two (ballVol_pos _).le)
  generalize radius (k + 2) ρ = r at hr hxr ⊢
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h0 : (0 : ℝ) ∉ Set.uIcc ‖x‖ r := Set.notMem_uIcc_of_lt hx0 hr
  have hc : 0 ≤ r * (r ^ (k + 2))⁻¹ := by positivity
  have i0 : IntervalIntegrable (fun t : ℝ => (r ^ k)⁻¹ * t⁻¹) volume ‖x‖ r :=
    (continuousOn_const.mul (continuousOn_inv₀.mono fun t ht =>
      ne_of_mem_of_not_mem ht h0)).intervalIntegrable
  have i1 : IntervalIntegrable (fun t : ℝ => (r ^ k)⁻¹ * t⁻¹ - r * (r ^ (k + 2))⁻¹)
      volume ‖x‖ r := i0.sub intervalIntegrable_const
  have i2 : IntervalIntegrable
      (fun t : ℝ => t ^ ((1 : ℤ) - ((k + 2 : ℕ) : ℤ)) - t * (r ^ (k + 2))⁻¹) volume ‖x‖ r :=
    (intervalIntegral.intervalIntegrable_zpow (Or.inr h0)).sub
      ((continuous_id.mul continuous_const).intervalIntegrable _ _)
  have hm : ∀ t ∈ Set.Icc ‖x‖ r, (r ^ k)⁻¹ * t⁻¹ - r * (r ^ (k + 2))⁻¹
      ≤ t ^ ((1 : ℤ) - ((k + 2 : ℕ) : ℤ)) - t * (r ^ (k + 2))⁻¹ := by
    intro t ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    have e : t ^ ((1 : ℤ) - ((k + 2 : ℕ) : ℤ)) = (t ^ k)⁻¹ * t⁻¹ := by
      rw [show (1 : ℤ) - ((k + 2 : ℕ) : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
        zpow_natCast, pow_succ, mul_inv]
    have a : (r ^ k)⁻¹ * t⁻¹ ≤ (t ^ k)⁻¹ * t⁻¹ :=
      mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos ht0 k) (pow_le_pow_left₀ ht0.le ht.2 k))
        (inv_nonneg.2 ht0.le)
    have b : t * (r ^ (k + 2))⁻¹ ≤ r * (r ^ (k + 2))⁻¹ :=
      mul_le_mul_of_nonneg_right ht.2 (by positivity)
    rw [e]
    linarith
  have h1 := intervalIntegral.integral_mono_on hxr.le i1 i2 hm
  have e2 : ∫ t in ‖x‖..r, ((r ^ k)⁻¹ * t⁻¹ - r * (r ^ (k + 2))⁻¹)
      = (r ^ k)⁻¹ * (Real.log r - Real.log ‖x‖) - (r - ‖x‖) * (r * (r ^ (k + 2))⁻¹) := by
    rw [intervalIntegral.integral_sub i0 intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_inv_of_pos hx0 hr,
      intervalIntegral.integral_const, Real.log_div hr.ne' hx0.ne', smul_eq_mul]
  rw [e2] at h1
  have h2 : 0 ≤ ‖x‖ * (r * (r ^ (k + 2))⁻¹) := mul_nonneg hx0.le hc
  linarith

/-- For `d ≥ 2` the profile tends to infinity at the origin. -/
lemma profile_tendsto (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (profile (k + 2) ρ) (𝓝[≠] 0) atTop := by
  have hr : 0 < radius (k + 2) ρ := radius_pos (k + 2) hρ
  have hlog : Tendsto (fun x : Pt (k + 2) => Real.log ‖x‖) (𝓝[≠] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  have h1 := tendsto_atTop_add_const_left _ (Real.log (radius (k + 2) ρ))
    (tendsto_neg_atBot_atTop.comp hlog)
  have h2 := tendsto_atTop_add_const_right _
    (-(radius (k + 2) ρ * (radius (k + 2) ρ ^ (k + 2))⁻¹ * radius (k + 2) ρ))
    (h1.const_mul_atTop (inv_pos.2 (pow_pos hr k)))
  refine tendsto_atTop_mono' _ ?_
    (h2.const_mul_atTop (div_pos two_pos (ballVol_pos (k + 2))))
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : Pt (k + 2)) hr)] with x hx hxr
  refine le_of_eq_of_le ?_ (profile_lower hρ hx (mem_ball_zero_iff.1 hxr))
  simp only [Function.comp_apply]
  ring

/-! ### The line -/

lemma ballVol_one : ballVol 1 = 2 := by
  have h : Real.Gamma (((1 : ℕ) : ℝ) / 2 + 1) = √Real.pi / 2 := by
    rw [Nat.cast_one, Real.Gamma_add_one (s := 1 / 2) (by norm_num), Real.Gamma_one_half_eq]
    ring
  have h0 : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [ballVol, EuclideanSpace.volume_ball, Fintype.card_fin, h, pow_one, pow_one,
    ENNReal.ofReal_one, one_mul, ENNReal.toReal_ofReal (by positivity), div_div_cancel₀ h0]

lemma radius_one (ρ : ℝ) : radius 1 ρ = (2 * ρ)⁻¹ := by
  rw [radius, ballVol_one, Nat.cast_one, inv_one, Real.rpow_neg_one]

lemma profile_one {ρ : ℝ} (hρ : 0 < ρ) (x : Pt 1) :
    profile 1 ρ x = max (radius 1 ρ - ‖x‖) 0 ^ 2 / (2 * radius 1 ρ) := by
  have hr : 0 < radius 1 ρ := radius_pos 1 hρ
  unfold profile
  generalize radius 1 ρ = r at hr ⊢
  split_ifs with h
  · have e0 : ∫ t in ‖x‖..r, (t ^ ((1 : ℤ) - ((1 : ℕ) : ℤ)) - t * (r ^ 1)⁻¹)
        = ∫ t in ‖x‖..r, (1 - t * r⁻¹) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [Nat.cast_one, sub_self, zpow_zero, pow_one]
    have e : ∫ t in ‖x‖..r, (t ^ ((1 : ℤ) - ((1 : ℕ) : ℤ)) - t * (r ^ 1)⁻¹)
        = (r - ‖x‖) - (r ^ 2 - ‖x‖ ^ 2) / 2 * r⁻¹ := by
      rw [e0, intervalIntegral.integral_sub intervalIntegrable_const
          ((by fun_prop : Continuous fun t : ℝ => t * r⁻¹).intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_id,
        smul_eq_mul, mul_one]
    rw [e, ballVol_one, max_eq_left (sub_nonneg.2 h.le), eq_div_iff (by positivity)]
    have hr1 : r⁻¹ * r = 1 := inv_mul_cancel₀ hr.ne'
    linear_combination (-(r ^ 2 - ‖x‖ ^ 2)) * hr1
  · rw [max_eq_right (sub_nonpos.2 (not_lt.1 h)), zero_pow two_ne_zero, zero_div]

lemma profile_one_pos {ρ : ℝ} (hρ : 0 < ρ) (x : Pt 1) :
    0 < profile 1 ρ x ↔ ‖x‖ < radius 1 ρ := by
  have hr : 0 < radius 1 ρ := radius_pos 1 hρ
  rw [profile_one hρ]
  constructor
  · intro h
    by_contra h'
    rw [max_eq_right (sub_nonpos.2 (not_lt.1 h')), zero_pow two_ne_zero, zero_div] at h
    exact lt_irrefl _ h
  · intro h
    have h1 : 0 < max (radius 1 ρ - ‖x‖) 0 := lt_max_of_lt_left (sub_pos.2 h)
    exact div_pos (pow_pos h1 2) (mul_pos two_pos hr)

lemma profile_one_continuous {ρ : ℝ} (hρ : 0 < ρ) : Continuous (profile 1 ρ) := by
  rw [show profile 1 ρ = fun x => max (radius 1 ρ - ‖x‖) 0 ^ 2 / (2 * radius 1 ρ) from
    funext (profile_one hρ)]
  exact (((continuous_const.sub continuous_norm).max continuous_const).pow 2).div_const _

end HeightStacks.Shape
