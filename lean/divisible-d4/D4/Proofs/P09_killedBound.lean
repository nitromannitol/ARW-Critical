-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
P09: the bound and the limit of the killed transition density (l.386-393).
-/
import D4.Pieces.Scales

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

private theorem P09_killedBound_factor (t d r : ℝ) :
    killedDensity t d r = (Real.sqrt (2 * Real.pi * t))⁻¹ *
      (Real.exp (-(d - r) ^ 2 / (2 * t)) * (1 - Real.exp (-(2 * d * r / t)))) := by
  unfold killedDensity
  have : Real.exp (-(d + r) ^ 2 / (2 * t)) =
      Real.exp (-(d - r) ^ 2 / (2 * t)) * Real.exp (-(2 * d * r / t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [this]
  ring

private theorem P09_killedBound_const {t : ℝ} (ht : 0 < t) :
    (Real.sqrt (2 * Real.pi * t))⁻¹ * (2 / t) =
      Real.sqrt (2 / Real.pi) * t ^ (-(3 : ℝ) / 2) := by
  have hpi := Real.pi_pos
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : t ^ (-(3 : ℝ) / 2) = (t * Real.sqrt t)⁻¹ := by
    rw [neg_div, Real.rpow_neg ht.le]
    congr 1
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add ht, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [h3, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
    Real.sqrt_div (by norm_num)]
  have s2 : 0 < Real.sqrt 2 := by positivity
  have sp : 0 < Real.sqrt Real.pi := by positivity
  have st : 0 < Real.sqrt t := by positivity
  field_simp
  linear_combination -h2

theorem P09_killedBound_holds : P09_killedBound := by
  constructor
  · intro t d r ht hd hr
    have hx : 0 ≤ 2 * d * r / t := by positivity
    have h1 : 0 ≤ 1 - Real.exp (-(2 * d * r / t)) :=
      sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
    have h2 : 1 - Real.exp (-(2 * d * r / t)) ≤ 2 * d * r / t := by
      have := Real.add_one_le_exp (-(2 * d * r / t))
      linarith
    have h3 : Real.exp (-(d - r) ^ 2 / (2 * t)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
    rw [P09_killedBound_factor]
    refine ⟨mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le h1), ?_⟩
    calc (Real.sqrt (2 * Real.pi * t))⁻¹ *
          (Real.exp (-(d - r) ^ 2 / (2 * t)) * (1 - Real.exp (-(2 * d * r / t))))
        ≤ (Real.sqrt (2 * Real.pi * t))⁻¹ * (1 * (2 * d * r / t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h3 h2 h1 zero_le_one) (by positivity)
      _ = ((Real.sqrt (2 * Real.pi * t))⁻¹ * (2 / t)) * (d * r) := by ring
      _ = Real.sqrt (2 / Real.pi) * d * r * t ^ (-(3 : ℝ) / 2) := by
          rw [P09_killedBound_const ht]
          ring
  · intro d r
    set l : Filter (ℝ × ℝ × ℝ) := atTop ×ˢ (𝓝 d ×ˢ 𝓝 r) with hl
    have ht : Tendsto (fun q : ℝ × ℝ × ℝ => q.1) l atTop := tendsto_fst
    have hd : Tendsto (fun q : ℝ × ℝ × ℝ => q.2.1) l (𝓝 d) :=
      tendsto_fst.comp tendsto_snd
    have hr : Tendsto (fun q : ℝ × ℝ × ℝ => q.2.2) l (𝓝 r) :=
      tendsto_snd.comp tendsto_snd
    have hdr : Tendsto (fun q : ℝ × ℝ × ℝ => 2 * q.2.1 * q.2.2) l (𝓝 (2 * d * r)) :=
      (tendsto_const_nhds.mul hd).mul hr
    set x : ℝ × ℝ × ℝ → ℝ := fun q => 2 * q.2.1 * q.2.2 / q.1 with hxdef
    have hx : Tendsto x l (𝓝 0) := hdr.div_atTop ht
    -- `t (1 - e^{-x}) → 2 d r`
    have hmain : Tendsto (fun q : ℝ × ℝ × ℝ => q.1 * (1 - Real.exp (-x q))) l
        (𝓝 (2 * d * r)) := by
      have herr : Tendsto (fun q : ℝ × ℝ × ℝ =>
          q.1 * (1 - Real.exp (-x q)) - 2 * q.2.1 * q.2.2) l (𝓝 0) := by
        have hb : Tendsto (fun q : ℝ × ℝ × ℝ => |2 * q.2.1 * q.2.2| * |x q|) l (𝓝 0) := by
          simpa using hdr.abs.mul hx.abs
        refine squeeze_zero_norm' ?_ hb
        have h1 : ∀ᶠ q in l, |x q| ≤ 1 := by
          have := hx.abs
          rw [abs_zero] at this
          exact this.eventually (ge_mem_nhds zero_lt_one)
        filter_upwards [h1, ht.eventually (eventually_gt_atTop (0 : ℝ))] with q hq hq0
        have h2 := Real.abs_exp_sub_one_sub_id_le (x := -x q) (by rwa [abs_neg])
        have h3 : 2 * q.2.1 * q.2.2 = q.1 * x q := by
          simp only [hxdef]
          field_simp
        have h4 : q.1 * (1 - Real.exp (-x q)) - 2 * q.2.1 * q.2.2 =
            -(q.1 * (Real.exp (-x q) - 1 - -x q)) := by
          rw [h3]
          ring
        rw [Real.norm_eq_abs, h4, abs_neg, abs_mul, abs_of_pos hq0, h3, abs_mul,
          abs_of_pos hq0, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hq0.le
        rw [neg_sq] at h2
        rwa [← sq_abs (x q), sq] at h2
      have := herr.add hdr
      simpa using this
    have hexp : Tendsto (fun q : ℝ × ℝ × ℝ => Real.exp (-(q.2.1 - q.2.2) ^ 2 / (2 * q.1))) l
        (𝓝 1) := by
      have : Tendsto (fun q : ℝ × ℝ × ℝ => -(q.2.1 - q.2.2) ^ 2 / (2 * q.1)) l (𝓝 0) :=
        ((hd.sub hr).pow 2).neg.div_atTop (ht.const_mul_atTop two_pos)
      have h := (Real.continuous_exp.tendsto 0).comp this
      rwa [Real.exp_zero] at h
    have hlim := (hexp.mul hmain).const_mul (Real.sqrt (2 * Real.pi))⁻¹
    have hval : (Real.sqrt (2 * Real.pi))⁻¹ * (1 * (2 * d * r)) =
        Real.sqrt (2 / Real.pi) * d * r := by
      have h := P09_killedBound_const one_pos
      rw [mul_one, Real.one_rpow, mul_one, div_one] at h
      rw [← h]
      ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop (0 : ℝ))] with q hq0
    have h1 : q.1 ^ ((3 : ℝ) / 2) = q.1 * Real.sqrt q.1 := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hq0, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have h2 : Real.sqrt (2 * Real.pi * q.1) = Real.sqrt (2 * Real.pi) * Real.sqrt q.1 :=
      Real.sqrt_mul (by positivity) _
    have s1 : 0 < Real.sqrt q.1 := Real.sqrt_pos.2 hq0
    have s2 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    rw [P09_killedBound_factor, h1, h2]
    simp only [hxdef]
    field_simp

end D4
