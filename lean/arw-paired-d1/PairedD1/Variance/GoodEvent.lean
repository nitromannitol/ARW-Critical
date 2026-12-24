import PairedD1.Common.ModelMeasure
import PairedD1.Variance.Statements

/-!
The good event of section 9 (`hyperuniformity:eq:good`, lines 1611 to 1615): on every interval of
length between `T / K` and `T`, where `K = k ^ 4`, the residuals at all inputs are at most a
constant times `sqrt d (Log + log (2 + |x| + |y|))`, off probability `K ^ (-70)`.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity
open scoped Topology ENNReal NNReal

namespace ArwHyper.Variance

/-- The residuals of the map `e` of an interval of length `d` are bounded at all inputs. -/
def GoodAt (K : ℝ) (k : ℕ) (d : ℚ) (e : MapData) : Prop :=
  ∀ x y : ℝ, bigger (residD d e x y) ≤ K * Real.sqrt d * (Lg k + Real.log (2 + |x| + |y|))

/-- `Log >= 1` from `k = 2` on. -/
theorem goodEvent_one_le_Lg {k : ℕ} (hk : 2 ≤ k) : 1 ≤ Lg k := by
  have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h3 : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) h2
  have h4 := Real.log_two_gt_d9
  unfold Lg
  rw [Real.log_pow]
  push_cast
  linarith

/-- The two residual bounds in terms of the responses. -/
theorem goodEvent_resp {K : ℝ} {k : ℕ} {d : ℚ} {e : MapData} (h : GoodAt K k d e)
    (x y : ℝ) :
    |(e.ev x y).1 - (x - y) / d| ≤ K * Real.sqrt d * (Lg k + Real.log (2 + |x| + |y|)) ∧
      |(e.ev x y).2 - (y - x) / d| ≤ K * Real.sqrt d * (Lg k + Real.log (2 + |x| + |y|)) := by
  have hxy := h x y
  unfold bigger residD at hxy
  exact max_le_iff.mp hxy

/-- `hyperuniformity:eq:good` for one interval of length between `T / k ^ 4` and `T`. -/
theorem goodEvent_tail {μ : ℚ → Measure MapData} (hμ : LawPaths μ) (T : ℚ) (hT : 0 < T) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ k : ℕ, 2 ≤ k → ∀ d : ℚ, T / (k : ℚ) ^ 4 ≤ d → d ≤ T →
      μ d {e | ¬ GoodAt K k d e} ≤ ENNReal.ofReal (C * Real.exp (-(70 * Lg k))) := by
  obtain ⟨C0, hC0, hbox⟩ := hμ.box
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  set L1 : ℝ := Real.log (1 + ((T : ℝ) ^ (3 / 2 : ℝ))⁻¹) with hL1
  have hL10 : 0 ≤ L1 := by
    apply Real.log_nonneg
    have : 0 ≤ ((T : ℝ) ^ (3 / 2 : ℝ))⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg hTr.le _)
    linarith
  refine ⟨C0 * (72 + L1), C0, by positivity, hC0, fun k hk d hmd _ => ?_⟩
  have hLg := goodEvent_one_le_Lg hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hk4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1
  have hmdr : (T : ℝ) / (k : ℝ) ^ 4 ≤ (d : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hmd
    push_cast at h
    exact h
  have hm0 : 0 < (T : ℝ) / (k : ℝ) ^ 4 := by positivity
  have hdr : (0 : ℝ) < d := hm0.trans_le hmdr
  have hd : 0 < d := by exact_mod_cast hdr
  refine le_trans (measure_mono ?_) (hbox d hd (70 * Lg k) (by linarith))
  intro e he
  by_contra hcon
  apply he
  intro x y
  have hle : bigger (residD d e x y) ≤ C0 * Real.sqrt d *
      (70 * Lg k + Real.log (2 + (|x| + |y|) / (d : ℝ) ^ (3 / 2 : ℝ))) :=
    le_of_not_gt fun hlt => hcon ⟨x, y, hlt⟩
  refine hle.trans ?_
  set X : ℝ := |x| + |y| with hX
  have hX0 : 0 ≤ X := by positivity
  have hXe : 2 + |x| + |y| = 2 + X := by rw [hX]; ring
  rw [hXe]
  have hT32 : 0 < (T : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hTr _
  have hd32 : 0 < (d : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hdr _
  set P : ℝ := ((k : ℝ) ^ 4) ^ (3 / 2 : ℝ) with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow hk4 (by norm_num)
  have hinv : ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ P * ((T : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    have h1 : ((T : ℝ) / (k : ℝ) ^ 4) ^ (3 / 2 : ℝ) ≤ (d : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow hm0.le hmdr (by norm_num)
    have h2 := inv_anti₀ (Real.rpow_pos_of_pos hm0 _) h1
    rw [Real.div_rpow hTr.le (by positivity), ← hP, inv_div] at h2
    rw [← div_eq_mul_inv]
    exact h2
  have harg : 2 + X / (d : ℝ) ^ (3 / 2 : ℝ)
      ≤ (2 + X) * (1 + ((T : ℝ) ^ (3 / 2 : ℝ))⁻¹) * P := by
    have hi0 : 0 ≤ ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹ := inv_nonneg.mpr hd32.le
    have hj0 : 0 ≤ ((T : ℝ) ^ (3 / 2 : ℝ))⁻¹ := inv_nonneg.mpr hT32.le
    have h1 : 1 + ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ (1 + ((T : ℝ) ^ (3 / 2 : ℝ))⁻¹) * P := by
      nlinarith [hinv, hP1]
    have h2 : 2 + X / (d : ℝ) ^ (3 / 2 : ℝ) ≤ (2 + X) * (1 + ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
      rw [div_eq_mul_inv]
      nlinarith [hi0, hX0]
    refine h2.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (by linarith)
  have hlog : Real.log (2 + X / (d : ℝ) ^ (3 / 2 : ℝ))
      ≤ Real.log (2 + X) + L1 + 3 / 2 * Lg k := by
    have hq : 0 ≤ X / (d : ℝ) ^ (3 / 2 : ℝ) := div_nonneg hX0 hd32.le
    have h1 := Real.log_le_log (by linarith) harg
    have h3 : 0 < 1 + ((T : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      have := inv_nonneg.mpr hT32.le
      linarith
    rw [Real.log_mul (mul_pos (by linarith) h3).ne' (by linarith),
      Real.log_mul (by linarith) h3.ne', hP, Real.log_rpow (by positivity), ← hL1] at h1
    exact h1
  have hlX : 0 ≤ Real.log (2 + X) := Real.log_nonneg (by linarith)
  have hsum : 70 * Lg k + Real.log (2 + X / (d : ℝ) ^ (3 / 2 : ℝ))
      ≤ (72 + L1) * (Lg k + Real.log (2 + X)) := by
    have h1 : L1 ≤ L1 * Lg k := le_mul_of_one_le_right hL10 hLg
    have h2 : 0 ≤ L1 * Real.log (2 + X) := mul_nonneg hL10 hlX
    nlinarith [hlog, h1, h2]
  have h0 : 0 ≤ C0 * Real.sqrt d := mul_nonneg hC0.le (Real.sqrt_nonneg _)
  calc C0 * Real.sqrt d * (70 * Lg k + Real.log (2 + X / (d : ℝ) ^ (3 / 2 : ℝ)))
      ≤ C0 * Real.sqrt d * ((72 + L1) * (Lg k + Real.log (2 + X))) :=
        mul_le_mul_of_nonneg_left hsum h0
    _ = C0 * (72 + L1) * Real.sqrt d * (Lg k + Real.log (2 + X)) := by ring

end ArwHyper.Variance
