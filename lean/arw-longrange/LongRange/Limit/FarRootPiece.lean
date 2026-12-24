/-
Line 311: for `r < s - ε²` the distance `r_h - r` is at least `ε² / 2`, so the error `O(ε³)` of the
bound from the first release is at most a multiple of `ε (r_h - r)`.
-/
import LongRange.StageBLimitPieces

open MeasureTheory ArwMonotonicity ArwDensity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

/-- The arithmetic: `R` is within `C₂ e³` of `m`, and `r < s - e² ≤ m - e²`. -/
private lemma farRoot_arith {R r m s e C₁ C₂ : ℝ} (he : 0 < e) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hCe : 4 * (C₁ + C₂) * e ≤ 1) (hsm : s ≤ m) (hr : r < s - 1 * e ^ 2)
    (hR : |R - m| ≤ C₂ * e ^ 3) :
    R - r ≤ (1 + 4 * (C₁ + C₂) * e) * (m - r - C₁ * e ^ 3) := by
  have hrr := abs_le.mp hR
  have hC2e : C₂ * e ≤ 1 / 2 := by nlinarith [mul_pos hC₁ he, mul_pos hC₂ he]
  have ht2 : e ^ 2 / 2 ≤ R - r := by
    have h2 := mul_le_mul_of_nonneg_right hC2e (sq_nonneg e)
    linarith [hrr.1, show C₂ * e * e ^ 2 = C₂ * e ^ 3 by ring]
  have ht : 0 ≤ R - r := le_trans (by positivity) ht2
  have hAt : (1 - 2 * (C₁ + C₂) * e) * (R - r) ≤ m - r - C₁ * e ^ 3 := by
    have h1 : e ^ 3 ≤ 2 * e * (R - r) := by
      have h2 := mul_le_mul_of_nonneg_left ht2 (mul_nonneg zero_le_two he.le)
      linarith [show 2 * e * (e ^ 2 / 2) = e ^ 3 by ring]
    have h3 := mul_le_mul_of_nonneg_left h1 (add_nonneg hC₁.le hC₂.le)
    linarith [hrr.2, show (1 - 2 * (C₁ + C₂) * e) * (R - r)
        = (R - r) - (C₁ + C₂) * (2 * e * (R - r)) by ring,
      show (C₁ + C₂) * e ^ 3 = C₁ * e ^ 3 + C₂ * e ^ 3 by ring]
  have h1 : 1 ≤ (1 + 4 * (C₁ + C₂) * e) * (1 - 2 * (C₁ + C₂) * e) := by
    have h3 : 0 ≤ (C₁ + C₂) * e := mul_nonneg (add_nonneg hC₁.le hC₂.le) he.le
    have h4 : 0 ≤ (C₁ + C₂) * e * (1 - 4 * (C₁ + C₂) * e) := mul_nonneg h3 (by linarith)
    nlinarith [h4]
  have h4 : 0 ≤ 1 + 4 * (C₁ + C₂) * e := by
    have := mul_nonneg (add_nonneg hC₁.le hC₂.le) he.le
    linarith
  have h5 := mul_le_mul_of_nonneg_left hAt h4
  have h6 := mul_le_mul_of_nonneg_right h1 ht
  rw [one_mul, mul_assoc] at h6
  exact le_trans h6 h5

theorem FarRootPiece_holds : FarRootPiece := by
  intro mass _ second far d hd lam hlam q h hq hqh
  obtain ⟨-, cm, Cm, hcm, hcC, hm⟩ := mass d hd
  obtain ⟨C₂, α₂, hC₂, hα₂, hR⟩ := second d hd lam hlam h (le_trans hq hqh)
  obtain ⟨C₁, α₁, hC₁, hα₁, hA⟩ := far d hd lam hlam
  set C : ℝ := 4 * (C₁ + C₂) with hCdef
  have hC : 0 < C := by positivity
  set η : ℝ := min (1 / C) 1 with hηdef
  have hη : 0 < η := lt_min (by positivity) one_pos
  have hCm : 0 < Cm := lt_of_lt_of_le hcm hcC
  refine ⟨1, C, min (min α₁ α₂) (min (1 / 4) (η / Cm)), one_pos, hC,
    lt_min (lt_min hα₁ hα₂) (lt_min (by norm_num) (by positivity)), ?_⟩
  intro α hα β hβ r hr hlow2 hlt
  have hα0 : 0 < α := hα.1
  have hαA : α ≤ α₁ := le_trans hα.2 (le_trans (min_le_left _ _) (min_le_left _ _))
  have hαR : α ≤ α₂ := le_trans hα.2 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hα4 : α ≤ 1 / 4 := le_trans hα.2 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hαη : α ≤ η / Cm := le_trans hα.2 (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨hlow, hup, hstep, -⟩ := hm α ⟨hα0, hα4⟩
  have he0 : 0 < eps d α := lt_of_lt_of_le (mul_pos hcm hα0) hlow
  have heη : eps d α ≤ η := by
    refine le_trans hup ?_
    have := (le_div_iff₀ hCm).mp hαη
    linarith
  have heC : eps d α ≤ 1 / C := le_trans heη (min_le_left _ _)
  have hCe : C * eps d α ≤ 1 := by
    have h4 := (le_div_iff₀ hC).mp heC
    linarith
  have hs0 : 0 ≤ sOf lam := by unfold sOf; positivity
  have hu0 : 0 ≤ uOf lam := by
    have h1 : sOf lam ≤ 1 := by
      unfold sOf
      rw [div_le_one (by linarith)]
      linarith
    unfold uOf
    linarith
  have hP : 0 ≤ returnTwo d α :=
    tsum_nonneg fun x => mul_nonneg (hstep x).1 (hstep (-x)).1
  have hsuP : 0 ≤ sOf lam * uOf lam * returnTwo d α := mul_nonneg (mul_nonneg hs0 hu0) hP
  have hrr := abs_le.mp (hR α ⟨hα0, hαR⟩)
  have he3 : 0 ≤ eps d α ^ 3 := by positivity
  have hkey := farRoot_arith (R := rCrit d lam α h) (r := r)
    (m := sOf lam + sOf lam * uOf lam * returnTwo d α) (s := sOf lam) he0 hC₁ hC₂
    (by rw [← hCdef]; exact hCe) (by linarith) hlt (hR α ⟨hα0, hαR⟩)
  rw [← hCdef] at hkey
  have h1e : 0 ≤ 1 + C * eps d α := by positivity
  have hrs : r ≤ sOf lam := by
    have : 0 ≤ 1 * eps d α ^ 2 := by positivity
    linarith
  have hbound := hA α ⟨hα0, hαA⟩ β hβ r hr hlow2 hrs
  have hle : rCrit d lam α h - C * eps d α ^ q - r ≤ (1 + C * eps d α) *
      (sOf lam - r + sOf lam * uOf lam * returnTwo d α - C₁ * eps d α ^ 3) := by
    have h1 : 0 ≤ C * eps d α ^ q := mul_nonneg hC.le (pow_nonneg he0.le q)
    have h2 : sOf lam + sOf lam * uOf lam * returnTwo d α - r - C₁ * eps d α ^ 3
        = sOf lam - r + sOf lam * uOf lam * returnTwo d α - C₁ * eps d α ^ 3 := by ring
    rw [h2] at hkey
    linarith
  refine le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hle) _) ?_
  rw [ENNReal.ofReal_mul h1e, ENNReal.ofReal_mul h1e, mul_assoc]
  exact mul_le_mul_right hbound _

end StageB
end ArwLongrange
