/-
The long-jump component (line 165): from a point of a box of side `M`, the step to a central point of
the box at index `j` has length at most `(1 + sqrt d) M |j|`, and there are at least `(M / 8) ^ d`
central points.
-/
import LongRange.StageBSeed
import LongRange.Model.WalkConv
import LongRange.SplitBase

open ArwMonotonicity

namespace ArwLongrange
namespace StageB

variable {d : ℕ}

private lemma norm_smul (M : ℕ) (j : Site d) :
    euclNorm ((M : ℤ) • j) = M * euclNorm j := by
  unfold euclNorm
  rw [← Real.sqrt_sq (Nat.cast_nonneg (α := ℝ) M), ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem ComponentPiece_holds : ComponentPiece := by
  intro d hd
  set s : ℝ := 1 + Real.sqrt d with hs
  have hs1 : 1 ≤ s := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hs0 : 0 < s := one_pos.trans_le hs1
  refine ⟨((8 : ℝ) ^ d)⁻¹ * s ^ (-((d : ℝ) + 1)), 1, mul_pos (by positivity)
    (Real.rpow_pos_of_pos hs0 _), one_pos, fun α hα M _ hM j hj a b ha hb => ?_⟩
  set y : Site d := (M : ℤ) • j + b - a with hy
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hj1 := WalkConv.one_le_norm _ hj
  have hy0 : y ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hj
    intro e
    have e' : (M : ℤ) * j i + b i - a i = 0 := by
      simpa [hy] using congrFun e i
    have h1 : (M : ℤ) ≤ |(M : ℤ) * j i| := by
      rw [abs_mul, Nat.abs_cast]
      exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hi)
    have h2 : |(M : ℤ) * j i| = |a i - b i| := by congr 1; omega
    have h3 := abs_sub (a i) (b i)
    have h4 := ha i
    have h5 := hb i
    omega
  have hlen : euclNorm y ≤ s * (M * euclNorm j) := by
    have hab : euclNorm (b - a) ≤ Real.sqrt d * M := by
      refine Short.Split.box_norm _ _ hM0.le fun i => ?_
      have h1 : 2 * |(a i : ℝ)| ≤ M := by exact_mod_cast ha i
      have h2 : 8 * |(b i : ℝ)| ≤ M := by exact_mod_cast hb i
      have h3 := abs_sub (b i : ℝ) (a i)
      rw [Pi.sub_apply, Int.cast_sub]
      linarith
    have h4 : Real.sqrt d * M ≤ Real.sqrt d * (M * euclNorm j) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hM0.le hj1) (Real.sqrt_nonneg _)
    calc euclNorm y = euclNorm ((M : ℤ) • j + (b - a)) := by rw [hy, add_sub_assoc]
      _ ≤ euclNorm ((M : ℤ) • j) + euclNorm (b - a) := WalkConv.euclNorm_add _ _
      _ ≤ s * (M * euclNorm j) := by rw [norm_smul, hs]; linarith
  have hy1 := WalkConv.one_le_norm _ hy0
  have hwy : (s * (M * euclNorm j)) ^ (-((d : ℝ) + α)) ≤ weight α y := by
    rw [WalkConv.weight_ne α y hy0]
    exact Real.rpow_le_rpow_of_nonpos (one_pos.trans_le hy1) hlen
      (by have := hα.1; have := Nat.cast_nonneg (α := ℝ) d; linarith)
  have hsplit : (s * (M * euclNorm j)) ^ (-((d : ℝ) + α))
      = s ^ (-((d : ℝ) + α)) * ((M : ℝ) ^ d)⁻¹ * (M : ℝ) ^ (-α) * weight α j := by
    have hj0 : 0 ≤ euclNorm j := zero_le_one.trans hj1
    have eM : (M : ℝ) ^ (-((d : ℝ) + α)) = ((M : ℝ) ^ d)⁻¹ * (M : ℝ) ^ (-α) := by
      rw [neg_add, Real.rpow_add hM0, Real.rpow_neg hM0.le, Real.rpow_natCast]
    rw [Real.mul_rpow hs0.le (mul_nonneg hM0.le hj0), Real.mul_rpow hM0.le hj0, eM,
      WalkConv.weight_ne α j hj]
    ring
  set N : ℝ := ((2 * (M / 8) + 1 : ℕ) : ℝ) with hN
  have hMN : (M : ℝ) ≤ 8 * N := by
    have : M ≤ 8 * (2 * (M / 8) + 1) := by omega
    rw [hN]; exact_mod_cast this
  have hNd : (N ^ d)⁻¹ ≤ 8 ^ d * ((M : ℝ) ^ d)⁻¹ := by
    have h1 : (M : ℝ) ^ d ≤ 8 ^ d * N ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hM0.le hMN d
    have hNpos : 0 < N := by rw [hN]; positivity
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (pow_pos hNpos d) (pow_pos hM0 d),
      one_mul]
    exact h1
  have heps : 0 ≤ eps d α := inv_nonneg.2 (tsum_nonneg (WalkConv.weight_nn α))
  have hwj := WalkConv.weight_nn α j
  have hss : s ^ (-((d : ℝ) + 1)) ≤ s ^ (-((d : ℝ) + α)) :=
    Real.rpow_le_rpow_of_exponent_le hs1 (by have := hα.2; linarith)
  have hMα : (0 : ℝ) ≤ (M : ℝ) ^ (-α) := Real.rpow_nonneg hM0.le _
  have hsα : (0 : ℝ) ≤ s ^ (-((d : ℝ) + α)) := Real.rpow_nonneg hs0.le _
  have hs' : (0 : ℝ) ≤ s ^ (-((d : ℝ) + 1)) := Real.rpow_nonneg hs0.le _
  calc ((8 : ℝ) ^ d)⁻¹ * s ^ (-((d : ℝ) + 1)) * (M : ℝ) ^ (-α) * stepP α j / N ^ d
      = (((8 : ℝ) ^ d)⁻¹ * s ^ (-((d : ℝ) + 1)) * (M : ℝ) ^ (-α) * (eps d α * weight α j))
          * (N ^ d)⁻¹ := by rw [stepP, div_eq_mul_inv]
    _ ≤ (((8 : ℝ) ^ d)⁻¹ * s ^ (-((d : ℝ) + α)) * (M : ℝ) ^ (-α) * (eps d α * weight α j))
          * (8 ^ d * ((M : ℝ) ^ d)⁻¹) := by gcongr
    _ = eps d α * (s ^ (-((d : ℝ) + α)) * ((M : ℝ) ^ d)⁻¹ * (M : ℝ) ^ (-α) * weight α j) := by
        have : (8 : ℝ) ^ d ≠ 0 := by positivity
        field_simp
    _ ≤ eps d α * weight α y :=
        mul_le_mul_of_nonneg_left (hsplit ▸ hwy) heps

end StageB
end ArwLongrange
