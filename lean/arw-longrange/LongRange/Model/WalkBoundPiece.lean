/-
The convolution powers of the power-law step law on `ℤ^d`: they are at most `C ε^l` everywhere and
at most `C P` off the origin, uniformly for `α ≤ 1/4`.
-/
import LongRange.Model.WalkConv

open ArwMonotonicity
open scoped ENNReal

namespace ArwLongrange

variable {d : ℕ}

open WalkConv

/-- Lines 97 and 99 on `ℤ^d`. -/
theorem WalkBoundPiece_holds : WalkBoundPiece := by
  intro hM d hd l hl
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  obtain ⟨hsw, c, C, hc, hcC, hα⟩ := hM d hd
  set S : ℝ := ∑' x : Site d, weight ((d : ℝ) / m) x with hSdef
  have hS : 0 ≤ S := tsum_nonneg (weight_nn _)
  set N : ℝ := ((m + 1 : ℕ) : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; positivity
  refine ⟨N * S ^ m + N * N ^ ((d : ℝ) + 1 / 4), ?_, fun α hαI => ?_⟩
  · have := mul_pos hNpos (Real.rpow_pos_of_pos hNpos ((d : ℝ) + 1 / 4))
    have := mul_nonneg hNpos.le (pow_nonneg hS m)
    linarith
  obtain ⟨_, _, hP, hsum1⟩ := hα α hαI
  have h0 : ∀ x : Site d, 0 ≤ stepP α x := fun x => (hP x).1
  have h1 : ∑' x : Site d, stepP α x ≤ 1 := hsum1.tsum_eq.le
  have hε : 0 ≤ eps d α := inv_nonneg.2 (tsum_nonneg (weight_nn _))
  have hsumS : 0 < m → ∑' x : Site d, ENNReal.ofReal (weight ((d : ℝ) / m) x) ≤
      ENNReal.ofReal S := fun hm => by
    have hpos : (0 : ℝ) < (d : ℝ) / m := by
      have : (0 : ℝ) < d := by exact_mod_cast hd
      have : (0 : ℝ) < m := by exact_mod_cast hm
      positivity
    rw [← ENNReal.ofReal_tsum_of_nonneg (weight_nn _) (hsw _ hpos)]
  have hb := WalkConv.bounds d euclNorm euclNorm_zero one_le_norm euclNorm_add
    (fun β x => weight β x) weight_zero weight_ne (fun x : Site d => stepP α x) (eps d α) α hε
    hαI.1 hαI.2 (fun _ => rfl) hsum1.summable h1 m S hS hsumS
  have hA : 0 ≤ N * S ^ m := mul_nonneg hNpos.le (pow_nonneg hS m)
  have hB : 0 ≤ N * N ^ ((d : ℝ) + 1 / 4) :=
    mul_nonneg hNpos.le (Real.rpow_nonneg hNpos.le _)
  refine ⟨?_, WalkConv.conv_summable _ h0 hsum1.summable h1 _,
    fun x => ⟨WalkConv.conv_nonneg _ h0 hsum1.summable h1 _ _, ?_⟩, fun x hx => ?_⟩
  · have h := WalkConv.conv_hasSum _ h0 hsum1.summable h1 (m + 1)
    rwa [hsum1.tsum_eq, one_pow] at h
  · refine (hb.1 x).trans ?_
    rw [← hN]
    calc N * (eps d α ^ (m + 1) * S ^ m) = N * S ^ m * eps d α ^ (m + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (pow_nonneg hε _)
  · exact (hb.2 x hx).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (h0 x))

end ArwLongrange
