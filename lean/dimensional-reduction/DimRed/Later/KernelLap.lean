module

public import DimRed.Later.Pieces

@[expose] public section

/-! The Laplacian of the kernel away from the cut-off, by an exact identity:
with `w = s + i z` the kernel is `-Im (w⁻²) / 2`, and the lattice Laplacian of `w⁻²` is a
rational function of `w`. -/

namespace DimRed.Later

open Complex

lemma kern_eq_im (s z : ℤ) (w : ℂ) (hr : w.re = s) (hi : w.im = z) :
    kern s z = -((w ^ 2)⁻¹).im / 2 := by
  have e1 : (w ^ 2).im = 2 * (s : ℝ) * z := by rw [sq, Complex.mul_im, hr, hi]; ring
  have e2 : Complex.normSq (w ^ 2) = ((s : ℝ) ^ 2 + (z : ℝ) ^ 2) ^ 2 := by
    rw [map_pow, Complex.normSq_apply, hr, hi]; ring
  rw [Complex.inv_im, e1, e2]
  unfold kern
  ring

/-- The lattice Laplacian of `w⁻²`. -/
lemma inv_sq_lap (w : ℂ) (h0 : w ≠ 0) (h1 : w - 1 ≠ 0) (h2 : w + 1 ≠ 0)
    (h3 : w - I ≠ 0) (h4 : w + I ≠ 0) :
    ((w + 1) ^ 2)⁻¹ + ((w - 1) ^ 2)⁻¹ + ((w + I) ^ 2)⁻¹ + ((w - I) ^ 2)⁻¹ - 4 * (w ^ 2)⁻¹
      = 4 * (5 * w ^ 4 - 1) / (w ^ 2 * (w ^ 4 - 1) ^ 2) := by
  have hm : w ^ 2 - 1 ≠ 0 := by
    have : w ^ 2 - 1 = (w - 1) * (w + 1) := by ring
    rw [this]; exact mul_ne_zero h1 h2
  have hp : w ^ 2 + 1 ≠ 0 := by
    have : w ^ 2 + 1 = (w - I) * (w + I) := by linear_combination (I_sq)
    rw [this]; exact mul_ne_zero h3 h4
  have A : ((w + 1) ^ 2)⁻¹ + ((w - 1) ^ 2)⁻¹ = 2 * (w ^ 2 + 1) / (w ^ 2 - 1) ^ 2 := by
    rw [inv_add_inv (pow_ne_zero 2 h2) (pow_ne_zero 2 h1)]
    congr 1 <;> ring
  have B : ((w + I) ^ 2)⁻¹ + ((w - I) ^ 2)⁻¹ = 2 * (w ^ 2 - 1) / (w ^ 2 + 1) ^ 2 := by
    rw [inv_add_inv (pow_ne_zero 2 h4) (pow_ne_zero 2 h3)]
    congr 1
    · linear_combination 2 * I_sq
    · linear_combination (-(2 * w ^ 2 + 1 - I ^ 2)) * I_sq
  have e : w ^ 4 - 1 = (w ^ 2 - 1) * (w ^ 2 + 1) := by ring
  have hw : w ^ 2 ≠ 0 := pow_ne_zero 2 h0
  rw [A, add_assoc (2 * (w ^ 2 + 1) / (w ^ 2 - 1) ^ 2), B, e]
  field_simp
  ring

theorem kernelLap_holds : KernelLap := by
  refine ⟨22, fun s z hs hz => ?_⟩
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hz' : (1 : ℝ) ≤ z := by exact_mod_cast hz
  set w : ℂ := ⟨s, z⟩ with hw
  have hre : w.re = s := rfl
  have him : w.im = z := rfl
  have ne_re : ∀ v : ℂ, v.re ≠ 0 → v ≠ 0 := fun v h e => h (by rw [e]; rfl)
  have ne_im : ∀ v : ℂ, v.im ≠ 0 → v ≠ 0 := fun v h e => h (by rw [e]; rfl)
  have h0 : w ≠ 0 := ne_im _ (by rw [him]; positivity)
  have h1 : w - 1 ≠ 0 := ne_im _ (by rw [Complex.sub_im, him, one_im, sub_zero]; positivity)
  have h2 : w + 1 ≠ 0 := ne_im _ (by rw [Complex.add_im, him, one_im, add_zero]; positivity)
  have h3 : w - I ≠ 0 := ne_re _ (by rw [Complex.sub_re, hre, I_re, sub_zero]; positivity)
  have h4 : w + I ≠ 0 := ne_re _ (by rw [Complex.add_re, hre, I_re, add_zero]; positivity)
  have k0 := kern_eq_im s z w hre him
  have k1 := kern_eq_im (s + 1) z (w + 1) (by simp [hre]) (by simp [him])
  have k2 := kern_eq_im (s - 1) z (w - 1) (by simp [hre]) (by simp [him])
  have k3 := kern_eq_im s (z + 1) (w + I) (by simp [hre]) (by simp [him])
  have k4 := kern_eq_im s (z - 1) (w - I) (by simp [hre]) (by simp [him])
  have hlap : lap2 kern s z = -(4 * (5 * w ^ 4 - 1) / (w ^ 2 * (w ^ 4 - 1) ^ 2)).im / 2 := by
    rw [← inv_sq_lap w h0 h1 h2 h3 h4]
    unfold lap2
    rw [k0, k1, k2, k3, k4]
    have four : (4 * (w ^ 2)⁻¹).im = 4 * ((w ^ 2)⁻¹).im := by
      simp [Complex.mul_im]
    rw [Complex.sub_im, four]
    simp only [Complex.add_im]
    ring
  set R : ℝ := (s : ℝ) ^ 2 + (z : ℝ) ^ 2 with hR
  have hR2 : 2 ≤ R := by nlinarith
  have hRpos : 0 < R := by linarith
  have nw : ‖w‖ ^ 2 = R := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, hR]; ring
  have nw4 : ‖w ^ 4‖ = R ^ 2 := by rw [norm_pow, ← nw]; ring
  have num : ‖5 * w ^ 4 - 1‖ ≤ 6 * R ^ 2 := by
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_mul, nw4, norm_one, RCLike.norm_ofNat]
    nlinarith
  have den : 3 / 4 * R ^ 2 ≤ ‖w ^ 4 - 1‖ := by
    have := norm_sub_norm_le (w ^ 4) 1
    rw [nw4, norm_one] at this
    nlinarith
  have hb : ‖4 * (5 * w ^ 4 - 1) / (w ^ 2 * (w ^ 4 - 1) ^ 2)‖ ≤ 44 / R ^ 3 := by
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, nw, RCLike.norm_ofNat]
    have dpos : 0 < R * ‖w ^ 4 - 1‖ ^ 2 := by
      have : 0 < ‖w ^ 4 - 1‖ := lt_of_lt_of_le (by positivity) den
      positivity
    rw [div_le_div_iff₀ dpos (by positivity)]
    have d2 : (3 / 4 * R ^ 2) ^ 2 ≤ ‖w ^ 4 - 1‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) den 2
    calc 4 * ‖5 * w ^ 4 - 1‖ * R ^ 3 ≤ 4 * (6 * R ^ 2) * R ^ 3 := by gcongr
      _ ≤ 44 * (R * (3 / 4 * R ^ 2) ^ 2) := by
          have : 0 ≤ R ^ 5 := by positivity
          nlinarith
      _ ≤ 44 * (R * ‖w ^ 4 - 1‖ ^ 2) := by gcongr
  rw [hlap, abs_div, abs_neg, abs_two]
  calc _ ≤ (44 / R ^ 3) / 2 := by
        gcongr
        exact le_trans (Complex.abs_im_le_norm _) hb
    _ = 22 / R ^ 3 := by ring

end DimRed.Later
