/-
Interpolation between the supremum norm and a Hölder seminorm: if two functions on the unit
interval are both Hölder continuous of exponent `γ₁` with constant `K` and differ by at most `e`
everywhere, then their difference is Hölder continuous of every smaller exponent `γ`, with a
constant obtained by interpolating between `2 K` and `2 e`.
-/
import ArwInterface.SpatialPieces

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace ArwInterface

/-- Interpolation between the supremum and a Hölder seminorm. The increment `d` of the
difference is bounded both by `2 K |x - y| ^ γ₁` and by `2 e`; writing `d = d ^ θ * d ^ (1 - θ)`
with `θ = γ / γ₁` and bounding each factor gives the claim. -/
theorem HolderInterpolation_holds : HolderInterpolation := by
  intro f h γ γ₁ K e hγ hγγ₁ _ hK he hf hh hfh x y
  set d := |(f x - h x) - (f y - h y)| with hd
  have hγ₁0 : 0 < γ₁ := hγ.trans hγγ₁
  have hd0 : 0 ≤ d := abs_nonneg _
  -- The increment is bounded through the Hölder bounds of both functions.
  have h1 : d ≤ 2 * K * |(x : ℝ) - y| ^ γ₁ := by
    have a := abs_le.mp (hf x y)
    have b := abs_le.mp (hh x y)
    rw [hd, abs_le]
    constructor <;> linarith
  -- The increment is bounded through the uniform closeness of the two functions.
  have h2 : d ≤ 2 * e := by
    have a := abs_le.mp (hfh x)
    have b := abs_le.mp (hfh y)
    rw [hd, abs_le]
    constructor <;> linarith
  have hθ0 : 0 < γ / γ₁ := div_pos hγ hγ₁0
  have hθ1 : γ / γ₁ < 1 := (div_lt_one hγ₁0).mpr hγγ₁
  have hsum : γ / γ₁ + (1 - γ / γ₁) = 1 := by ring
  have hg : γ₁ * (γ / γ₁) = γ := by field_simp
  have h2K : 0 ≤ 2 * K := by positivity
  have hpow : 0 ≤ |(x : ℝ) - y| ^ γ₁ := by positivity
  calc d = d ^ (γ / γ₁) * d ^ (1 - γ / γ₁) := by
        rw [← Real.rpow_add' hd0 (by rw [hsum]; norm_num), hsum, Real.rpow_one]
    _ ≤ (2 * K * |(x : ℝ) - y| ^ γ₁) ^ (γ / γ₁) * (2 * e) ^ (1 - γ / γ₁) :=
        mul_le_mul (Real.rpow_le_rpow hd0 h1 hθ0.le) (Real.rpow_le_rpow hd0 h2 (by linarith))
          (Real.rpow_nonneg hd0 _) (by positivity)
    _ = (2 * K) ^ (γ / γ₁) * (2 * e) ^ (1 - γ / γ₁) * |(x : ℝ) - y| ^ γ := by
        rw [Real.mul_rpow h2K hpow, ← Real.rpow_mul (abs_nonneg ((x : ℝ) - y)), hg]
        ring

end ArwInterface
