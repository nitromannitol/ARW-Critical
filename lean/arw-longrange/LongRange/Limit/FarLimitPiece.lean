/-
The same limits from the first release (line 311): `N → ∞` and then the boxes, with
`u + r = 1 - (s - r)` and `P^{*2}(0) ≤ C ε^2`.
-/
import LongRange.StageBLimitPieces

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

/-- `P^{*2}(0)` is the second convolution power at `0`. -/
private lemma convPow_two_zero (d : ℕ) (α : ℝ) :
    convPow (fun x : Site d => stepP α x) 2 0 = returnTwo d α := by
  have one : ∀ x : Site d, convPow (fun x : Site d => stepP α x) 1 x = stepP α x := by
    intro x
    change ∑' y : Site d, stepP α y * (if x - y = 0 then 1 else 0) = _
    rw [tsum_eq_single x fun y hy => by rw [ite_eq_right (sub_ne_zero.2 hy.symm), mul_zero]]
    rw [sub_self, ite_eq_left rfl, mul_one]
  change ∑' y : Site d, stepP α y * convPow (fun x : Site d => stepP α x) 1 (0 - y) = _
  unfold returnTwo
  simp only [one, zero_sub]

theorem FarLimitPiece_holds : FarLimitPiece := by
  intro hM hWB hWL hA hS hL d hd lam hlam
  obtain ⟨C₁, α₁, hC₁, hα₁, h₁⟩ := hS d hd lam hlam
  obtain ⟨C₂, hC₂, h₂⟩ := hWB hM d hd 2 (by omega)
  obtain ⟨_, c, C₃, hc, -, h₃⟩ := hM d hd
  refine ⟨C₁ + 2 * C₂, min α₁ (1 / 4), by positivity, lt_min hα₁ (by norm_num),
    fun α hα β hβ r hr hlo hhi => ?_⟩
  have hα4 : α ∈ Set.Ioc (0 : ℝ) (1 / 4) := ⟨hα.1, hα.2.trans (min_le_right _ _)⟩
  have hε : 0 ≤ eps d α := le_trans (mul_nonneg hc.le hα.1.le) (h₃ α hα4).1
  have hR := (h₂ α hα4).2.2.1 0
  rw [convPow_two_zero] at hR
  obtain ⟨hlimε, hlimR, hle⟩ := hWL d hd α hα4
  obtain ⟨N₀, hN₀⟩ := h₁ α ⟨hα.1, hα.2.trans (min_le_left _ _)⟩ β hβ
  -- the bound on the large tori
  set c' : ℕ → ℝ := fun m => aZero lam 1 r (torusStep (d := d) (N := 2 * m + 1) α)
    - C₁ * torusEps d (2 * m + 1) α ^ 3 with hc'
  set a : ℝ := sOf lam - r + sOf lam * uOf lam * 1 ^ 2 * (uOf lam + r) * returnTwo d α
    - C₁ * eps d α ^ 3 with ha
  have hlim : Tendsto c' atTop (𝓝 a) := by
    rw [hc', ha]
    unfold aZero
    exact (tendsto_const_nhds.add (hlimR.const_mul _)).sub ((hlimε.pow 3).const_mul _)
  have hev : ∀ᶠ m in atTop, c' m * reachMean d (2 * m + 1) lam α r 1 (torusArrivals β)
      ≤ ((β.sum fun _ n => n : ℕ) : ℝ) := by
    filter_upwards [hle, eventually_ge_atTop N₀] with m hm hm0
    exact hN₀ (2 * m + 1) (by omega) ⟨m, rfl⟩ r hr (by linarith) hhi
  refine le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    (hL d lam α r hd hlam hα4 hr β c' a _ hlim hev)
  -- the limit of the constants
  have hs : 0 ≤ sOf lam := div_nonneg hlam.le (by linarith)
  have hu : 0 ≤ uOf lam := by
    have : sOf lam ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    unfold uOf
    linarith
  have hsu : sOf lam * uOf lam ≤ 1 := by
    unfold uOf
    nlinarith [sq_nonneg (sOf lam - 1 / 2)]
  have key : sOf lam * uOf lam * ((sOf lam - r) * returnTwo d α) ≤ 2 * C₂ * eps d α ^ 3 := by
    have h1 : (sOf lam - r) * returnTwo d α ≤ (2 * eps d α) * (C₂ * eps d α ^ 2) :=
      mul_le_mul (by linarith) hR.2 hR.1 (by linarith)
    have h2 := mul_le_mul hsu h1 (mul_nonneg (by linarith) hR.1) zero_le_one
    linarith
  have hur : uOf lam + r = 1 - (sOf lam - r) := by
    unfold uOf
    ring
  rw [ha, hur]
  linarith

end StageB
end ArwLongrange
