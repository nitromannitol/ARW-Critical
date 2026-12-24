/-
The odometer of the masses `1 + 8 ν ξ` is Lipschitz in `ξ`, and its Lipschitz constant grows
like the square root of a logarithm.
-/
import D4.Stage3.Pieces
import Sandpile.Support.SceneryBridge
import Sandpile.Support.Concentration
import Sandpile.Support.TightSmallPower
import Sandpile.External.VarianceScaleProved

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

private theorem CN1_lipschitz_sq (j : ℕ) :
    greenSum j = ∑' z : Z4, Sandpile.greenTime 4 j 0 z ^ 2 := by
  have h := Sandpile.tsum_greenTime_mul_greenTime (d := 4) j 0 0
  simp only [← sq] at h
  rw [h]
  rfl

private theorem CN1_lipschitz_growth :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, greenSum j ≤ C * Real.log (j + 2) := by
  obtain ⟨c, C, -, hC, h⟩ := Sandpile.External.varianceScale.1 4 (by norm_num)
  refine ⟨C + 1, by linarith, fun j => ?_⟩
  have hlog : 0 ≤ Real.log (j + 2) :=
    Real.log_nonneg (by have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith)
  match j, hlog with
  | 0, hlog =>
    have h0 : greenSum 0 = 0 := by simp [greenSum]
    rw [h0]
    exact mul_nonneg (by linarith) hlog
  | 1, _ =>
    have h1 : greenSum 1 = 1 := by
      simp [greenSum, pk, Sandpile.heatKernel, LatticeProb.LocalCLT.heatKernel]
    have h3 : (1 : ℝ) ≤ Real.log (((1 : ℕ) : ℝ) + 2) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have := Real.exp_one_lt_d9
      push_cast
      linarith
    rw [h1]
    nlinarith
  | k + 2, hlog =>
    have h2 := (h (k + 2) (by omega)).2
    rw [← CN1_lipschitz_sq] at h2
    have h3 : Sandpile.External.Variance.varianceRate 4 (k + 2) =
        Real.log ((k + 2 : ℕ) : ℝ) := by
      simp [Sandpile.External.Variance.varianceRate]
    rw [h3] at h2
    have h4 : Real.log ((k + 2 : ℕ) : ℝ) ≤ Real.log (((k + 2 : ℕ) : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    refine h2.trans ((mul_le_mul_of_nonneg_left h4 hC.le).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) hlog

theorem CN1_lipschitz_holds : CN1_lipschitz := by
  refine ⟨fun ν hν j x ξ ξ' hsum => ?_, ?_⟩
  · have hsc : ∀ η : Z4 → ℝ,
        Sandpile.scenery 4 (fun w => 1 + 8 * (ν * η w)) = fun w => ν * η w := by
      intro η
      funext w
      simp only [Sandpile.scenery]
      push_cast
      ring
    rw [Sandpile.odometer_eq_odometerOf, Sandpile.odometer_eq_odometerOf, hsc, hsc]
    have hsq : (fun z => (ν * ξ z - ν * ξ' z) ^ 2) = fun z => ν ^ 2 * (ξ z - ξ' z) ^ 2 := by
      funext z
      ring
    have h := Sandpile.abs_odometerOf_sub_le_l2 (d := 4) j x (fun w => ν * ξ w)
      (fun w => ν * ξ' w) (hsq ▸ hsum.mul_left (ν ^ 2))
    rw [Sandpile.tsum_greenTime_sq_eq, ← CN1_lipschitz_sq, hsq, tsum_mul_left,
      Real.sqrt_mul (sq_nonneg ν), Real.sqrt_sq hν.le] at h
    exact h.trans_eq (by ring)
  · obtain ⟨C, hC, h⟩ := CN1_lipschitz_growth
    refine ⟨Real.sqrt C, Real.sqrt_pos.2 hC, fun j => ?_⟩
    rw [← Real.sqrt_mul hC.le]
    exact Real.sqrt_le_sqrt (h j)

end D4
