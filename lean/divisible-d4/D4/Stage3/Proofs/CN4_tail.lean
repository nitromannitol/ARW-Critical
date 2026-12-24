/-
The Gaussian tail of the odometer from the bound on its exponential moments and the growth of
the Lipschitz constant.
-/
import D4.Stage3.Pieces
import Mathlib.Probability.Moments.SubGaussian

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

theorem CN4_tail_holds : CN4_tail := by
  intro hE hL
  obtain ⟨C, hC, hgrow⟩ := hL.2
  have hπ := Real.pi_pos
  refine ⟨1 / (Real.pi ^ 2 * C ^ 2), by positivity, fun ν hν j hj x u hu => ?_⟩
  set X : (Z4 → ℝ) → ℝ := fun σ => Sandpile.odometer σ j x -
    Sandpile.meanOdometer (massesLaw ν) j with hX
  have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hlog : 0 < Real.log j := Real.log_pos (by linarith)
  have hG : 0 ≤ greenSum j :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Sandpile.heatKernel_nonneg _ _ _
  have hlog2 : Real.log (j + 2) ≤ 2 * Real.log j := by
    have h : (j : ℝ) + 2 ≤ (j : ℝ) ^ 2 := by nlinarith
    have h' := Real.log_le_log (by positivity) h
    rwa [Real.log_pow, Nat.cast_ofNat] at h'
  have hGle : greenSum j ≤ 2 * C ^ 2 * Real.log j := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hgrow j) 2
    have h0 : 0 ≤ Real.log (j + 2) := Real.log_nonneg (by linarith)
    rw [Real.sq_sqrt hG, mul_pow, Real.sq_sqrt h0] at h
    nlinarith [mul_le_mul_of_nonneg_left hlog2 (sq_nonneg C)]
  set c : ℝ := Real.pi ^ 2 * ν ^ 2 * C ^ 2 * Real.log j / 2 with hc
  have hcpos : 0 < c := by positivity
  have hsub : HasSubgaussianMGF X c.toNNReal (massesLaw ν) := by
    refine ⟨fun l => (hE ν hν j x l).1, fun l => ?_⟩
    refine (hE ν hν j x l).2.trans (Real.exp_le_exp.2 ?_)
    rw [Real.coe_toNNReal c hcpos.le, hc]
    have h := mul_le_mul_of_nonneg_left hGle
      (show 0 ≤ Real.pi ^ 2 * l ^ 2 * ν ^ 2 / 8 by positivity)
    linarith
  have htail : ∀ Y : (Z4 → ℝ) → ℝ, HasSubgaussianMGF Y c.toNNReal (massesLaw ν) →
      massesLaw ν {σ | u ≤ Y σ} ≤
        ENNReal.ofReal (Real.exp (-(1 / (Real.pi ^ 2 * C ^ 2) * u ^ 2 /
          (ν ^ 2 * Real.log j)))) := by
    intro Y hY
    have h := hY.measure_ge_le hu
    rw [Real.coe_toNNReal c hcpos.le] at h
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (h.trans_eq ?_)
    rw [hc]
    congr 1
    field_simp
  have hcover : {σ | u ≤ |X σ|} ⊆ {σ | u ≤ X σ} ∪ {σ | u ≤ (-X) σ} := by
    intro σ (h : u ≤ |X σ|)
    exact le_abs.1 h
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (htail X hsub) (htail (-X) hsub.neg)).trans_eq ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

end D4
