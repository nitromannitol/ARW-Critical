/-
The last step of the strict lower bound (l.251): the density of large cubes is at least every bound
which their means have. The bound on the cube of side `n` is divided by `n^d` and `n` tends to
infinity.
-/
import HighDim.Strict.Pieces
import ArwStacks.FirstStatProb
import ArwStacks.BitLawsStationary

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology ENNReal Classical

namespace ArwHighDim.Strict

/-- The mean number of particles of a cube is small above a density at which it concentrates. -/
private lemma mean_le {d : ℕ} [NeZero d] {ρ δ c : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) (n : ℕ)
    (hn : 1 ≤ n)
    (hbad : (gridNet d (cube d n)).stat parityBits
        {η | δ < |(∑ x, bitReal (η x)) / (n : ℝ) ^ d - ρ|}
      ≤ ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ d))) :
    ∫ η, ∑ i, bitReal (η i) ∂(gridNet d (cube d n)).stat parityBits
      ≤ (ρ + δ + Real.exp (-c * (n : ℝ) ^ d)) * (n : ℝ) ^ d := by
  set μ := (gridNet d (cube d n)).stat parityBits with hμ
  have : IsProbabilityMeasure μ :=
    Fi.StatProb_of d (cube d n) parityBits (BitLawsStationary_holds (cube d n)).2
  set B : Set (cube d n → Bool) := {η | δ < |(∑ x, bitReal (η x)) / (n : ℝ) ^ d - ρ|} with hB
  have hBm : MeasurableSet B := (Set.toFinite B).measurableSet
  have hnd : (0 : ℝ) < (n : ℝ) ^ d := pow_pos (by exact_mod_cast hn) d
  have hcard : (cube d n).card = n ^ d := by simp [cube, Fintype.card_piFinset]
  have hle : ∀ η : cube d n → Bool, ∑ i, bitReal (η i) ≤ (n : ℝ) ^ d := by
    intro η
    have h1 : ∑ i, bitReal (η i) ≤ ∑ _i : cube d n, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => by unfold bitReal; split <;> norm_num
    simpa [Fintype.card_coe, hcard] using h1
  have hpt : ∀ η : cube d n → Bool,
      ∑ i, bitReal (η i) ≤ (ρ + δ) * (n : ℝ) ^ d + B.indicator (fun _ => (n : ℝ) ^ d) η := by
    intro η
    by_cases h : η ∈ B
    · rw [Set.indicator_of_mem h]
      have := mul_nonneg (add_nonneg hρ hδ) hnd.le
      linarith [hle η]
    · rw [Set.indicator_of_notMem h, add_zero, ← div_le_iff₀ hnd]
      have h'' : ¬ δ < |(∑ x, bitReal (η x)) / (n : ℝ) ^ d - ρ| := h
      have h' := (abs_le.mp (not_lt.mp h'')).2
      linarith
  have hint := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite hpt
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const,
    integral_indicator_const _ hBm] at hint
  simp only [probReal_univ, smul_eq_mul] at hint
  have hμB : μ.real B ≤ Real.exp (-c * (n : ℝ) ^ d) :=
    ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hbad
  have := mul_le_mul_of_nonneg_right hμB hnd.le
  nlinarith

/-- **S14** in every dimension `d ≥ 1` (l.251). -/
theorem drivenBound_of (hF : FiniteBound) (hC : CubeEdges) (hN : Numbers) (d : ℕ) [NeZero d]
    (hd1 : 1 ≤ d) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hconc : Concentrates d (fun _ => parityBits) ρ) : lowerBound d ≤ ρ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have h34 := hN d hd1
  have hlog : Real.log (fac d) ≤ -(3 / (4 * (d : ℝ) ^ 2)) := by
    have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
    rw [show -(3 / (4 * (d : ℝ) ^ 2)) = (-(3 / 4)) / (d : ℝ) ^ 2 by ring, le_div_iff₀ hd2]
    linarith
  have hlog0 : 0 ≤ -Real.log (fac d) := by
    have : (0 : ℝ) ≤ 3 / (4 * (d : ℝ) ^ 2) := by positivity
    linarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨c, hc, n0, hn0⟩ := hconc δ hδ
  -- the two sides for a cube of side `n`
  have key : ∀ n : ℕ, max n0 1 ≤ n →
      1 / 2 + ((1 - 1 / (n : ℝ)) * (3 / (4 * d)) - Real.log 2 / d) / 36
        ≤ ρ + δ + Real.exp (-c) ^ n := by
    intro n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hnd : (0 : ℝ) < (n : ℝ) ^ d := pow_pos (by positivity) d
    have h1 := (hF d (cube d n)).trans
      (mean_le hρ.1 hδ.le n hn1 (hn0 n (le_trans (le_max_left _ _) hn)))
    have hcard : ((cube d n).card : ℝ) = (n : ℝ) ^ d := by
      simp [cube, Fintype.card_piFinset]
    have hedge := hC d hd1 n
    have hpow : (n : ℝ) ^ (d - 1) = (n : ℝ) ^ d / n := by
      rw [eq_div_iff (by positivity), ← pow_succ, Nat.sub_add_cancel hd1]
    have hmain : (1 - 1 / (n : ℝ)) * (3 / (4 * d)) * (n : ℝ) ^ d
        ≤ -(edges d (cube d n) * Real.log (fac d)) := by
      have h2 := mul_le_mul_of_nonneg_right hedge hlog0
      have h3 : 0 ≤ (d : ℝ) * (n - 1) * (n : ℝ) ^ (d - 1) :=
        mul_nonneg (mul_nonneg hd0.le (by linarith)) (by positivity)
      have h4 := mul_le_mul_of_nonneg_left
        (show 3 / (4 * (d : ℝ) ^ 2) ≤ -Real.log (fac d) by linarith) h3
      have h5 : (d : ℝ) * (n - 1) * (n : ℝ) ^ (d - 1) * (3 / (4 * (d : ℝ) ^ 2))
          = (1 - 1 / (n : ℝ)) * (3 / (4 * d)) * (n : ℝ) ^ d := by
        rw [hpow]
        have hn0' : (n : ℝ) ≠ 0 := by positivity
        have hd0' : (d : ℝ) ≠ 0 := hd0.ne'
        field_simp
      linarith
    have hlow : (1 / 2 + ((1 - 1 / (n : ℝ)) * (3 / (4 * d)) - Real.log 2 / d) / 36)
        * (n : ℝ) ^ d ≤ lowV d (cube d n) := by
      unfold lowV
      rw [hcard]
      linarith
    have h6 := le_of_mul_le_mul_right (hlow.trans h1) hnd
    have h7 : Real.exp (-c * (n : ℝ) ^ d) ≤ Real.exp (-c) ^ n := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_comm (n : ℝ)]
      have : (n : ℝ) ≤ (n : ℝ) ^ d := by
        simpa using pow_le_pow_right₀ hnR hd1
      exact mul_le_mul_of_nonpos_left this (by linarith)
    linarith
  -- the limit
  have hL : Tendsto (fun n : ℕ => 1 / 2 + ((1 - 1 / (n : ℝ)) * (3 / (4 * d)) - Real.log 2 / d) / 36)
      atTop (𝓝 (lowerBound d)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    have h' := (((h.mul_const (3 / (4 * (d : ℝ)))).sub_const (Real.log 2 / d)).div_const
      36).const_add (1 / 2)
    have he : 1 / 2 + ((1 - 0) * (3 / (4 * (d : ℝ))) - Real.log 2 / d) / 36 = lowerBound d := by
      unfold lowerBound
      have hd0' : (d : ℝ) ≠ 0 := hd0.ne'
      field_simp
      ring
    rwa [he] at h'
  have hR : Tendsto (fun n : ℕ => ρ + δ + Real.exp (-c) ^ n) atTop (𝓝 (ρ + δ)) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-c)).le
      (Real.exp_lt_one_iff.mpr (by linarith : -c < 0))
    simpa using h.const_add (ρ + δ)
  exact le_of_tendsto_of_tendsto hL hR (eventually_atTop.2 ⟨max n0 1, key⟩)

/-- **S14** (l.251). -/
theorem LimitStep_holds : LimitStep := fun hF hC hN d _ hd ρ hρ hconc =>
  drivenBound_of hF hC hN d (by omega) ρ hρ hconc

end ArwHighDim.Strict
