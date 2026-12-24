/-
The odometer divided by its mean tends to one in `L²`: the variance is at most of order
`log j` and the mean is of order `log j`.
-/
import D4.Stage3.Pieces
import D4.Stage2.All2
import Mathlib.Probability.Moments.SubGaussian

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

theorem RT1_l2_mean (ν : ℝ) (hν : 0 < ν) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ j : ℕ in atTop,
      c₁ * Real.log j ≤ Sandpile.meanOdometer (massesLaw ν) j := by
  obtain ⟨C, h⟩ := MeanIntro_proved
  have hr : 0 < ν / nuStar := by
    have : 0 < nuStar := by
      unfold nuStar
      positivity
    positivity
  have hlog : Tendsto (fun j : ℕ => Real.log j) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨ν / nuStar / 2, by positivity, ?_⟩
  filter_upwards [(h ν hν).eventually_const_lt (show C - 1 < C by linarith),
    hlog.eventually (Real.isLittleO_log_id_atTop.def (show (0 : ℝ) < 1 / 3 by norm_num)),
    hlog.eventually_ge_atTop (4 * (1 - C)), hlog.eventually_ge_atTop 0] with j h1 h2 h3 h4
  rw [Real.norm_eq_abs, id, Real.norm_of_nonneg h4] at h2
  have h5 := (le_abs_self _).trans h2
  have h6 : Real.log j / 2 ≤
      Sandpile.meanOdometer (massesLaw ν) j / (ν / nuStar) := by linarith
  rw [le_div_iff₀ hr] at h6
  linarith

private theorem RT1_l2_secondMoment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) (hX : HasSubgaussianMGF X c.toNNReal P) :
    ∫ ω, X ω ^ 2 ∂P ≤ 8 * (c + 1) := by
  set l : ℝ := (Real.sqrt (c + 1))⁻¹ with hl
  have hl2 : l ^ 2 = (c + 1)⁻¹ := by
    rw [hl, inv_pow, Real.sq_sqrt (by linarith)]
  have hmgf : ∀ t : ℝ, t ^ 2 = l ^ 2 → ∫ ω, Real.exp (t * X ω) ∂P ≤ 2 := by
    intro t ht
    refine (hX.mgf_le t).trans ?_
    rw [Real.coe_toNNReal c hc, ht, hl2]
    have h1 : c * (c + 1)⁻¹ / 2 ≤ Real.log 2 := by
      have h2 : c * (c + 1)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by linarith)]
        linarith
      have := Real.log_two_gt_d9
      linarith
    exact (Real.exp_le_exp.2 h1).trans_eq (Real.exp_log two_pos)
  have hpt : ∀ ω, X ω ^ 2 ≤
      2 * (c + 1) * (Real.exp (l * X ω) + Real.exp (-l * X ω)) := by
    intro ω
    have h1 := Real.quadratic_le_exp_of_nonneg (abs_nonneg (l * X ω))
    have h2 := Real.exp_abs_le (l * X ω)
    rw [sq_abs, mul_pow, hl2] at h1
    rw [neg_mul]
    have h3 : (c + 1)⁻¹ * X ω ^ 2 ≤
        2 * (Real.exp (l * X ω) + Real.exp (-(l * X ω))) := by
      have := abs_nonneg (l * X ω)
      linarith
    rw [inv_mul_le_iff₀ (by linarith)] at h3
    linarith
  have hi1 := hX.integrable_exp_mul l
  have hi2 := hX.integrable_exp_mul (-l)
  refine (integral_mono (hX.memLp 2).integrable_sq ((hi1.add hi2).const_mul _) hpt).trans ?_
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add hi1 hi2]
  have h1 := hmgf l rfl
  have h2 := hmgf (-l) (neg_sq l)
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2)
    (show 0 ≤ 2 * (c + 1) by linarith)
  linarith

theorem RT1_l2_holds : RT1_l2 := by
  intro hE hL ν hν x
  obtain ⟨C, hC, hgrow⟩ := hL.2
  set M : ℕ → ℝ := fun j => Sandpile.meanOdometer (massesLaw ν) j with hM
  set X : ℕ → (Z4 → ℝ) → ℝ := fun j σ => Sandpile.odometer σ j x - M j with hX
  set c : ℕ → ℝ := fun j => Real.pi ^ 2 * ν ^ 2 * greenSum j / 4 with hc
  have hG : ∀ j, 0 ≤ greenSum j := fun j =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Sandpile.heatKernel_nonneg _ _ _
  have hc0 : ∀ j, 0 ≤ c j := fun j => by
    have := hG j
    positivity
  have hsub : ∀ j, HasSubgaussianMGF (X j) (c j).toNNReal (massesLaw ν) := by
    intro j
    refine ⟨fun l => (hE ν hν j x l).1, fun l => ?_⟩
    refine (hE ν hν j x l).2.trans_eq ?_
    rw [Real.coe_toNNReal _ (hc0 j), hc]
    congr 1
    ring
  refine ⟨fun j => ?_, ?_⟩
  · have h : MemLp (X j) 2 (massesLaw ν) := by exact_mod_cast (hsub j).memLp 2
    have h' := h.add (memLp_const (M j))
    convert h' using 1
    funext σ
    simp [hX]
  have hlog : Tendsto (fun j : ℕ => Real.log j) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨c₁, hc₁, hlow⟩ := RT1_l2_mean ν hν
  set A : ℝ := 4 * Real.pi ^ 2 * ν ^ 2 * C ^ 2 / c₁ ^ 2 with hA
  set B : ℝ := 8 / c₁ ^ 2 with hB
  have hlim : Tendsto (fun j : ℕ => A * (Real.log j)⁻¹ + B * (Real.log j)⁻¹ ^ 2)
      atTop (𝓝 0) := by
    have h := hlog.inv_tendsto_atTop
    simpa using (h.const_mul A).add ((h.pow 2).const_mul B)
  refine squeeze_zero' (Eventually.of_forall fun j => integral_nonneg fun σ => sq_nonneg _)
    ?_ hlim
  filter_upwards [hlow, hlog.eventually_gt_atTop 0, eventually_ge_atTop 2] with j h1 h2 h3
  have hMpos : 0 < M j := lt_of_lt_of_le (mul_pos hc₁ h2) h1
  have hEq : ∫ σ, (Sandpile.odometer σ j x / M j - 1) ^ 2 ∂massesLaw ν =
      (∫ σ, X j σ ^ 2 ∂massesLaw ν) / M j ^ 2 := by
    rw [← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only [hX]
    have := hMpos.ne'
    field_simp
  have hj : (2 : ℝ) ≤ j := by exact_mod_cast h3
  have hlog2 : Real.log (j + 2) ≤ 2 * Real.log j := by
    have h : (j : ℝ) + 2 ≤ (j : ℝ) ^ 2 := by nlinarith
    have h' := Real.log_le_log (by positivity) h
    rwa [Real.log_pow, Nat.cast_ofNat] at h'
  have hGle : greenSum j ≤ 2 * C ^ 2 * Real.log j := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hgrow j) 2
    have h0 : 0 ≤ Real.log (j + 2) := Real.log_nonneg (by linarith)
    rw [Real.sq_sqrt (hG j), mul_pow, Real.sq_sqrt h0] at h
    nlinarith [mul_le_mul_of_nonneg_left hlog2 (sq_nonneg C)]
  have hnum : ∫ σ, X j σ ^ 2 ∂massesLaw ν ≤
      4 * Real.pi ^ 2 * ν ^ 2 * C ^ 2 * Real.log j + 8 := by
    refine (RT1_l2_secondMoment (hc0 j) (hsub j)).trans ?_
    have h := mul_le_mul_of_nonneg_left hGle
      (show 0 ≤ 2 * Real.pi ^ 2 * ν ^ 2 by positivity)
    simp only [hc]
    linarith
  show ∫ σ, (Sandpile.odometer σ j x / M j - 1) ^ 2 ∂massesLaw ν ≤ _
  rw [hEq]
  have hden : (c₁ * Real.log j) ^ 2 ≤ M j ^ 2 :=
    pow_le_pow_left₀ (mul_pos hc₁ h2).le h1 2
  have hsq : 0 < (c₁ * Real.log j) ^ 2 := pow_pos (mul_pos hc₁ h2) 2
  refine (div_le_div₀ (by positivity) hnum hsq hden).trans_eq ?_
  have := h2.ne'
  have := hc₁.ne'
  rw [hA, hB]
  field_simp

end D4
