/- `pairKappa` is continuous, turns the test `φ_ε^x` into the scale `ε r`, is `1 + O(r²)` near
zero and `O(r^{-4})` at infinity. -/
import D4.Stage3.Pieces
import D4.Stage2.All2
import D4.Stage2.Proofs.Q2_variance

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

private lemma SH1b_pairBounds_integrable {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ) {ψ : E4 → ℝ}
    (hψ : IsTestFn Set.univ ψ) (r : ℝ) :
    Integrable (fun p : E4 × E4 => kappa χ (r • (p.1 - p.2)) * (ψ p.1 * ψ p.2))
      ((volume : Measure E4).prod (volume : Measure E4)) := by
  have hκc := (S07_kappa_proved χ hχ).1
  have hψi : Integrable ψ := hψ.1.continuous.integrable_of_hasCompactSupport hψ.2.1
  refine (hψi.mul_prod hψi).bdd_mul (c := |4 * nuStar ^ 2 / (moment χ 4 * (2 * Real.pi) ^ 4)| *
    ∫ ξ : E4, χ (‖ξ‖ / 2)) ?_ (ae_of_all _ fun p => ?_)
  · exact (hκc.comp ((continuous_fst.sub continuous_snd).const_smul r)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact Q2_variance_kappa_bound hχ _

private lemma SH1b_pairBounds_iterate {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ) {ψ : E4 → ℝ}
    (hψ : IsTestFn Set.univ ψ) (r : ℝ) :
    pairKappa χ ψ r = ∫ u, (∫ v, kappa χ (r • (u - v)) * ψ v) * ψ u := by
  unfold pairKappa
  rw [Measure.volume_eq_prod, integral_prod _ (SH1b_pairBounds_integrable hχ hψ r)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  ring

private lemma SH1b_pairBounds_cont {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ) {φ : E4 → ℝ}
    (hφ : IsTestFn Set.univ φ) : Continuous (pairKappa χ φ) := by
  have hκc := (S07_kappa_proved χ hχ).1
  have hφc : Continuous φ := hφ.1.continuous
  have hφi : Integrable φ := hφc.integrable_of_hasCompactSupport hφ.2.1
  have hgg : Integrable (fun p : E4 × E4 => φ p.1 * φ p.2) := hφi.mul_prod hφi
  set M : ℝ := |4 * nuStar ^ 2 / (moment χ 4 * (2 * Real.pi) ^ 4)| *
    ∫ ξ : E4, χ (‖ξ‖ / 2) with hM
  refine continuous_of_dominated (F := fun (r : ℝ) (p : E4 × E4) =>
    kappa χ (r • (p.1 - p.2)) * (φ p.1 * φ p.2)) (bound := fun p => M * |φ p.1 * φ p.2|)
    (fun r => ?_) (fun r => ae_of_all _ fun p => ?_) (hgg.abs.const_mul M)
    (ae_of_all _ fun p => ?_)
  · exact (SH1b_pairBounds_integrable hχ hφ r).aestronglyMeasurable
  · rw [norm_mul, Real.norm_eq_abs (kappa χ _), Real.norm_eq_abs (φ p.1 * φ p.2)]
    exact mul_le_mul_of_nonneg_right (Q2_variance_kappa_bound hχ _) (abs_nonneg _)
  · exact (hκc.comp (continuous_id.smul continuous_const)).mul continuous_const

private lemma SH1b_pairBounds_scale {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ) {φ : E4 → ℝ}
    (hφ : IsTestFn Set.univ φ) (x : E4) (ε r : ℝ) (hε : 0 < ε) :
    pairKappa χ (shrink ε x φ) r = pairKappa χ φ (ε * r) := by
  rw [SH1b_pairBounds_iterate hχ (isTestFn_shrink hφ hε x),
    SH1b_pairBounds_iterate hχ hφ,
    integral_shrink_mul φ (fun u => ∫ v, kappa χ (r • (u - v)) * shrink ε x φ v) hε x]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only
  rw [integral_shrink_mul φ (fun v => kappa χ (r • (x + ε • u - v))) hε x]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  have e : r • (x + ε • u - (x + ε • v)) = (ε * r) • (u - v) := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, smul_smul, mul_comm]
  simp only [e]

private lemma SH1b_pairBounds_zero {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ) {φ : E4 → ℝ}
    (hφ : IsTestFn Set.univ φ) (h1 : ∫ z, φ z = 1) :
    ∃ C : ℝ, ∀ r : ℝ, |pairKappa χ φ r - 1| ≤ C * r ^ 2 := by
  obtain ⟨-, -, Cκ, hCκ⟩ := S07_kappa_proved χ hχ
  have hφi : Integrable φ := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
  have hgg : Integrable (fun p : E4 × E4 => φ p.1 * φ p.2) := hφi.mul_prod hφi
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ w, φ w ≠ 0 → ‖w‖ ≤ R := by
    obtain ⟨R, hR⟩ := hφ.2.1.isCompact.isBounded.subset_closedBall (0 : E4)
    refine ⟨R, fun w hw => ?_⟩
    have := hR (subset_tsupport φ hw)
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  have hone : ∫ p : E4 × E4, φ p.1 * φ p.2 = 1 := by
    rw [Measure.volume_eq_prod, integral_prod_mul, h1, one_mul]
  set A : ℝ := |Cκ| * (2 * R) ^ 2 with hA
  refine ⟨A * ∫ p : E4 × E4, |φ p.1 * φ p.2|, fun r => ?_⟩
  have hi : Integrable (fun p : E4 × E4 => kappa χ (r • (p.1 - p.2)) * (φ p.1 * φ p.2)) :=
    SH1b_pairBounds_integrable hχ hφ r
  have e : pairKappa χ φ r - 1 =
      ∫ p : E4 × E4, (kappa χ (r • (p.1 - p.2)) - 1) * (φ p.1 * φ p.2) := by
    unfold pairKappa
    conv_lhs => rw [← hone]
    rw [← integral_sub hi hgg]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    ring
  rw [e, ← Real.norm_eq_abs, mul_right_comm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hgg.abs.const_mul _) (ae_of_all _ fun p => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs (φ p.1 * φ p.2)]
  by_cases hz : φ p.1 * φ p.2 = 0
  · simp [hz]
  obtain ⟨z1, z2⟩ := mul_ne_zero_iff.1 hz
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h3 : ‖p.1 - p.2‖ ≤ 2 * R :=
    (norm_sub_le _ _).trans (by linarith [hR _ z1, hR _ z2])
  obtain ⟨k0, k1⟩ := hCκ (r • (p.1 - p.2))
  rw [abs_sub_comm, abs_of_nonneg k0]
  refine k1.trans ?_
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hA]
  calc Cκ * (r ^ 2 * ‖p.1 - p.2‖ ^ 2) ≤ |Cκ| * (r ^ 2 * (2 * R) ^ 2) :=
        mul_le_mul (le_abs_self _)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h3 2) (sq_nonneg _))
          (by positivity) (abs_nonneg _)
    _ = |Cκ| * (2 * R) ^ 2 * r ^ 2 := by ring

private lemma SH1b_pairBounds_infty {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ) {φ : E4 → ℝ}
    (hφ : IsTestFn Set.univ φ) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → |pairKappa χ φ r| ≤ C / r ^ 4 := by
  obtain ⟨R, hR1, -, hrange⟩ := S02_range_proved χ hχ
  have hφi : Integrable φ := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
  obtain ⟨Mφ, hMφ⟩ := hφ.2.1.exists_bound_of_continuous hφ.1.continuous
  have hMφ0 : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ 0)
  set M : ℝ := |4 * nuStar ^ 2 / (moment χ 4 * (2 * Real.pi) ^ 4)| *
    ∫ ξ : E4, χ (‖ξ‖ / 2) with hM
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (Q2_variance_kappa_bound hχ 0)
  set V : ℝ := (volume : Measure E4).real (Metric.ball 0 1) with hV
  refine ⟨M * Mφ * R ^ 4 * V * ∫ u, |φ u|, fun r hr => ?_⟩
  have hin : ∀ u : E4, ‖∫ v, kappa χ (r • (u - v)) * φ v‖ ≤ M * Mφ * ((R / r) ^ 4 * V) := by
    intro u
    have hfin : volume (Metric.closedBall u (R / r)) ≠ ∞ :=
      (isCompact_closedBall u (R / r)).measure_lt_top.ne
    have hind : Integrable ((Metric.closedBall u (R / r)).indicator fun _ => M * Mφ) :=
      (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const hfin)
    refine (norm_integral_le_of_norm_le hind (ae_of_all _ fun v => ?_)).trans ?_
    · by_cases hv : v ∈ Metric.closedBall u (R / r)
      · rw [Set.indicator_of_mem hv, norm_mul]
        refine mul_le_mul ?_ (hMφ v) (norm_nonneg _) hM0
        rw [Real.norm_eq_abs]
        exact Q2_variance_kappa_bound hχ _
      · rw [Set.indicator_of_notMem hv, hrange, zero_mul, norm_zero]
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, not_le, div_lt_iff₀ hr] at hv
        rw [norm_smul, Real.norm_of_nonneg hr.le, mul_comm]
        exact hv
    · rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul,
        Measure.addHaar_real_closedBall (volume : Measure E4) u
          (div_nonneg (zero_le_one.trans hR1) hr.le), finrank_euclideanSpace_fin, ← hV]
      exact le_of_eq (by ring)
  rw [SH1b_pairBounds_iterate hχ hφ, ← Real.norm_eq_abs]
  have e : M * Mφ * R ^ 4 * V * (∫ u, |φ u|) / r ^ 4 =
      ∫ u, M * Mφ * ((R / r) ^ 4 * V) * |φ u| := by
    rw [integral_const_mul, div_pow]
    ring
  rw [e]
  refine norm_integral_le_of_norm_le (hφi.abs.const_mul _) (ae_of_all _ fun u => ?_)
  rw [norm_mul, Real.norm_eq_abs (φ u)]
  exact mul_le_mul_of_nonneg_right (hin u) (abs_nonneg _)

theorem SH1b_pairBounds_holds : SH1b_pairBounds := by
  intro χ hχ φ hφ
  refine ⟨SH1b_pairBounds_cont hχ hφ, SH1b_pairBounds_scale hχ hφ, fun h1 => ?_⟩
  obtain ⟨C1, h1'⟩ := SH1b_pairBounds_zero hχ hφ h1
  obtain ⟨C2, h2'⟩ := SH1b_pairBounds_infty hχ hφ
  refine ⟨max C1 C2, fun r _ => ?_, fun r hr => ?_⟩
  · exact (h1' r).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
    exact (h2' r hr0).trans (div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg hr0.le _))

end D4
