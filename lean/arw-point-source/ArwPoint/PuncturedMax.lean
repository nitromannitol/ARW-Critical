/-
The maximum principle with one removable point (l.1158-1170), from the weak maximum principle.
-/
import ArwPoint.Radial

open MeasureTheory Filter
open scoped Topology ContDiff

namespace ArwPoint

open ArwPoint.Moll

theorem PuncturedMax_holds : PuncturedMax := by
  intro hW d hd O hO hOb w hwc ⟨B, hB⟩ hsub hfr x0 hx0 hx0ne
  obtain ⟨R, hR⟩ := hOb.closure.subset_closedBall (0 : E d)
  set D := |R| + 2 with hD
  have hD0 : 0 < D := by positivity
  have hx0n : 0 < ‖x0‖ := norm_pos_iff.2 hx0ne
  set H := (Real.log (D ^ 2) - Real.log (‖x0‖ ^ 2)) / 2 with hH
  have hRD : ∀ z ∈ closure O, ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ‖z‖ ^ 2 + r ^ 2 ≤ D ^ 2 := by
    intro z hz r hr hr1
    have h1 : ‖z‖ ≤ |R| := (mem_closedBall_zero_iff.1 (hR hz)).trans (le_abs_self R)
    have h2 : ‖z‖ ^ 2 ≤ |R| ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : r ^ 2 ≤ 1 := pow_le_one₀ hr hr1
    rw [hD]
    nlinarith [abs_nonneg R]
  have hO0 : IsOpen (O \ {0}) := hO.sdiff isClosed_singleton
  have hw0 : ContinuousOn w (O \ {0}) := hwc.mono (Set.sdiff_subset_sdiff_left subset_closure)
  have key : ∀ ε > 0, w x0 ≤ ε * H := by
    intro ε hε
    set r := min (‖x0‖ / 2) (min 1 (Real.exp (-(|B| / ε)) * D / 2)) with hrdef
    have hr : 0 < r := lt_min (half_pos hx0n) (lt_min one_pos (by positivity))
    have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hrx : r < ‖x0‖ := (min_le_left _ _).trans_lt (half_lt_self hx0n)
    have hrB : r ≤ Real.exp (-(|B| / ε)) * D / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hs : ∀ t : ℝ, 0 ≤ t → 0 < t + r ^ 2 := fun t ht => by positivity
    set h : E d → ℝ := fun x => (Real.log (D ^ 2) - Real.log (‖x‖ ^ 2 + r ^ 2)) / 2 with hhdef
    have hh : ContDiff ℝ ∞ h :=
      (contDiff_const.sub (((contDiff_norm_sq ℝ).add contDiff_const).log
        fun x => (hs _ (sq_nonneg _)).ne')).div_const 2
    have hlap : ∀ x, Laplacian.laplacian h x ≤ 0 := by
      intro x
      have h1 : ∀ t : ℝ, 0 ≤ t → HasDerivAt
          (fun t => (Real.log (D ^ 2) - Real.log (t + r ^ 2)) / 2) (-(t + r ^ 2)⁻¹ / 2) t := by
        intro t ht
        have := ((((hasDerivAt_id t).add_const (r ^ 2)).log (hs t ht).ne').const_sub
          (Real.log (D ^ 2))).div_const 2
        simpa [one_div] using this
      have h2 : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun t => -(t + r ^ 2)⁻¹ / 2)
          (((t + r ^ 2) ^ 2)⁻¹ / 2) t := by
        intro t ht
        have := ((((hasDerivAt_id t).add_const (r ^ 2)).fun_inv (hs t ht).ne').fun_neg).div_const 2
        refine this.congr_deriv ?_
        simp only [id_eq]
        ring
      have e := laplacian_radial (0 : E d)
        (g := fun t => (Real.log (D ^ 2) - Real.log (t + r ^ 2)) / 2)
        (g' := fun t => -(t + r ^ 2)⁻¹ / 2) (g'' := fun t => ((t + r ^ 2) ^ 2)⁻¹ / 2)
        (by simpa [hhdef] using hh) (fun _ => h1 _ (sq_nonneg _))
        (fun _ => h2 _ (sq_nonneg _)) x
      simp only [sub_zero] at e
      rw [hhdef, e]
      have hq := hs _ (sq_nonneg ‖x‖)
      have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have e2 : 4 * ‖x‖ ^ 2 * (((‖x‖ ^ 2 + r ^ 2) ^ 2)⁻¹ / 2)
            + 2 * d * (-(‖x‖ ^ 2 + r ^ 2)⁻¹ / 2)
          = (2 * ‖x‖ ^ 2 - d * (‖x‖ ^ 2 + r ^ 2)) / (‖x‖ ^ 2 + r ^ 2) ^ 2 := by
        field_simp
        ring
      rw [e2]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_right hd2 hq.le, sq_nonneg r]
    set O' := O \ Metric.closedBall (0 : E d) r with hO'def
    have hO' : IsOpen O' := hO.sdiff Metric.isClosed_closedBall
    have hO'0 : O' ⊆ O \ {0} := Set.sdiff_subset_sdiff_right
      (Set.singleton_subset_iff.2 (Metric.mem_closedBall_self hr.le))
    have hclr : ∀ z ∈ closure O', r ≤ ‖z‖ := by
      intro z hz
      have : closure O' ⊆ (Metric.ball (0 : E d) r)ᶜ :=
        closure_minimal (fun y hy h' => hy.2 (Metric.ball_subset_closedBall h'))
          Metric.isOpen_ball.isClosed_compl
      simpa using this hz
    have hcl : closure O' ⊆ closure O \ {0} := fun z hz =>
      ⟨closure_mono Set.sdiff_subset hz, fun h0 => by
        have := hclr z hz
        rw [Set.mem_singleton_iff.1 h0, norm_zero] at this
        linarith⟩
    have hhpos : ∀ z ∈ closure O, 0 ≤ h z := by
      intro z hz
      have := Real.log_le_log (hs _ (sq_nonneg ‖z‖)) (hRD z hz r hr.le hr1)
      simp only [hhdef]
      linarith
    have hle := hW d (by omega) O' hO' (hOb.subset Set.sdiff_subset) (fun x => w x - ε * h x)
      ((hwc.mono hcl).sub (continuous_const.mul hh.continuous).continuousOn)
      (fun φ hφ hφc hφs hφ0 => by
        have hT : Test φ := ⟨hφ, hφc⟩
        have i1 := integrable_mul_laplacian_test hO0 hw0 hT (hφs.trans hO'0)
        have i2 := integrable_mul_laplacian_test hO' hh.continuous.continuousOn hT hφs
        have e : ∫ x, (w x - ε * h x) * Laplacian.laplacian φ x
            = (∫ x, w x * Laplacian.laplacian φ x)
              - ε * ∫ x, h x * Laplacian.laplacian φ x := by
          rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul _)]
          exact integral_congr_ae (Eventually.of_forall fun x => by ring)
        have hh0 : ∫ x, h x * Laplacian.laplacian φ x ≤ 0 := by
          rw [integral_mul_laplacian_test hh hT]
          exact integral_nonpos fun x => mul_nonpos_of_nonpos_of_nonneg (hlap x) (hφ0 x)
        have := hsub φ hφ hφc (hφs.trans hO'0) hφ0
        rw [e]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hε.le hh0])
      (fun z hz => by
        rw [hO'.frontier_eq] at hz
        have hzc := hcl hz.1
        have hz0 : z ≠ 0 := hzc.2
        have hh0 := mul_nonneg hε.le (hhpos z hzc.1)
        by_cases hzO : z ∈ O
        · have hzr : ‖z‖ = r := le_antisymm
            (mem_closedBall_zero_iff.1 (by_contra fun h' => hz.2 ⟨hzO, h'⟩)) (hclr z hz.1)
          have h1 : (r * Real.exp (|B| / ε)) * 2 ≤ D := by
            have := mul_le_mul_of_nonneg_right hrB (Real.exp_pos (|B| / ε)).le
            have e : Real.exp (-(|B| / ε)) * D / 2 * Real.exp (|B| / ε) = D / 2 := by
              rw [Real.exp_neg]
              field_simp
            linarith
          have h2 : 2 * r ^ 2 * Real.exp (|B| / ε) ^ 2 ≤ D ^ 2 := by
            have h3 := pow_le_pow_left₀ (by positivity) h1 2
            nlinarith [sq_nonneg (r * Real.exp (|B| / ε))]
          have h4 := Real.log_le_log (by positivity) h2
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow (Real.exp _),
            Real.log_exp] at h4
          have h5 : |B| ≤ ε * h z := by
            have h6 : |B| / ε ≤ h z := by
              simp only [hhdef, hzr, ← two_mul]
              push_cast at h4
              linarith
            rwa [div_le_iff₀' hε] at h6
          linarith [hB z hzO hz0, le_abs_self B]
        · have : z ∈ frontier O := by
            rw [hO.frontier_eq]
            exact ⟨hzc.1, hzO⟩
          linarith [hfr z this hz0])
      x0 ⟨hx0, fun h' => not_le.2 hrx (mem_closedBall_zero_iff.1 h')⟩
    have h1 : h x0 ≤ H := by
      have := Real.log_le_log (by positivity : 0 < ‖x0‖ ^ 2)
        (le_add_of_nonneg_right (sq_nonneg r))
      simp only [hhdef, hH]
      linarith
    linarith [mul_le_mul_of_nonneg_left h1 hε.le]
  have hH0 : 0 ≤ H := by
    have h1 := hRD x0 (subset_closure hx0) 0 le_rfl zero_le_one
    have := Real.log_le_log (by positivity : 0 < ‖x0‖ ^ 2) (by simpa using h1)
    rw [hH]
    linarith
  by_contra hcon
  push Not at hcon
  have h1 := key (w x0 / (H + 1)) (div_pos hcon (by linarith))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at h1
  linarith

end ArwPoint
