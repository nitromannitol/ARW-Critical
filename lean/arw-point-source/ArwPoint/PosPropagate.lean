/-
A nonnegative superharmonic function which is positive somewhere in a connected open set is
positive there (l.922), from the weak maximum principle.
-/
import ArwPoint.Radial

open MeasureTheory Filter
open scoped Topology ContDiff

namespace ArwPoint

open ArwPoint.Moll

variable {d : ℕ}

private lemma pos_of_pos_center (hW : WeakMax) (hd : 1 ≤ d) {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {U : E d → ℝ} (hU : ContinuousOn U Ω) (h0 : ∀ x ∈ Ω, 0 ≤ U x)
    (hsup : ∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∀ x, 0 ≤ φ x) → ∫ x, U x * Laplacian.laplacian φ x ≤ 0)
    {y : E d} {R : ℝ} (hR : Metric.closedBall y R ⊆ Ω) (hy : 0 < U y)
    {x : E d} (hx : x ∈ Metric.ball y R) : 0 < U x := by
  have hR0 : 0 ≤ R := dist_nonneg.trans (Metric.mem_ball.1 hx).le
  have hyΩ := hR (Metric.mem_closedBall_self hR0)
  obtain ⟨r, hr, hrU⟩ : ∃ r > 0, ∀ z ∈ Metric.closedBall y r, U y / 2 ≤ U z := by
    have h : ∀ᶠ z in 𝓝 y, U y / 2 < U z :=
      (hU.continuousAt (hΩ.mem_nhds hyΩ)).eventually_const_lt (by linarith)
    obtain ⟨r, hr, h'⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h
    exact ⟨r, hr, fun z hz => (h' hz).le⟩
  by_cases hxr : x ∈ Metric.closedBall y r
  · linarith [hrU x hxr]
  have hxR : ‖x - y‖ < R := mem_ball_iff_norm.1 hx
  -- the barrier
  set α : ℝ := d / r ^ 2 with hα
  have hα0 : 0 < α := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  set g : ℝ → ℝ := fun t => Real.exp (-α * t) - Real.exp (-α * R ^ 2) with hg
  set v : E d → ℝ := fun z => g (‖z - y‖ ^ 2) with hvdef
  have hv : ContDiff ℝ ∞ v :=
    ((contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).exp).sub contDiff_const
  have hlap : ∀ z, Laplacian.laplacian v z
      = (4 * α ^ 2 * ‖z - y‖ ^ 2 - 2 * d * α) * Real.exp (-α * ‖z - y‖ ^ 2) := by
    intro z
    have h1 : ∀ t : ℝ, HasDerivAt g (-α * Real.exp (-α * t)) t := fun t => by
      have := (((hasDerivAt_id t).const_mul (-α)).exp).sub_const (Real.exp (-α * R ^ 2))
      simpa [hg, mul_comm] using this
    have h2 : ∀ t : ℝ, HasDerivAt (fun t => -α * Real.exp (-α * t))
        (α ^ 2 * Real.exp (-α * t)) t := fun t => by
      have := (((hasDerivAt_id t).const_mul (-α)).exp).const_mul (-α)
      refine this.congr_deriv ?_
      simp only [id_eq]
      ring
    rw [hvdef, laplacian_radial y (g'' := fun t => α ^ 2 * Real.exp (-α * t)) hv
      (fun _ => h1 _) (fun _ => h2 _) z]
    ring
  set O : Set (E d) := Metric.ball y R \ Metric.closedBall y r with hOdef
  have hO : IsOpen O := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hcl : closure O ⊆ Metric.closedBall y R :=
    (closure_mono Set.sdiff_subset).trans Metric.closure_ball_subset_closedBall
  have hOΩ : O ⊆ Ω := Set.sdiff_subset.trans (Metric.ball_subset_closedBall.trans hR)
  have hle := hW d hd O hO (Metric.isBounded_ball.subset Set.sdiff_subset)
    (fun z => U y / 2 * v z - U z)
    (((continuous_const.mul hv.continuous).continuousOn).sub (hU.mono (hcl.trans hR)))
    (fun φ hφ hφc hφs hφ0 => by
      have hT : Test φ := ⟨hφ, hφc⟩
      have i1 := integrable_mul_laplacian_test hO hv.continuous.continuousOn hT hφs
      have i2 := integrable_mul_laplacian_test hΩ hU hT (hφs.trans hOΩ)
      have e : ∫ z, (U y / 2 * v z - U z) * Laplacian.laplacian φ z
          = U y / 2 * (∫ z, v z * Laplacian.laplacian φ z)
            - ∫ z, U z * Laplacian.laplacian φ z := by
        rw [← integral_const_mul, ← integral_sub (i1.const_mul _) i2]
        exact integral_congr_ae (Eventually.of_forall fun z => by ring)
      have hv0 : 0 ≤ ∫ z, v z * Laplacian.laplacian φ z := by
        rw [integral_mul_laplacian_test hv hT]
        refine integral_nonneg fun z => ?_
        by_cases hz : z ∈ tsupport φ
        · refine mul_nonneg ?_ (hφ0 z)
          have hzr : r < ‖z - y‖ := by simpa [dist_eq_norm] using (hφs hz).2
          have h4 : α * r ^ 2 = d := by rw [hα]; field_simp
          have h5 : r ^ 2 ≤ ‖z - y‖ ^ 2 := pow_le_pow_left₀ hr.le hzr.le 2
          rw [hlap]
          refine mul_nonneg ?_ (Real.exp_pos _).le
          nlinarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg α), sq_nonneg α,
            mul_nonneg hα0.le (Nat.cast_nonneg (α := ℝ) d)]
        · simp [image_eq_zero_of_notMem_tsupport hz]
      have := hsup φ hφ hφc (hφs.trans hOΩ) hφ0
      rw [e]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ U y / 2) hv0])
    (fun z hz => by
      rw [hO.frontier_eq] at hz
      have hzR := hcl hz.1
      by_cases hzr : z ∈ Metric.closedBall y r
      · have h1 : v z ≤ 1 := by
          have : Real.exp (-α * ‖z - y‖ ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖z - y‖])
          simp only [hvdef, hg]
          linarith [Real.exp_pos (-α * R ^ 2)]
        nlinarith [hrU z hzr, mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ U y / 2)]
      · have h1 : ‖z - y‖ = R := by
          rw [← dist_eq_norm]
          refine le_antisymm (Metric.mem_closedBall.1 hzR) (not_lt.1 fun h => hz.2 ⟨?_, hzr⟩)
          exact Metric.mem_ball.2 h
        have h2 : v z = 0 := by simp [hvdef, hg, h1]
        simp only [h2, mul_zero, zero_sub, neg_nonpos]
        exact h0 z (hR hzR))
    x ⟨hx, hxr⟩
  have hvx : 0 < v x := by
    have h1 : ‖x - y‖ ^ 2 < R ^ 2 := pow_lt_pow_left₀ hxR (norm_nonneg _) two_ne_zero
    have : Real.exp (-α * R ^ 2) < Real.exp (-α * ‖x - y‖ ^ 2) :=
      Real.exp_lt_exp.2 (by nlinarith)
    simp only [hvdef, hg]
    linarith
  nlinarith [mul_pos (half_pos hy) hvx]

theorem PosPropagate_holds : PosPropagate := by
  intro hW d hd Ω hΩ hpre U hU h0 hsup ⟨x0, hx0, hpos⟩ x hx
  have step : ∀ z ∈ Ω, z ∈ closure {w | w ∈ Ω ∧ 0 < U w} → 0 < U z := by
    intro z hz hcl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ z hz
    obtain ⟨y, hy, hzy⟩ := Metric.mem_closure_iff.1 hcl (ε / 3) (by positivity)
    refine pos_of_pos_center hW hd hΩ hU h0 hsup (y := y) (R := ε / 2) ?_ hy.2 ?_
    · intro w hw
      apply hball
      rw [Metric.mem_ball]
      have := dist_triangle w y z
      rw [dist_comm y z] at this
      linarith [Metric.mem_closedBall.1 hw]
    · rw [Metric.mem_ball]
      linarith
  have hS : IsOpen {w | w ∈ Ω ∧ 0 < U w} := hU.isOpen_inter_preimage hΩ isOpen_Ioi
  have := hpre.subset_of_closure_inter_subset hS ⟨x0, hx0, hx0, hpos⟩
    (fun z hz => ⟨hz.2, step z hz.2 hz.1⟩)
  exact (this hx).2

end ArwPoint
