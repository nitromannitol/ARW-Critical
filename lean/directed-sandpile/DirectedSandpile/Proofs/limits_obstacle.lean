-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
Lemma limits (iii) (l. 1163-1173): the obstacle problem and the saturation of the constraint.

-/
import DirectedSandpile.Defs
import DirectedSandpile.FbarDefs
import DirectedSandpile.Proofs.Phi_continuousOn
import DirectedSandpile.Proofs.compactness
import DirectedSandpile.Proofs.limits_viscosity

open MeasureTheory Filter Topology
open scoped ContDiff

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

/-- Taylor's formula of the second order at `z0`, with an error `o(|z - z0|²)`. -/
theorem limits_obstacle_taylor (φ : ℝ × Rd d → ℝ) (z0 : ℝ × Rd d)
    (hφ : ContDiffAt ℝ ∞ φ z0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 z0, |φ z - φ z0 - fderiv ℝ φ z0 (z - z0)
      - (1 / 2) * fderiv ℝ (fderiv ℝ φ) z0 (z - z0) (z - z0)| ≤ ε * ‖z - z0‖ ^ 2 := by
  set H := fderiv ℝ (fderiv ℝ φ) z0 with hH
  have h2 : ContDiffAt ℝ 2 φ z0 := hφ.of_le (WithTop.coe_le_coe.2 le_top)
  have hsym : ∀ a b, H a b = H b a := fun a b =>
    (h2.isSymmSndFDerivAt (by simp)).eq a b
  have hdiff : ∀ᶠ z in 𝓝 z0, DifferentiableAt ℝ φ z := by
    filter_upwards [h2.eventually (by simp)] with z hz
    exact hz.differentiableAt (by norm_num)
  have hD : HasFDerivAt (fderiv ℝ φ) H z0 :=
    ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hlo := hD.isLittleO.def hε
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hdiff.and hlo)
  filter_upwards [Metric.ball_mem_nhds z0 hr] with z hz
  set g : ℝ × Rd d → ℝ := fun y => φ y - φ z0 - fderiv ℝ φ z0 (y - z0)
    - (1 / 2) * H (y - z0) (y - z0) with hg
  have hsub : Metric.closedBall z0 ‖z - z0‖ ⊆ Metric.ball z0 r := by
    refine Metric.closedBall_subset_ball ?_
    rwa [← dist_eq_norm]
  have hderiv : ∀ y ∈ Metric.closedBall z0 ‖z - z0‖,
      HasFDerivAt g (fderiv ℝ φ y - fderiv ℝ φ z0 - H (y - z0)) y := by
    intro y hy
    have h1 : HasFDerivAt φ (fderiv ℝ φ y) y := (hball y (hsub hy)).1.hasFDerivAt
    have hsh : HasFDerivAt (fun y : ℝ × Rd d => y - z0) (ContinuousLinearMap.id ℝ (ℝ × Rd d)) y :=
      (hasFDerivAt_id y).sub_const z0
    have h3 : HasFDerivAt (fun y => fderiv ℝ φ z0 (y - z0)) (fderiv ℝ φ z0) y := by
      have := (fderiv ℝ φ z0).hasFDerivAt.comp y hsh
      rwa [ContinuousLinearMap.comp_id] at this
    have h4 : HasFDerivAt (fun y => H (y - z0) (y - z0)) ((2 : ℝ) • H (y - z0)) y := by
      have h5 : HasFDerivAt (fun y => H (y - z0)) H y := by
        have := H.hasFDerivAt.comp y hsh
        rwa [ContinuousLinearMap.comp_id] at this
      refine (h5.clm_apply hsh).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun a => ?_
      change H (y - z0) a + H a (y - z0) = (2 : ℝ) * H (y - z0) a
      rw [hsym a]
      ring
    refine (((h1.sub_const (φ z0)).sub h3).sub (h4.const_mul (1 / 2))).congr_fderiv ?_
    rw [smul_smul]
    norm_num
  have hbound : ∀ y ∈ Metric.closedBall z0 ‖z - z0‖,
      ‖fderiv ℝ φ y - fderiv ℝ φ z0 - H (y - z0)‖ ≤ ε * ‖z - z0‖ := by
    intro y hy
    refine (hball y (hsub hy)).2.trans (mul_le_mul_of_nonneg_left ?_ hε.le)
    rwa [← dist_eq_norm]
  have h := (convex_closedBall z0 ‖z - z0‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y hy => (hderiv y hy).hasFDerivWithinAt) hbound
    (Metric.mem_closedBall_self (norm_nonneg _))
    (show z ∈ Metric.closedBall z0 ‖z - z0‖ by rw [Metric.mem_closedBall, dist_eq_norm])
  have g0 : g z0 = 0 := by simp [hg]
  rw [g0, sub_zero, Real.norm_eq_abs] at h
  exact h.trans (le_of_eq (by ring))

/-- The formula of l. 1166: a smooth function is its quadratic polynomial up to `o(ρ)`. -/
theorem limits_obstacle_rho (φ : ℝ × Rd d → ℝ) (z0 : ℝ × Rd d) (hφ : ContDiffAt ℝ ∞ φ z0)
    (θ : ℝ) (hθ : 0 < θ) :
    ∀ᶠ z in 𝓝 z0, |φ z - φ z0 - psi 0 z0 (WithLp.toLp 2 fun i => dx i φ z0) (symHess φ z0)
      (dt φ z0) z| ≤ θ * rho z0 z := by
  set H := fderiv ℝ (fderiv ℝ φ) z0 with hH
  set et : ℝ × Rd d := (1, 0) with het
  set ex : Fin d → ℝ × Rd d := fun i => (0, EuclideanSpace.single i 1) with hex
  have h2 : ContDiffAt ℝ 2 φ z0 := hφ.of_le (WithTop.coe_le_coe.2 le_top)
  have hD : HasFDerivAt (fderiv ℝ φ) H z0 :=
    ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hhess : ∀ i j, hess φ z0 i j = H (ex i) (ex j) := by
    intro i j
    have h1 : HasFDerivAt (fun y => fderiv ℝ φ y (ex j)) (H.flip (ex j)) z0 := by
      have := hD.clm_apply (hasFDerivAt_const (ex j) z0)
      simpa using this
    change fderiv ℝ (fun y => fderiv ℝ φ y (ex j)) z0 (ex i) = H (ex i) (ex j)
    rw [h1.fderiv]
    rfl
  clear_value H
  set C : ℝ := ‖H‖ * ‖et‖ * ‖et‖ + 2 * ‖H‖ * ‖et‖ + 1 with hC
  have hC0 : 0 < C := by positivity
  set η : ℝ := min 1 (θ / (2 * C)) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  filter_upwards [limits_obstacle_taylor φ z0 hφ (θ / 2) (by positivity),
    Metric.ball_mem_nhds z0 hη0] with z hz hzη
  set τ : ℝ := z.1 - z0.1 with hτ
  set ξ : Rd d := z.2 - z0.2 with hξ
  set X : ℝ × Rd d := ∑ i, ξ i • ex i with hX
  have hXval : X = (0, ξ) := by
    refine Prod.ext ?_ ?_
    · simp [hX, hex, Prod.fst_sum]
    · rw [hX, Prod.snd_sum]
      simp only [hex, Prod.smul_snd]
      have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr ξ
      simpa using h
  have hsplit : z - z0 = τ • et + X := by
    rw [hXval, het]
    refine Prod.ext ?_ ?_
    · simp [hτ]
    · simp [hξ]
  have hXn : ‖X‖ = ‖ξ‖ := by
    rw [hXval, Prod.norm_def]
    simp
  have hn : ‖z - z0‖ < η := by rwa [← dist_eq_norm]
  have hnorm : ‖z - z0‖ = max |τ| ‖ξ‖ := by
    rw [Prod.norm_def]
    rfl
  have hτη : |τ| < η := lt_of_le_of_lt (by rw [hnorm]; exact le_max_left _ _) hn
  have hξη : ‖ξ‖ < η := lt_of_le_of_lt (by rw [hnorm]; exact le_max_right _ _) hn
  have hη1 : η ≤ 1 := min_le_left _ _
  have hrho : rho z0 z = ‖ξ‖ ^ 2 + |τ| := rfl
  have hrho0 : 0 ≤ rho z0 z := by rw [hrho]; positivity
  have hsq : ‖z - z0‖ ^ 2 ≤ rho z0 z := by
    rw [hnorm, hrho]
    have h1 : τ ^ 2 ≤ |τ| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg τ, hτη.trans_le hη1]
    rcases le_total |τ| ‖ξ‖ with h | h
    · rw [max_eq_right h]
      linarith [abs_nonneg τ]
    · rw [max_eq_left h, sq_abs]
      nlinarith [norm_nonneg ξ]
  -- the first derivative
  have h1 : fderiv ℝ φ z0 (z - z0) = τ * dt φ z0 + ∑ i, ξ i * dx i φ z0 := by
    rw [hsplit, map_add, map_smul, hX, map_sum]
    simp only [map_smul, smul_eq_mul]
    rfl
  -- the second derivative in space
  have h3 : H X X = ∑ i, ∑ j, ξ i * H (ex i) (ex j) * ξ j := by
    conv_lhs => rw [hX]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h4 : ∑ i, ∑ j, ξ i * (symHess φ z0).1 i j * ξ j = H X X := by
    have e : ∀ i j, (symHess φ z0).1 i j = (2 : ℝ)⁻¹ * (H (ex i) (ex j) + H (ex j) (ex i)) := by
      intro i j
      change (2 : ℝ)⁻¹ * (hess φ z0 i j + hess φ z0 j i) = _
      rw [hhess, hhess]
    have hswap : ∑ i, ∑ j, ξ i * H (ex j) (ex i) * ξ j
        = ∑ i, ∑ j, ξ i * H (ex i) (ex j) * ξ j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have e' : ∀ i j, ξ i * (symHess φ z0).1 i j * ξ j
        = (2 : ℝ)⁻¹ * (ξ i * H (ex i) (ex j) * ξ j)
          + (2 : ℝ)⁻¹ * (ξ i * H (ex j) (ex i) * ξ j) := fun i j => by
      rw [e]
      ring
    simp only [e', Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hswap, h3]
    ring
  -- the terms with a time derivative are small
  set E : ℝ := τ ^ 2 * H et et + τ * (H et X + H X et) with hE
  have h5 : H (z - z0) (z - z0) = H X X + E := by
    rw [hsplit, hE]
    simp only [map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul]
    ring
  have hop : ∀ a b : ℝ × Rd d, |H a b| ≤ ‖H‖ * ‖a‖ * ‖b‖ := fun a b => by
    rw [← Real.norm_eq_abs]
    exact H.le_opNorm₂ a b
  have hEb : |E| ≤ C * η * rho z0 z := by
    have hτρ : |τ| ≤ rho z0 z := by rw [hrho]; linarith [sq_nonneg ‖ξ‖]
    have a1 : |τ ^ 2 * H et et| ≤ (‖H‖ * ‖et‖ * ‖et‖) * (η * rho z0 z) := by
      rw [abs_mul, abs_pow, sq]
      have h6 : |τ| * |τ| ≤ η * rho z0 z :=
        mul_le_mul hτη.le hτρ (abs_nonneg _) hη0.le
      exact (mul_le_mul h6 (hop et et) (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    have a2 : |τ * (H et X + H X et)| ≤ (2 * ‖H‖ * ‖et‖) * (η * rho z0 z) := by
      have h6 : |H et X + H X et| ≤ 2 * ‖H‖ * ‖et‖ * ‖ξ‖ := by
        refine (abs_add_le _ _).trans ?_
        have b1 := hop et X
        have b2 := hop X et
        rw [hXn] at b1 b2
        linarith
      have h7 : |τ| * ‖ξ‖ ≤ η * rho z0 z := by
        rw [mul_comm η]
        exact mul_le_mul hτρ hξη.le (norm_nonneg _) hrho0
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left h6 (abs_nonneg _)).trans ?_
      have := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 2 * ‖H‖ * ‖et‖ by positivity)
      exact le_trans (le_of_eq (by ring)) this
    refine (abs_add_le _ _).trans ((add_le_add a1 a2).trans ?_)
    have h0 : 0 ≤ η * rho z0 z := mul_nonneg hη0.le hrho0
    refine (le_add_of_nonneg_right h0).trans (le_of_eq ?_)
    rw [hC]
    ring
  have hCη : C * η ≤ θ / 2 := by
    have h6 := mul_le_mul_of_nonneg_left (min_le_right 1 (θ / (2 * C))) hC0.le
    rw [← hη] at h6
    exact h6.trans (le_of_eq (by field_simp))
  have hpsi : psi 0 z0 (WithLp.toLp 2 fun i => dx i φ z0) (symHess φ z0) (dt φ z0) z
      = (∑ i, ξ i * dx i φ z0) + ((1 / 2) * H X X + dt φ z0 * τ) := by
    unfold psi
    rw [zero_add, ← h4]
    have hi : inner ℝ (WithLp.toLp 2 fun i => dx i φ z0) (z.2 - z0.2)
        = ∑ i, ξ i * dx i φ z0 := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ => by simp [hξ]
    rw [hi]
  have hfin : φ z - φ z0 - psi 0 z0 (WithLp.toLp 2 fun i => dx i φ z0) (symHess φ z0) (dt φ z0) z
      = (φ z - φ z0 - fderiv ℝ φ z0 (z - z0) - (1 / 2) * H (z - z0) (z - z0))
        + (1 / 2) * E := by
    rw [hpsi, h1, h5]
    ring
  rw [hfin]
  refine (abs_add_le _ _).trans ?_
  have a1 := hz.trans (mul_le_mul_of_nonneg_left hsq (show 0 ≤ θ / 2 by positivity))
  have a2 := hEb.trans (mul_le_mul_of_nonneg_right hCη hrho0)
  have a3 : |(1 / 2) * E| = (1 / 2) * |E| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [← hH] at a1
  rw [a3]
  linarith [abs_nonneg E]

theorem limits_obstacle (hd : 1 ≤ d) (P : Measure (Config d)) (ηmin ηmax : ℤ) (η : Config d)
    (hη : Bdd ηmin ηmax η) (hmax : ηmax ≤ 2 * (d : ℤ)) (hO : OneEvent P η)
    (hS : interior (SigmaBar P) = {p : SymMat d × ℝ | Fbar P p.1 p.2 < 0})
    (w : ℝ × Rd d → ℝ) (hw : IsLimit η w) :
    Obstacle (SigmaBar P) w ∧
      OffInterior (SigmaBar P) {z | 0 < z.1 ∧ 0 < w z + Phi z} (fun z => w z + Phi z) := by
  obtain ⟨hwc, hwb, hwa⟩ := limit_props hd η ηmin ηmax hη hmax w hw
  have hvc : ContinuousOn (fun z => w z + Phi z) (Dom d) := hwc.add (Phi_continuousOn hd)
  have hHalf : IsOpen (Half d) := isOpen_lt continuous_const continuous_fst
  have hHD : Half d ⊆ Dom d := fun z (hz : 0 < z.1) =>
    ⟨hz.le, fun hc => by rw [hc] at hz; exact lt_irrefl _ hz⟩
  refine ⟨⟨hwa, ?_, ?_⟩, ?_⟩
  · intro φ hφ z0 hz0 hmin
    have hat : ContDiffAt ℝ ∞ φ z0 := hφ.contDiffAt (hHalf.mem_nhds hz0)
    refine (limits_viscosity hd P ηmin ηmax η hη hmax hO hS w hw z0 hz0
      (WithLp.toLp 2 fun i => dx i φ z0) (symHess φ z0) (dt φ z0)).1 fun θ hθ => ?_
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [limits_obstacle_rho φ z0 hat θ hθ, hmin] with z h1 h2
    have h3 := (abs_le.1 h1).1
    have e : psi (w z0 + Phi z0) z0 (WithLp.toLp 2 fun i => dx i φ z0) (symHess φ z0)
        (dt φ z0) z = (w z0 + Phi z0) + psi 0 z0 (WithLp.toLp 2 fun i => dx i φ z0)
          (symHess φ z0) (dt φ z0) z := by
      unfold psi
      ring
    rw [e]
    linarith
  · intro ε hε
    have h0 : Tendsto (fun z : ℝ × Rd d => Czero d ηmin * z.1) (𝓝[Dom d] 0) (𝓝 0) := by
      have h : Continuous (fun z : ℝ × Rd d => Czero d ηmin * z.1) := by fun_prop
      have := h.tendsto (0 : ℝ × Rd d)
      rw [Prod.fst_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [h0.eventually_lt_const hε, self_mem_nhdsWithin] with z h1 h2
    have := (abs_le.1 (hwb z h2)).1
    linarith
  · intro φ hφ z0 hz0 hmax'
    have hU : IsOpen {z : ℝ × Rd d | 0 < z.1 ∧ 0 < w z + Phi z} :=
      (hvc.mono hHD).isOpen_inter_preimage hHalf isOpen_Ioi
    have hat : ContDiffAt ℝ ∞ φ z0 := hφ.contDiffAt (hU.mem_nhds hz0)
    refine (limits_viscosity hd P ηmin ηmax η hη hmax hO hS w hw z0 hz0.1
      (WithLp.toLp 2 fun i => dx i φ z0) (symHess φ z0) (dt φ z0)).2 hz0.2 fun θ hθ => ?_
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [limits_obstacle_rho φ z0 hat θ hθ, hmax'] with z h1 h2
    have h3 := (abs_le.1 h1).2
    have e : psi (w z0 + Phi z0) z0 (WithLp.toLp 2 fun i => dx i φ z0) (symHess φ z0)
        (dt φ z0) z = (w z0 + Phi z0) + psi 0 z0 (WithLp.toLp 2 fun i => dx i φ z0)
          (symHess φ z0) (dt φ z0) z := by
      unfold psi
      ring
    rw [e]
    linarith

end DirectedSandpile
