/-
A locally integrable solution of `Δw = h` with `h` bounded, continuous off `0`, is bounded near
`0` (l.1162). The function is mollified; a smooth function whose Laplacian is bounded below is at
most its average against a radial bump plus a constant, since the derivative of the average in the
radius is the Laplacian tested against a nonnegative radial potential; and mollification does not
increase the `L^1` norm.
-/
import ArwPoint.PiecesB
import ArwPoint.MollDeriv

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical ContDiff Convolution

namespace ArwPoint

open Moll

variable {d : ℕ}

/-! ### The radial bump and its potential -/

private noncomputable def kerB (z : E d) : ℝ := expNegInvGlue (1 - ‖z‖ ^ 2)

private noncomputable def kerP (z : E d) : ℝ := (∫ u in (0 : ℝ)..1 - ‖z‖ ^ 2, expNegInvGlue u) / 2

private lemma contDiff_prim : ContDiff ℝ ∞ fun a : ℝ => ∫ u in (0 : ℝ)..a, expNegInvGlue u := by
  have hc : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := 0)).continuous
  have h : ∀ a : ℝ, HasDerivAt (fun a => ∫ u in (0 : ℝ)..a, expNegInvGlue u)
      (expNegInvGlue a) a := fun a => (hc.integral_hasStrictDerivAt 0 a).hasDerivAt
  refine contDiff_infty_iff_deriv.2 ⟨fun a => (h a).differentiableAt, ?_⟩
  rw [show deriv _ = expNegInvGlue from funext fun a => (h a).deriv]
  exact expNegInvGlue.contDiff

private lemma contDiff_arg : ContDiff ℝ ∞ fun z : E d => 1 - ‖z‖ ^ 2 :=
  contDiff_const.sub (contDiff_norm_sq ℝ)

private lemma arg_nonpos {z : E d} (hz : z ∉ Metric.closedBall (0 : E d) 1) : 1 - ‖z‖ ^ 2 ≤ 0 := by
  rw [mem_closedBall_zero_iff, not_le] at hz
  nlinarith

private lemma kerB_zero {z : E d} (hz : z ∉ Metric.closedBall (0 : E d) 1) : kerB z = 0 :=
  expNegInvGlue.zero_of_nonpos (arg_nonpos hz)

private lemma kerP_zero {z : E d} (hz : z ∉ Metric.closedBall (0 : E d) 1) : kerP z = 0 := by
  have h := arg_nonpos hz
  unfold kerP
  rw [intervalIntegral.integral_congr (g := fun _ => 0) fun u hu => ?_]
  · simp
  · rw [Set.uIcc_of_ge h] at hu
    exact expNegInvGlue.zero_of_nonpos hu.2

private lemma test_kerB : Test (kerB : E d → ℝ) :=
  ⟨expNegInvGlue.contDiff.comp contDiff_arg,
    HasCompactSupport.intro (isCompact_closedBall _ _) fun _ => kerB_zero⟩

private lemma test_kerP : Test (kerP : E d → ℝ) :=
  ⟨(contDiff_prim.comp contDiff_arg).div_const 2,
    HasCompactSupport.intro (isCompact_closedBall _ _) fun _ => kerP_zero⟩

private lemma kerB_nonneg (z : E d) : 0 ≤ kerB z := expNegInvGlue.nonneg _

private lemma kerB_le (z : E d) : kerB z ≤ 1 := by
  unfold kerB expNegInvGlue
  split
  · exact zero_le_one
  · rename_i h
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 h).le))

private lemma kerP_nonneg (z : E d) : 0 ≤ kerP z := by
  refine div_nonneg ?_ zero_le_two
  by_cases h : 0 ≤ 1 - ‖z‖ ^ 2
  · exact intervalIntegral.integral_nonneg h fun u _ => expNegInvGlue.nonneg u
  · rw [intervalIntegral.integral_congr (g := fun _ => 0) fun u hu => ?_]
    · simp
    · rw [Set.uIcc_of_ge (not_le.1 h).le] at hu
      exact expNegInvGlue.zero_of_nonpos hu.2

private lemma integral_kerB_pos : 0 < ∫ z : E d, kerB z := by
  refine test_kerB.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero test_kerB.2
    kerB_nonneg (x := 0) ?_
  have : 0 < kerB (0 : E d) := expNegInvGlue.pos_of_pos (by simp)
  exact this.ne'

private lemma pd_kerP (j : Fin d) (z : E d) : pd (bv j) kerP z = -(z j * kerB z) := by
  have hc : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := 0)).continuous
  have h1 := (hc.integral_hasStrictDerivAt 0 (1 - ‖z‖ ^ 2)).hasDerivAt
  have h2 : HasFDerivAt (fun z : E d => 1 - ‖z‖ ^ 2) (-(2 • (innerSL ℝ z))) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_sub 1
  have h3 := (h1.comp_hasFDerivAt z h2).mul_const (2⁻¹ : ℝ)
  have e : (kerP : E d → ℝ) = fun y =>
      ((fun a => ∫ u in (0 : ℝ)..a, expNegInvGlue u) ∘ fun z : E d => 1 - ‖z‖ ^ 2) y * 2⁻¹ := by
    funext y
    simp [kerP, div_eq_mul_inv]
  unfold pd
  rw [e, h3.fderiv]
  simp [kerB, EuclideanSpace.inner_single_right]
  ring

/-! ### The average against the bump -/

/-- The derivative of the average in the radius. -/
private lemma hasDerivAt_avg {v : E d → ℝ} (hv : ContDiff ℝ ∞ v) (x : E d) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ z, v (x + t • z) * kerB z)
      (t * ∫ z, Laplacian.laplacian v (x + t • z) * kerP z) t := by
  have hB := test_kerB (d := d)
  have hP := test_kerP (d := d)
  have hd1 : Continuous (fderiv ℝ v) := hv.continuous_fderiv (by simp)
  set F' : ℝ → E d → ℝ := fun s z => fderiv ℝ v (x + s • z) z * kerB z with hF'
  have hF'c : Continuous (Function.uncurry F') :=
    ((hd1.comp (continuous_const.add (continuous_fst.smul continuous_snd))).clm_apply
      continuous_snd).mul (hB.continuous.comp continuous_snd)
  have hFc : ∀ s : ℝ, Continuous fun z => v (x + s • z) * kerB z := fun s =>
    (hv.continuous.comp (continuous_const.add (continuous_id.const_smul s))).mul hB.continuous
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod
    (isCompact_closedBall (0 : E d) 1)).exists_bound_of_continuousOn hF'c.continuousOn
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s z => v (x + s • z) * kerB z) (F' := F') (x₀ := t) (s := Metric.ball t 1)
    (bound := (Metric.closedBall (0 : E d) 1).indicator fun _ => C)
    (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall fun s => (hFc s).aestronglyMeasurable)
    ((hFc t).integrable_of_hasCompactSupport hB.2.mul_left)
    (hF'c.comp (Continuous.prodMk_right t)).aestronglyMeasurable
    (Eventually.of_forall fun z s hs => by
      by_cases hz : z ∈ Metric.closedBall (0 : E d) 1
      · rw [Set.indicator_of_mem hz]
        exact hC (s, z) ⟨Metric.ball_subset_closedBall hs, hz⟩
      · simp [hF', kerB_zero hz, Set.indicator_of_notMem hz])
    ((integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne))
    (Eventually.of_forall fun z s _ => by
      have h1 : HasDerivAt (fun s : ℝ => x + s • z) z s := by
        simpa using ((hasDerivAt_id s).smul_const z).const_add x
      exact (((hv.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s h1).mul_const _)
  refine key.2.congr_deriv ?_
  -- integration by parts, coordinate by coordinate
  have hw : ∀ j : Fin d, ContDiff ℝ ∞ fun z => pd (bv j) v (x + t • z) := fun j =>
    (contDiff_pd hv _).comp (contDiff_const.add (contDiff_id.const_smul t))
  have hchain : ∀ (j : Fin d) (z : E d), pd (bv j) (fun z => pd (bv j) v (x + t • z)) z
      = t * pd (bv j) (pd (bv j) v) (x + t • z) := by
    intro j z
    have h1 : HasFDerivAt (fun z : E d => x + t • z) (t • ContinuousLinearMap.id ℝ (E d)) z :=
      ((hasFDerivAt_id z).const_smul t).const_add x
    have h2 := (((contDiff_pd hv (bv j)).differentiable (by simp)) (x + t • z)).hasFDerivAt
    have h3 : HasFDerivAt (fun z => pd (bv j) v (x + t • z))
        ((fderiv ℝ (pd (bv j) v) (x + t • z)).comp (t • ContinuousLinearMap.id ℝ (E d))) z :=
      HasFDerivAt.comp (g := pd (bv j) v) (f := fun z : E d => x + t • z) z h2 h1
    change fderiv ℝ (fun z => pd (bv j) v (x + t • z)) z (bv j)
      = t * fderiv ℝ (pd (bv j) v) (x + t • z) (bv j)
    rw [h3.fderiv]
    simp
  have hi : ∀ j : Fin d, Integrable fun z => pd (bv j) v (x + t • z) * (z j * kerB z) := fun j =>
    ((hw j).continuous.mul ((PiLp.continuous_apply 2 _ j).mul
      hB.continuous)).integrable_of_hasCompactSupport (hB.2.mul_left.mul_left)
  have hi2 : ∀ j : Fin d, Integrable fun z => pd (bv j) (pd (bv j) v) (x + t • z) * kerP z :=
    fun j => (((contDiff_pd (contDiff_pd hv _) _).continuous.comp
      (continuous_const.add (continuous_id.const_smul t))).mul
      hP.continuous).integrable_of_hasCompactSupport hP.2.mul_left
  have hibp : ∀ j : Fin d, ∫ z, pd (bv j) v (x + t • z) * (z j * kerB z)
      = t * ∫ z, pd (bv j) (pd (bv j) v) (x + t • z) * kerP z := by
    intro j
    have h := integral_pd_mul hP (hw j) (bv j)
    simp only [pd_kerP, hchain, neg_mul, integral_neg, neg_inj] at h
    rw [← integral_const_mul]
    refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans
      (h.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)))
    · exact mul_comm _ _
    · dsimp only
      ring
  have hsum : ∀ z, F' t z = ∑ j, pd (bv j) v (x + t • z) * (z j * kerB z) := by
    intro z
    have hz : z = ∑ j, z j • bv j := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr z]
      simp
    have e : fderiv ℝ v (x + t • z) z = ∑ j, z j * pd (bv j) v (x + t • z) := by
      conv_lhs => arg 2; rw [hz]
      simp [map_sum, pd]
    simp only [hF', e, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [hsum]
  rw [integral_finsetSum _ fun j _ => hi j]
  simp only [hibp, laplacian_eq hv, Finset.sum_mul]
  rw [integral_finsetSum _ fun j _ => hi2 j, Finset.mul_sum]

/-- A smooth function with `Δv ≥ -H` near `x` is at most its average plus a constant. -/
private lemma mean_value {v : E d → ℝ} (hv : ContDiff ℝ ∞ v) (x : E d) {s H L : ℝ} (hs : 0 < s)
    (hlap : ∀ y ∈ Metric.closedBall x s, -H ≤ Laplacian.laplacian v y)
    (hint : Integrable v) (hL : ∫ y, |v y| ≤ L) :
    v x * ∫ z : E d, kerB z ≤ (s ^ d)⁻¹ * L + H * (∫ z : E d, kerP z) * s ^ 2 / 2 := by
  have hB := test_kerB (d := d)
  have hP := test_kerP (d := d)
  set J := ∫ z : E d, kerP z with hJ
  set N : ℝ → ℝ := fun t => ∫ z, v (x + t • z) * kerB z with hN
  have hder : ∀ t : ℝ, HasDerivAt (fun t => N t + H * J * t ^ 2 / 2)
      (t * (∫ z, Laplacian.laplacian v (x + t • z) * kerP z) + H * J * t) t := by
    intro t
    have h2 : HasDerivAt (fun t : ℝ => H * J * t ^ 2 / 2) (H * J * t) t :=
      (((hasDerivAt_pow 2 t).const_mul (H * J)).div_const 2).congr_deriv (by push_cast; ring)
    exact (hasDerivAt_avg hv x t).add h2
  have hmono : MonotoneOn (fun t => N t + H * J * t ^ 2 / 2) (Set.Icc 0 s) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s)
      (fun t _ => (hder t).continuousAt.continuousWithinAt)
      (fun t _ => (hder t).hasDerivWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    have hc : Continuous fun z => Laplacian.laplacian v (x + t • z) := by
      have e : (Laplacian.laplacian v : E d → ℝ)
          = fun y => ∑ j, pd (bv j) (pd (bv j) v) y := funext (laplacian_eq hv)
      rw [e]
      exact continuous_finsetSum _ fun j _ => (contDiff_pd (contDiff_pd hv _) _).continuous.comp
        (continuous_const.add (continuous_id.const_smul t))
    have hi : Integrable fun z => Laplacian.laplacian v (x + t • z) * kerP z :=
      (hc.mul hP.continuous).integrable_of_hasCompactSupport hP.2.mul_left
    have hlow : ∫ z : E d, -H * kerP z ≤ ∫ z, Laplacian.laplacian v (x + t • z) * kerP z := by
      refine integral_mono ((hP.continuous.integrable_of_hasCompactSupport hP.2).const_mul _)
        hi fun z => ?_
      by_cases hz : z ∈ Metric.closedBall (0 : E d) 1
      · refine mul_le_mul_of_nonneg_right (hlap _ ?_) (kerP_nonneg z)
        rw [mem_closedBall_zero_iff] at hz
        rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht.1.le]
        exact (mul_le_of_le_one_right ht.1.le hz).trans ht.2.le
      · simp [kerP_zero hz]
    rw [integral_const_mul, ← hJ] at hlow
    nlinarith [mul_le_mul_of_nonneg_left hlow ht.1.le]
  have h0 := hmono (Set.left_mem_Icc.2 hs.le) (Set.right_mem_Icc.2 hs.le) hs.le
  have hN0 : N 0 = v x * ∫ z : E d, kerB z := by
    simp [hN, integral_const_mul]
  have hNs : N s ≤ (s ^ d)⁻¹ * L := by
    have hsm : Integrable fun z : E d => v (x + s • z) :=
      (hint.comp_add_left x).comp_smul hs.ne'
    have h1 : N s ≤ ∫ z : E d, |v (x + s • z)| := by
      refine integral_mono ?_ hsm.abs fun z => ?_
      · exact ((hv.continuous.comp (continuous_const.add (continuous_id.const_smul s))).mul
          hB.continuous).integrable_of_hasCompactSupport hB.2.mul_left
      · refine (mul_le_mul_of_nonneg_right (le_abs_self _) (kerB_nonneg z)).trans ?_
        exact mul_le_of_le_one_right (abs_nonneg _) (kerB_le z)
    have h2 : ∫ z : E d, |v (x + s • z)| = (s ^ d)⁻¹ * ∫ y, |v y| := by
      rw [Measure.integral_comp_smul_of_nonneg volume (fun y => |v (x + y)|) s (hR := hs.le),
        finrank_euclideanSpace_fin, smul_eq_mul,
        integral_add_left_eq_self (fun y => |v y|) x]
    exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left hL (by positivity)))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    add_zero] at h0
  rw [hN0] at h0
  linarith

/-! ### The mollified function -/

private lemma integral_abs_mol_le {u : E d → ℝ} (hu : Integrable u) (n : ℕ) :
    Integrable (mol n u) ∧ ∫ x, |mol n u x| ≤ ∫ x, |u x| := by
  have hρ : Integrable (rho n : E d → ℝ) :=
    (test_rho n).continuous.integrable_of_hasCompactSupport (test_rho n).2
  have hi : ∀ g : E d → ℝ, Integrable g → Integrable (mol n g) := fun g hg => by
    rw [mol, conv_eq]
    exact hρ.integrable_convolution _ hg
  refine ⟨hi u hu, ?_⟩
  have h1 : ∫ x, mol n (fun y => |u y|) x = ∫ x, |u x| := by
    rw [mol, conv_eq, integral_convolution _ hρ hu.abs]
    have : ∫ x, (rho n : E d → ℝ) x = 1 := (bump n).integral_normed
    simp [this]
  rw [← h1]
  refine integral_mono (hi u hu).abs (hi _ hu.abs) fun x => ?_
  refine abs_integral_le_integral_abs.trans_eq (integral_congr_ae
    (Eventually.of_forall fun y => ?_))
  have h0 : 0 ≤ rho n (x - y) := (bump n).nonneg_normed _
  dsimp only
  rw [abs_mul, abs_of_nonneg h0]

theorem BoundedNear0_holds : BoundedNear0 := by
  intro d _ w h r hr hwi hwc _ hhb heq
  obtain ⟨H, hH⟩ := hhb
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  set u : E d → ℝ := (Metric.ball (0 : E d) r).indicator w with hu
  have hui : Integrable u := (integrable_indicator_iff measurableSet_ball).2 hwi
  set L := ∫ x, |u x| with hL
  set I := ∫ z : E d, kerB z with hI
  have hI0 : 0 < I := integral_kerB_pos
  set J := ∫ z : E d, kerP z with hJ
  set s := r / 4 with hs
  have hs0 : 0 < s := by positivity
  set B := ((s ^ d)⁻¹ * L + H * J * s ^ 2 / 2) / I with hB
  refine ⟨B, fun x hx hx0 => ?_⟩
  rw [mem_ball_zero_iff] at hx
  have hxr : x ∈ Metric.ball (0 : E d) r := mem_ball_zero_iff.2 (by linarith)
  -- the bound for the mollified function
  have hsmall : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < s :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hs0
  have hbound : ∀ᶠ n : ℕ in atTop, |mol n u x| ≤ B := by
    filter_upwards [hsmall] with n hn
    have hv : ContDiff ℝ ∞ (mol n u) := contDiff_conv (test_rho n) hui.locallyIntegrable
    have hlap : ∀ y ∈ Metric.closedBall x s, |Laplacian.laplacian (mol n u) y| ≤ H := by
      intro y hy
      set φ : E d → ℝ := fun z => rho n (y - z) with hφ
      have hφt : Test φ := test_flip (test_rho n) y
      have hsupp : tsupport φ ⊆ Metric.ball 0 r := by
        have h1 : tsupport φ ⊆ Metric.closedBall y (1 / ((n : ℝ) + 1)) := by
          refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
          have h2 : y - z ∈ Function.support ((bump n).normed volume : E d → ℝ) := hz
          rw [ContDiffBump.support_normed_eq, mem_ball_zero_iff] at h2
          rw [mem_closedBall_iff_norm']
          exact h2.le
        refine h1.trans fun z hz => ?_
        rw [Metric.mem_closedBall] at hz hy
        rw [mem_ball_zero_iff]
        have h1 := dist_triangle z y 0
        have h2 := dist_triangle y x 0
        rw [dist_zero_right, dist_zero_right] at h1 h2
        linarith
      have hL0 : ∀ z, z ∉ Metric.ball (0 : E d) r → Laplacian.laplacian φ z = 0 := by
        intro z hz
        have : φ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun hc => hz (hsupp hc)
        rw [(InnerProductSpace.laplacian_congr_nhds this).eq_of_nhds,
          InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
        simp
      have e1 : Laplacian.laplacian (mol n u) y = ∫ z, h z * φ z := by
        rw [laplacian_mol hui.locallyIntegrable,
          ← heq φ (hφt.1.of_le (by simp)) hφt.2 hsupp]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ Metric.ball (0 : E d) r
        · simp only [hu, Set.indicator_of_mem hz, hφ]
        · change u z * Laplacian.laplacian φ z = w z * Laplacian.laplacian φ z
          rw [hL0 z hz, mul_zero, mul_zero]
      have hφ0 : ∀ z, 0 ≤ φ z := fun z => (bump n).nonneg_normed _
      have h3 := norm_integral_le_of_norm_le (μ := volume)
        ((hφt.continuous.integrable_of_hasCompactSupport hφt.2).const_mul H)
        (f := fun z => h z * φ z) (Eventually.of_forall fun z => by
          rw [norm_mul, Real.norm_of_nonneg (hφ0 z)]
          exact mul_le_mul_of_nonneg_right (hH z) (hφ0 z))
      rw [integral_const_mul, show ∫ z, φ z = 1 from integral_rho_sub n y, mul_one] at h3
      rw [e1]
      exact h3
    obtain ⟨hvi, hvL⟩ := integral_abs_mol_le hui n
    have up := mean_value hv x hs0 (fun y hy => (abs_le.1 (hlap y hy)).1) hvi hvL
    have e : (Laplacian.laplacian fun y => -mol n u y : E d → ℝ)
        = fun y => -Laplacian.laplacian (mol n u) y := by
      funext y
      rw [laplacian_eq hv.neg, laplacian_eq hv, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pd_neg, pd_neg]
    have down := mean_value hv.neg x (L := L) hs0 (fun y hy => by
      rw [e]
      exact neg_le_neg (abs_le.1 (hlap y hy)).2) hvi.neg (by simpa only [abs_neg] using hvL)
    rw [abs_le, hB]
    constructor
    · rw [neg_le, le_div_iff₀ hI0]
      exact down
    · rw [le_div_iff₀ hI0]
      exact up
  -- the limit
  have hlim : Tendsto (fun n => mol n u x) atTop (𝓝 (u x)) := by
    have hrad : Tendsto (fun n => (bump n : ContDiffBump (0 : E d)).rOut) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hopen : IsOpen (Metric.ball (0 : E d) r \ {0}) :=
      Metric.isOpen_ball.sdiff isClosed_singleton
    have hcont : ContinuousAt u x := by
      refine (hwc.continuousAt (hopen.mem_nhds ⟨hxr, hx0⟩)).congr ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hxr] with y hy
      rw [hu, Set.indicator_of_mem hy]
    have := ContDiffBump.convolution_tendsto_right (μ := volume) (φ := bump) (g := fun _ => u)
      (k := fun _ : ℕ => x) (x₀ := x) (z₀ := u x) hrad
      (Eventually.of_forall fun _ => hui.aestronglyMeasurable)
      (hcont.tendsto.comp tendsto_snd) tendsto_const_nhds
    refine this.congr fun n => ?_
    rw [mol, conv_eq]
    rfl
  have h1 : |u x| ≤ B := le_of_tendsto hlim.abs hbound
  rwa [hu, Set.indicator_of_mem hxr] at h1

end ArwPoint
