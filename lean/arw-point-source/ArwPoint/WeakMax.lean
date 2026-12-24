/-
The maximum principle for continuous functions which are subharmonic as distributions: add a small
multiple of `‖x‖²`, mollify near the set of near-maxima, and apply the second derivative test along
the coordinate lines.
-/
import ArwPoint.TestC2

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwStacks Metric ContinuousLinearMap
open scoped Topology NNReal ENNReal Classical Convolution RealInnerProductSpace

namespace ArwPoint

variable {d : ℕ}

private lemma smooth_dir {f : E d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (e : E d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => fderiv ℝ f y e) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private lemma hasDerivAt_line {f : E d → ℝ} (hf : Differentiable ℝ f) (x e : E d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • e)) (fderiv ℝ f (x + t • e) e) t := by
  have h : HasDerivAt (fun s : ℝ => x + s • e) e t := by
    simpa using ((hasDerivAt_id t).smul_const e).const_add x
  exact (hf _).hasFDerivAt.comp_hasDerivAt t h

/-- At a local maximum the second derivative in each direction is at most zero. -/
private lemma second_dir_nonpos {f : E d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) {x : E d}
    (h : IsLocalMax f x) (e : E d) : fderiv ℝ (fun y => fderiv ℝ f y e) x e ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  set g := fun s : ℝ => f (x + s • e) with hg
  have hg1 : deriv g = fun t => fderiv ℝ f (x + t • e) e :=
    funext fun t => (hasDerivAt_line hfd x e t).deriv
  have hg2 : deriv (deriv g) 0 = fderiv ℝ (fun y => fderiv ℝ f y e) x e := by
    rw [hg1, (hasDerivAt_line ((smooth_dir hf e).differentiable (by simp)) x e 0).deriv]
    simp
  have hmax : IsLocalMax g 0 := by
    have hc : ContinuousAt (fun s : ℝ => x + s • e) 0 := by fun_prop
    have h' : IsLocalMax f ((fun s : ℝ => x + s • e) 0) := by simpa using h
    exact IsLocalMax.comp_continuous (g := fun s : ℝ => x + s • e) (b := 0) h' hc
  have hmin : IsLocalMin g 0 := isLocalMin_of_deriv_deriv_pos (hg2 ▸ hpos) hmax.deriv_eq_zero
    (hfd.continuous.comp (by fun_prop)).continuousAt
  have heq : g =ᶠ[𝓝 0] fun _ => g 0 := by
    filter_upwards [hmax, hmin] with s h1 h2 using le_antisymm h1 h2
  have : deriv (deriv g) 0 = 0 := by
    rw [heq.deriv.deriv_eq]
    simp
  linarith

private lemma laplacian_eq_sum_dir {f : E d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : E d) :
    Laplacian.laplacian f x = ∑ i : Fin d,
      fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.basisFun (Fin d) ℝ i)) x
        (EuclideanSpace.basisFun (Fin d) ℝ i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)) x
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply h (differentiableAt_const _)]
  simp

private lemma fderiv_reflect {f : E d → ℝ} (hf : Differentiable ℝ f) (x y e : E d) :
    fderiv ℝ (fun z => f (x - z)) y e = -(fderiv ℝ f (x - y) e) := by
  have h : HasFDerivAt (fun z => x - z) (-(ContinuousLinearMap.id ℝ (E d))) y :=
    (hasFDerivAt_id y).const_sub x
  have h' : HasFDerivAt (fun z => f (x - z))
      ((fderiv ℝ f (x - y)).comp (-(ContinuousLinearMap.id ℝ (E d)))) y :=
    (hf (x - y)).hasFDerivAt.comp y h
  rw [h'.fderiv]
  simp

/-- The derivative of a mollification falls on the mollifier. -/
private lemma fderiv_convolution_dir {ψ W : E d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport ψ) (hW : LocallyIntegrable W volume) (e x : E d) :
    fderiv ℝ (ψ ⋆[lsmul ℝ ℝ, volume] W) x e
      = ((fun y => fderiv ℝ ψ y e) ⋆[lsmul ℝ ℝ, volume] W) x := by
  have h := hc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) (hψ.of_le (by exact_mod_cast le_top)) hW x
  have hex : ConvolutionExistsAt (fderiv ℝ ψ) W x ((lsmul ℝ ℝ).precompL (E d)) volume :=
    (hc.fderiv ℝ).convolutionExists_left _ (hψ.continuous_fderiv (by simp)) hW x
  rw [h.fderiv, convolution_def, ContinuousLinearMap.integral_apply hex.integrable,
    convolution_def]
  rfl

/-- The Laplacian of a mollification of `W` is `W` against the Laplacian of the reflected
mollifier. -/
private lemma laplacian_convolution_eq {ρ W : E d → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hc : HasCompactSupport ρ) (hW : LocallyIntegrable W volume) (x : E d) :
    Laplacian.laplacian (ρ ⋆[lsmul ℝ ℝ, volume] W) x
      = ∫ y, Laplacian.laplacian (fun z => ρ (x - z)) y * W y := by
  have hu : ContDiff ℝ (⊤ : ℕ∞) (ρ ⋆[lsmul ℝ ℝ, volume] W) :=
    hc.contDiff_convolution_left _ hρ hW
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (fun z => ρ (x - z)) := hρ.comp (contDiff_const.sub contDiff_id)
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  set D2 := fun (i : Fin d) (z : E d) => fderiv ℝ (fun y => fderiv ℝ ρ y (b i)) z (b i) with hD2
  have hc1 : ∀ i, HasCompactSupport (fun y => fderiv ℝ ρ y (b i)) := fun i =>
    hc.fderiv_apply ℝ (b i)
  have hc2 : ∀ i, HasCompactSupport (D2 i) := fun i => (hc1 i).fderiv_apply ℝ (b i)
  have hcont : ∀ i, Continuous (D2 i) := fun i =>
    (smooth_dir (smooth_dir hρ (b i)) (b i)).continuous
  have hL : ∀ i, fderiv ℝ (fun y => fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, volume] W) y (b i)) x (b i)
      = ∫ y, D2 i (x - y) * W y := by
    intro i
    have e1 : (fun y => fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, volume] W) y (b i))
        = (fun y => fderiv ℝ ρ y (b i)) ⋆[lsmul ℝ ℝ, volume] W :=
      funext fun y => fderiv_convolution_dir hρ hc hW (b i) y
    rw [e1, fderiv_convolution_dir (smooth_dir hρ (b i)) (hc1 i) hW (b i) x, convolution_eq_swap]
    rfl
  have hR : ∀ y, Laplacian.laplacian (fun z => ρ (x - z)) y = ∑ i, D2 i (x - y) := by
    intro y
    rw [laplacian_eq_sum_dir hφ]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : (fun w => fderiv ℝ (fun z => ρ (x - z)) w (b i))
        = fun w => -(fderiv ℝ ρ (x - w) (b i)) :=
      funext fun w => fderiv_reflect (hρ.differentiable (by simp)) x w (b i)
    have hd1 : Differentiable ℝ (fun y => fderiv ℝ ρ y (b i)) :=
      (smooth_dir hρ (b i)).differentiable (by simp)
    change fderiv ℝ (fun w => fderiv ℝ (fun z => ρ (x - z)) w (b i)) y (b i) = _
    rw [e1, fderiv_fun_neg, _root_.neg_apply,
      fderiv_reflect (f := fun y => fderiv ℝ ρ y (b i)) hd1, neg_neg]
  have hint : ∀ i, Integrable (fun y => D2 i (x - y) * W y) volume := fun i =>
    ((hc2 i).convolutionExists_left (lsmul ℝ ℝ) (hcont i) hW x).integrable_swap
  rw [laplacian_eq_sum_dir hu]
  simp_rw [hR, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => hint i]
  exact Finset.sum_congr rfl fun i _ => hL i

theorem WeakMax_holds : WeakMax := by
  intro d hd O hO hOb w hw hdist hfr x0 hx0
  by_contra hpos
  push Not at hpos
  have hK : IsCompact (closure O) := hOb.isCompact_closure
  obtain ⟨R, hR0, hR⟩ := hOb.closure.exists_pos_norm_le
  set ε := w x0 / (2 * (R ^ 2 + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεR : ε * (R ^ 2 + 1) = w x0 / 2 := by
    rw [hε]
    field_simp
  set v := fun x : E d => w x + ε * ‖x‖ ^ 2 with hv
  have hvc : ContinuousOn v (closure O) := hw.add (by fun_prop)
  obtain ⟨x1, hx1, hmax⟩ := hK.exists_isMaxOn ⟨x0, subset_closure hx0⟩ hvc
  have hv01 : w x0 ≤ v x1 := by
    refine le_trans ?_ (hmax (subset_closure hx0))
    exact le_add_of_nonneg_right (by positivity)
  -- the near-maxima form a compact set inside `O`
  set A := closure O ∩ v ⁻¹' Set.Ici (v x1 - w x0 / 4) with hAdef
  have hA : IsCompact A := hK.of_isClosed_subset
    (hvc.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici) Set.inter_subset_left
  have hAO : A ⊆ O := by
    rintro x ⟨hxc, hxv⟩
    by_contra hxO
    have hf : x ∈ frontier O := by
      rw [frontier, hO.interior_eq]
      exact ⟨hxc, hxO⟩
    have h1 : ε * ‖x‖ ^ 2 ≤ ε * R ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hR x hxc) 2) hε0.le
    have h2 := hfr x hf
    have h3 : v x1 - w x0 / 4 ≤ w x + ε * ‖x‖ ^ 2 := hxv
    linarith
  have hx1A : x1 ∈ A := ⟨hx1, show v x1 - w x0 / 4 ≤ v x1 by linarith⟩
  obtain ⟨δ0, hδ0, hsub⟩ := hA.exists_cthickening_subset_open hO hAO
  set C := cthickening (δ0 / 2) A with hC
  have hCc : IsCompact C := hA.cthickening
  obtain ⟨δ1, hδ1, huc⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hw) (w x0 / 16) (by positivity)
  set δ := min δ1 (δ0 / 2) with hδ
  have hδpos : 0 < δ := lt_min hδ1 (by positivity)
  have hnear : ∀ x ∈ C, ∀ y, dist y x ≤ δ → y ∈ O := by
    intro x hx y hy
    have h1 : y ∈ cthickening (δ0 / 2) C :=
      mem_cthickening_of_dist_le y x _ C hx (hy.trans (min_le_right _ _))
    have h2 := cthickening_cthickening_subset (by positivity : (0 : ℝ) ≤ δ0 / 2)
      (by positivity : (0 : ℝ) ≤ δ0 / 2) A h1
    rw [add_halves] at h2
    exact hsub h2
  -- the mollification
  let bump : ContDiffBump (0 : E d) := ⟨δ / 2, δ, by positivity, by linarith⟩
  set ρ := bump.normed volume with hρ
  have hρs : ContDiff ℝ (⊤ : ℕ∞) ρ := bump.contDiff_normed
  have hρc : HasCompactSupport ρ := bump.hasCompactSupport_normed
  set W := (closure O).indicator w with hW
  have hWi : Integrable W volume :=
    (hw.integrableOn_compact hK).integrable_indicator measurableSet_closure
  set u := ρ ⋆[lsmul ℝ ℝ, volume] W with hu
  have hus : ContDiff ℝ (⊤ : ℕ∞) u := hρc.contDiff_convolution_left _ hρs hWi.locallyIntegrable
  have hclose : ∀ x ∈ C, |u x - w x| ≤ w x0 / 16 := by
    intro x hx
    have hxO : x ∈ closure O := subset_closure (hnear x hx x (by simp [hδpos.le]))
    have hWx : W x = w x := Set.indicator_of_mem hxO w
    have h : dist (u x) (W x) ≤ w x0 / 16 := by
      refine bump.dist_normed_convolution_le hWi.aestronglyMeasurable fun y hy => ?_
      have hy' : dist y x < δ := hy
      have hyO : y ∈ closure O := subset_closure (hnear x hx y hy'.le)
      rw [show W y = w y from Set.indicator_of_mem hyO w, hWx]
      exact (huc y hyO x hxO (hy'.trans_le (min_le_left _ _))).le
    rwa [hWx, Real.dist_eq] at h
  set v' := fun x : E d => u x + ε * ‖x‖ ^ 2 with hv'
  have hv's : ContDiff ℝ (⊤ : ℕ∞) v' := hus.add (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hx1C : x1 ∈ C := self_subset_cthickening A hx1A
  obtain ⟨x2, hx2, hmax2⟩ := hCc.exists_isMaxOn ⟨x1, hx1C⟩ hv's.continuous.continuousOn
  have hx2T : x2 ∈ thickening (δ0 / 2) A := by
    by_contra h
    have hx2A : x2 ∉ A := fun h' => h (self_subset_thickening (by positivity) A h')
    have hx2O : x2 ∈ closure O :=
      subset_closure (hnear x2 hx2 x2 (by simp [hδpos.le]))
    have h1 : v x2 < v x1 - w x0 / 4 := not_le.1 fun h' => hx2A ⟨hx2O, h'⟩
    have h2 : v' x1 ≤ v' x2 := hmax2 hx1C
    have h3 := (abs_le.1 (hclose x1 hx1C)).1
    have h4 := (abs_le.1 (hclose x2 hx2)).2
    simp only [hv, hv'] at h1 h2 ⊢
    linarith
  have hloc : IsLocalMax v' x2 := hmax2.isLocalMax
    (mem_of_superset (isOpen_thickening.mem_nhds hx2T) (thickening_subset_cthickening _ _))
  -- the second derivatives of `v'` along the coordinate lines
  set b := EuclideanSpace.basisFun (Fin d) ℝ with hb
  have hud : Differentiable ℝ u := hus.differentiable (by simp)
  have h2 : ∀ i, fderiv ℝ (fun y => fderiv ℝ u y (b i)) x2 (b i) + 2 * ε ≤ 0 := by
    intro i
    have e1 : (fun y => fderiv ℝ v' y (b i))
        = fun y => fderiv ℝ u y (b i) + 2 * ε * ⟪b i, y⟫ := by
      funext y
      have h : HasFDerivAt v' (fderiv ℝ u y + ε • (2 • innerSL ℝ y)) y :=
        (hud y).hasFDerivAt.add ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul ε)
      rw [h.fderiv]
      simp [real_inner_comm]
      ring
    have h3 : HasFDerivAt (fun y => fderiv ℝ u y (b i) + 2 * ε * ⟪b i, y⟫)
        (fderiv ℝ (fun y => fderiv ℝ u y (b i)) x2 + (2 * ε) • innerSL ℝ (b i)) x2 :=
      (((smooth_dir hus (b i)).differentiable (by simp)) x2).hasFDerivAt.add
        ((innerSL ℝ (b i)).hasFDerivAt.const_mul (2 * ε))
    have h4 := second_dir_nonpos hv's hloc (b i)
    rw [e1, h3.fderiv] at h4
    simpa [b.norm_eq_one i] using h4
  -- the Laplacian of `u` at `x2` is nonnegative
  set φ := fun z : E d => ρ (x2 - z) with hφ
  have hφs : ContDiff ℝ (⊤ : ℕ∞) φ := hρs.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport φ := hρc.comp_homeomorph (Homeomorph.subLeft x2)
  have hφsub : tsupport φ ⊆ closedBall x2 δ := by
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    have h : x2 - y ∈ Function.support ρ := hy
    rw [hρ, bump.support_normed_eq, mem_ball_zero_iff] at h
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    exact h.le
  have hφO : tsupport φ ⊆ O := fun y hy => hnear x2 hx2 y (hφsub hy)
  have hlap : 0 ≤ Laplacian.laplacian u x2 := by
    have h := hdist φ hφs hφc hφO fun y => bump.nonneg_normed _
    rw [hu, laplacian_convolution_eq hρs hρc hWi.locallyIntegrable x2]
    refine h.trans_eq (integral_congr_ae (Eventually.of_forall fun y => ?_))
    by_cases hy : y ∈ closure O
    · simp only [hW, Set.indicator_of_mem hy]
      exact mul_comm _ _
    · have h0 : Laplacian.laplacian φ y = 0 :=
        laplacian_eq_zero_off fun h' => hy (subset_closure (hφO h'))
      change w y * Laplacian.laplacian φ y = Laplacian.laplacian φ y * W y
      rw [h0, mul_zero, zero_mul]
  rw [laplacian_eq_sum_dir hus] at hlap
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero] at hsum
  have : (0 : ℝ) < d * (2 * ε) := mul_pos (by exact_mod_cast hd) (by positivity)
  linarith

end ArwPoint
