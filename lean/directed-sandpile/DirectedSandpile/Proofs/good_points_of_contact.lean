-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
Lemma good-points, Step 4 (l. 1285-1315): Aleksandrov's theorem at a contact point.
-/
import DirectedSandpile.Defs
import LatticeProb.Analysis.HessianAndViscosityEstimates.Alexandrov
import DirectedSandpile.Proofs.regularized_convex

open MeasureTheory Filter Topology Asymptotics
open scoped ContDiff ENNReal InnerProductSpace

namespace DirectedSandpile

variable {d : ℕ}

local notation "V" d => ℝ × Rd d

/-- The real scalar product as a continuous bilinear form. -/
private noncomputable def gpcInner (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E →L[ℝ] E →L[ℝ] ℝ :=
  (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E)).toContinuousLinearMap

/-- The Euclidean scalar product of `ℝ × ℝ^d` as a continuous bilinear form. -/
private noncomputable def gpcDot : (V d) →L[ℝ] (V d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.fst ℝ ℝ (Rd d))
      (ContinuousLinearMap.fst ℝ ℝ (Rd d)) +
    (gpcInner (Rd d)).bilinearComp (ContinuousLinearMap.snd ℝ ℝ (Rd d))
      (ContinuousLinearMap.snd ℝ ℝ (Rd d))

private lemma gpcDot_apply (u w : V d) : gpcDot u w = dot u w := rfl

private lemma gpcDot_comm (u w : V d) : gpcDot u w = gpcDot w u := by
  simp only [gpcDot_apply, dot, real_inner_comm u.2 w.2]; ring

private lemma gpcDot_self (u : V d) : dot u u = u.1 ^ 2 + ‖u.2‖ ^ 2 := by
  simp only [dot, real_inner_self_eq_norm_sq]; ring

/-- A second-order expansion of `g` at `z`. -/
private def gpcExp (g : (V d) → ℝ) (z : V d) (L : (V d) →L[ℝ] ℝ)
    (Q : (V d) →L[ℝ] (V d) →L[ℝ] ℝ) : Prop :=
  (fun ζ => g (z + ζ) - g z - L ζ - 1 / 2 * Q ζ ζ) =o[𝓝 0] fun ζ => ‖ζ‖ ^ 2

/-- Aleksandrov's theorem on `ℝ × ℝ^d`. -/
private lemma gpc_ae_exp (f : (V d) → ℝ) (hf : ConvexOn ℝ Set.univ f) :
    ∀ᵐ z ∂(volume : Measure (V d)), ∃ (L : (V d) →L[ℝ] ℝ) (Q : (V d) →L[ℝ] (V d) →L[ℝ] ℝ),
      (∀ u w, Q u w = Q w u) ∧ gpcExp f z L Q := by
  set e : WithLp 2 (V d) ≃L[ℝ] (V d) := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Rd d) with he
  have hg : ConvexOn ℝ Set.univ (fun y => f (e y)) := by
    have := hf.comp_linearMap e.toContinuousLinearMap.toLinearMap
    simpa [Function.comp_def] using this
  have : (volume : Measure (V d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have : (Measure.map e.symm (volume : Measure (V d))).IsAddHaarMeasure :=
    e.symm.isAddHaarMeasure_map (volume : Measure (V d))
  have h := LatticeProb.ConvexAnalysis.alexandrov_ae
    (Measure.map e.symm (volume : Measure (V d))) hg
  filter_upwards [ae_of_ae_map e.symm.continuous.measurable.aemeasurable h] with z hz
  obtain ⟨p, B, hB, ho⟩ := hz
  set i : (V d) →L[ℝ] WithLp 2 (V d) := e.symm.toContinuousLinearMap with hi
  refine ⟨(innerSL ℝ p).comp i, (gpcInner (WithLp 2 (V d))).bilinearComp (B.comp i) i,
    fun u w => ?_, ?_⟩
  · show ⟪B (i u), i w⟫_ℝ = ⟪B (i w), i u⟫_ℝ
    have hs : ⟪B (i u), i w⟫_ℝ = ⟪i u, B (i w)⟫_ℝ := hB.isSymmetric (i u) (i w)
    rw [hs, real_inner_comm]
  · have hT : Tendsto (fun ζ : V d => e.symm (z + ζ)) (𝓝 0) (𝓝 (e.symm z)) := by
      have hc : Continuous fun ζ : V d => e.symm (z + ζ) :=
        e.symm.continuous.comp (continuous_const.add continuous_id)
      simpa using hc.tendsto 0
    have h1 := ho.comp_tendsto hT
    have h2 : (fun ζ : V d => ‖e.symm (z + ζ) - e.symm z‖ ^ 2) =O[𝓝 0] fun ζ => ‖ζ‖ ^ 2 := by
      have h3 : (fun ζ : V d => i ζ) =O[𝓝 0] fun ζ => ζ := i.isBigO_id _
      have h4 := (h3.norm_norm).pow 2
      simpa [hi, map_add] using h4
    have h5 := h1.trans_isBigO h2
    refine h5.congr_left fun ζ => ?_
    have h6 : e.symm (z + ζ) - e.symm z = e.symm ζ := by rw [map_add, add_sub_cancel_left]
    simp only [Function.comp_apply, h6, e.apply_symm_apply]
    rfl

/-- The first and second order tests at a local maximum. -/
private lemma gpc_max (g : (V d) → ℝ) (z : V d) (L : (V d) →L[ℝ] ℝ)
    (Q : (V d) →L[ℝ] (V d) →L[ℝ] ℝ) (hg : gpcExp g z L Q)
    (hmax : ∀ᶠ ζ in 𝓝 (0 : V d), g (z + ζ) ≤ g z) : L = 0 ∧ ∀ ζ, Q ζ ζ ≤ 0 := by
  have key : ∀ ζ : V d, ∀ η : ℝ, 0 < η →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), t * L ζ + t ^ 2 * (Q ζ ζ / 2) ≤ η * t ^ 2 := by
    intro ζ η hη
    have hT : Tendsto (fun t : ℝ => t • ζ) (𝓝[>] 0) (𝓝 (0 : V d)) := by
      have hc : Continuous fun t : ℝ => t • ζ := continuous_id.smul continuous_const
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hn : 0 < ‖ζ‖ ^ 2 + 1 := by positivity
    have h1 := (hg.def (div_pos hη hn))
    filter_upwards [hT.eventually h1, hT.eventually hmax] with t ht1 ht2
    have hQ : Q (t • ζ) (t • ζ) = t ^ 2 * Q ζ ζ := by
      simp only [map_smul, smul_apply, smul_eq_mul]; ring
    rw [map_smul, smul_eq_mul, hQ, norm_smul] at ht1
    have h2 : η / (‖ζ‖ ^ 2 + 1) * ‖(‖t‖ * ‖ζ‖) ^ 2‖ ≤ η * t ^ 2 := by
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, Real.norm_eq_abs, sq_abs,
        div_mul_eq_mul_div, div_le_iff₀ hn]
      nlinarith [mul_nonneg hη.le (sq_nonneg t)]
    have h3 := (abs_le.1 (by simpa [Real.norm_eq_abs] using ht1.trans h2)).1
    nlinarith
  have hL : ∀ ζ : V d, L ζ ≤ 0 := by
    intro ζ
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), L ζ + t * (Q ζ ζ / 2) - t ≤ 0 := by
      filter_upwards [key ζ 1 one_pos, self_mem_nhdsWithin] with t ht (htpos : 0 < t)
      have : t * (L ζ + t * (Q ζ ζ / 2) - t) ≤ 0 := by nlinarith
      exact nonpos_of_mul_nonpos_right this htpos
    have h2 : Tendsto (fun t : ℝ => L ζ + t * (Q ζ ζ / 2) - t) (𝓝[>] 0) (𝓝 (L ζ)) := by
      have hc : Continuous fun t : ℝ => L ζ + t * (Q ζ ζ / 2) - t := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto h2 h1
  have hL0 : L = 0 := by
    refine ContinuousLinearMap.ext fun ζ => ?_
    have h1 := hL ζ
    have h2 := hL (-ζ)
    rw [map_neg] at h2
    rw [zero_apply]; linarith
  refine ⟨hL0, fun ζ => ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨t, ht, htpos⟩ := ((key ζ (Q ζ ζ / 4) (by linarith)).and self_mem_nhdsWithin).exists
  have htpos' : 0 < t := htpos
  rw [hL0, zero_apply] at ht
  nlinarith [mul_pos (pow_pos htpos' 2) hc]

/-- A quadratic polynomial centred at `c`. -/
private noncomputable def gpcPoly (L : (V d) →L[ℝ] ℝ) (Q : (V d) →L[ℝ] (V d) →L[ℝ] ℝ)
    (c y : V d) : ℝ :=
  L (y - c) + 1 / 2 * Q (y - c) (y - c)

private lemma gpcPoly_contDiff (L : (V d) →L[ℝ] ℝ) (Q : (V d) →L[ℝ] (V d) →L[ℝ] ℝ)
    (c : V d) : ContDiff ℝ ∞ (gpcPoly L Q c) := by
  have h : ContDiff ℝ ∞ fun y : V d => y - c := contDiff_id.sub contDiff_const
  exact (L.contDiff.comp h).add
    (contDiff_const.mul ((Q.contDiff.comp h).clm_apply h))

private lemma gpcPoly_fderiv (L : (V d) →L[ℝ] ℝ) (Q : (V d) →L[ℝ] (V d) →L[ℝ] ℝ)
    (hQ : ∀ u w, Q u w = Q w u) (c y : V d) :
    fderiv ℝ (gpcPoly L Q c) y = L + Q (y - c) := by
  have h : HasFDerivAt (fun y : V d => y - c) (ContinuousLinearMap.id ℝ (V d)) y :=
    (hasFDerivAt_id y).sub_const c
  have h1 := L.hasFDerivAt.comp y h
  have h2 := (Q.hasFDerivAt.comp y h).clm_apply h
  have h3 := h1.add (h2.const_mul (1 / 2 : ℝ))
  refine (h3.congr_fderiv ?_).fderiv
  refine ContinuousLinearMap.ext fun u => ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply, Function.comp_apply,
    smul_eq_mul]
  rw [hQ u (y - c)]
  ring

private lemma gpcPoly_dt (L : (V d) →L[ℝ] ℝ) (Q : (V d) →L[ℝ] (V d) →L[ℝ] ℝ)
    (hQ : ∀ u w, Q u w = Q w u) (c : V d) : dt (gpcPoly L Q c) c = L (1, 0) := by
  simp [dt, gpcPoly_fderiv L Q hQ]

private lemma gpcPoly_hess (L : (V d) →L[ℝ] ℝ) (Q : (V d) →L[ℝ] (V d) →L[ℝ] ℝ)
    (hQ : ∀ u w, Q u w = Q w u) (c : V d) (i j : Fin d) :
    hess (gpcPoly L Q c) c i j =
      Q (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single j 1) := by
  have h : dx j (gpcPoly L Q c) = fun y =>
      L (0, EuclideanSpace.single j 1) +
        (Q.flip (0, EuclideanSpace.single j 1)) (y - c) := by
    funext y
    simp [dx, gpcPoly_fderiv L Q hQ]
  have h1 : HasFDerivAt (dx j (gpcPoly L Q c)) (Q.flip (0, EuclideanSpace.single j 1)) c := by
    rw [h]
    exact (((Q.flip (0, EuclideanSpace.single j 1)).hasFDerivAt).comp c
      ((hasFDerivAt_id c).sub_const c)).const_add _
  show dx i (dx j (gpcPoly L Q c)) c = _
  rw [dx, h1.fderiv]
  rfl

/-- The expansion of `a` from that of the convex function `a + |z|²/(2δ)`. -/
private lemma gpc_shift (f : (V d) → ℝ) (z : V d) (δ : ℝ) (L : (V d) →L[ℝ] ℝ)
    (Q : (V d) →L[ℝ] (V d) →L[ℝ] ℝ) (h : gpcExp (fun y => f y + sqd y 0 / (2 * δ)) z L Q) :
    gpcExp f z (L - δ⁻¹ • gpcDot z) (Q - δ⁻¹ • gpcDot) := by
  have hsq : ∀ y : V d, sqd y 0 = dot y y := fun y => by
    rw [gpcDot_self]; simp [sqd]
  have hex : ∀ ζ : V d, dot (z + ζ) (z + ζ) = dot z z + 2 * dot z ζ + dot ζ ζ := fun ζ => by
    simp only [← gpcDot_apply, map_add, add_apply, gpcDot_comm ζ z]; ring
  refine IsLittleO.congr_left h fun ζ => ?_
  simp only [hsq, hex, sub_apply, smul_apply, smul_eq_mul, gpcDot_apply]
  ring

/-- The expansion of `χ` before the final time. -/
private lemma gpc_chi (s T r : ℝ) (z : V d) (hz : z.1 < T) :
    ∃ (L : (V d) →L[ℝ] ℝ) (Q : (V d) →L[ℝ] (V d) →L[ℝ] ℝ), gpcExp (chi s T r) z L Q ∧
      L (1, 0) = -s * (1 + 1 / (T - z.1) ^ 2) ∧
      ∀ ξ : Rd d, Q (0, ξ) (0, ξ) = s * ‖ξ‖ ^ 2 := by
  have hu : 0 < T - z.1 := sub_pos.2 hz
  set u : ℝ := T - z.1 with hudef
  set fs : (V d) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Rd d) with hfs
  set sn : (V d) →L[ℝ] Rd d := ContinuousLinearMap.snd ℝ ℝ (Rd d) with hsn
  refine ⟨s • ((innerSL ℝ z.2).comp sn - fs - (u ^ 2)⁻¹ • fs),
    s • ((gpcInner (Rd d)).bilinearComp sn sn -
      (2 / u ^ 3) • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp fs fs), ?_, ?_, ?_⟩
  · have hfst : Tendsto (fun ζ : V d => ζ.1) (𝓝 0) (𝓝 (0 : ℝ)) := continuous_fst.tendsto 0
    have h0 : Tendsto (fun ζ : V d => -s * ζ.1 / (u ^ 3 * (u - ζ.1))) (𝓝 0) (𝓝 0) := by
      have h1 : Tendsto (fun ζ : V d => u ^ 3 * (u - ζ.1)) (𝓝 0) (𝓝 (u ^ 3 * (u - 0))) :=
        (tendsto_const_nhds.sub hfst).const_mul _
      have h2 := (hfst.const_mul (-s)).div h1
        (by rw [sub_zero]; exact (mul_pos (pow_pos hu 3) hu).ne')
      simpa [Pi.div_def] using h2
    have h3 : (fun ζ : V d => ζ.1 ^ 2) =O[𝓝 0] fun ζ => ‖ζ‖ ^ 2 := by
      refine IsBigO.of_bound 1 (Eventually.of_forall fun ζ => ?_)
      rw [one_mul, norm_pow, norm_pow, norm_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le ζ) 2
    have h4 := ((isLittleO_one_iff ℝ).2 h0).mul_isBigO h3
    simp only [one_mul] at h4
    refine h4.congr' ?_ EventuallyEq.rfl
    filter_upwards [hfst.eventually (gt_mem_nhds hu)] with ζ hζ
    have h5 : u - ζ.1 ≠ 0 := (sub_pos.2 hζ).ne'
    have h6 : T - (z.1 + ζ.1) = u - ζ.1 := by rw [hudef]; ring
    have h7 : ‖z.2 + ζ.2‖ ^ 2 = ‖z.2‖ ^ 2 + 2 * ⟪z.2, ζ.2⟫_ℝ + ⟪ζ.2, ζ.2⟫_ℝ := by
      rw [norm_add_sq_real, real_inner_self_eq_norm_sq]
    have hu0 : u ≠ 0 := hu.ne'
    have hL : (s • ((innerSL ℝ z.2).comp sn - fs - (u ^ 2)⁻¹ • fs)) ζ =
        s * (⟪z.2, ζ.2⟫_ℝ - ζ.1 - (u ^ 2)⁻¹ * ζ.1) := rfl
    have hQ : (s • ((gpcInner (Rd d)).bilinearComp sn sn -
        (2 / u ^ 3) • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp fs fs)) ζ ζ =
        s * (⟪ζ.2, ζ.2⟫_ℝ - 2 / u ^ 3 * (ζ.1 * ζ.1)) := rfl
    rw [hL, hQ]
    simp only [chi, Prod.fst_add, Prod.snd_add]
    rw [h6, h7, ← hudef]
    field_simp
    ring
  · show s * (⟪z.2, (0 : Rd d)⟫_ℝ - 1 - (u ^ 2)⁻¹ * 1) = -s * (1 + 1 / u ^ 2)
    rw [inner_zero_right]; ring
  · intro ξ
    show s * (⟪ξ, ξ⟫_ℝ - 2 / u ^ 3 * (0 * 0)) = s * ‖ξ‖ ^ 2
    rw [real_inner_self_eq_norm_sq]; ring

/-- The Hessian matrix of `gpcPoly` and its quadratic form. -/
private lemma gpcPoly_form (Q : (V d) →L[ℝ] (V d) →L[ℝ] ℝ) (x : Fin d → ℝ) :
    ∑ i, x i * ∑ j, Q (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single j 1) * x j =
      Q (0, ∑ i, x i • EuclideanSpace.single i 1) (0, ∑ i, x i • EuclideanSpace.single i 1) := by
  have h : ((0 : ℝ), ∑ i : Fin d, x i • EuclideanSpace.single i (1 : ℝ)) =
      ∑ i : Fin d, x i • ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum]
  rw [h]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

-- one long proof: the whole of Step 4
set_option maxHeartbeats 1000000 in
theorem good_points_of_contact (vbar v : ℝ × Rd d → ℝ) (R : Regularized vbar v)
    (hc1 : ContinuousOn vbar (Dom d)) (hc2 : ContinuousOn v (Dom d))
    (h2 : ∀ z ∈ Dom d, 0 ≤ v z) (κ : ℝ) (hκ : 0 < κ) (hκs : κ ≤ R.s / 2)
    (hsmall : ∀ z ∈ Omg d R.T R.r 0, ∀ z' ∈ Omg d R.T R.r 0,
      κ ^ 2 * sqd z z' ≤ (R.m / 8) ^ 2)
    (hpos : 0 < volume (contactSet R.H (Omg d R.T R.r R.τ) κ)) : GoodPoints vbar v := by
  obtain ⟨hfa, hfb, hatt_a, hatt_b, -, -⟩ := DirectedSandpile.regularized_convex vbar v R hc1 hc2
  have hfull := (gpc_ae_exp _ hfa).and (gpc_ae_exp _ hfb)
  -- a point of the contact set where both convolutions have an expansion
  obtain ⟨z, hzK, ⟨La', Qa', hQa', hA'⟩, ⟨Lm', Qm', hQm', hB'⟩⟩ :
      ∃ z ∈ contactSet R.H (Omg d R.T R.r R.τ) κ,
        (∃ (L : (V d) →L[ℝ] ℝ) (Q : (V d) →L[ℝ] (V d) →L[ℝ] ℝ), (∀ u w, Q u w = Q w u) ∧
          gpcExp (fun z => supConv (Ncl d R.T R.r R.τ) R.δ vbar z + sqd z 0 / (2 * R.δ)) z L Q) ∧
        ∃ (L : (V d) →L[ℝ] ℝ) (Q : (V d) →L[ℝ] (V d) →L[ℝ] ℝ), (∀ u w, Q u w = Q w u) ∧
          gpcExp (fun z => -infConv (Ncl d R.T R.r R.τ) R.δ v z + sqd z 0 / (2 * R.δ)) z L Q := by
    by_contra h
    refine hpos.ne' (measure_mono_null ?_ (ae_iff.1 hfull))
    intro y hy hP
    exact h ⟨y, hy, hP⟩
  set N := Ncl d R.T R.r R.τ with hN
  have hA := gpc_shift _ z R.δ La' Qa' hA'
  have hM := gpc_shift (fun y => -infConv N R.δ v y) z R.δ Lm' Qm' hB'
  set La := La' - R.δ⁻¹ • gpcDot z with hLa
  set Qa := Qa' - R.δ⁻¹ • gpcDot with hQa
  set Lm := Lm' - R.δ⁻¹ • gpcDot z with hLm
  set Qm := Qm' - R.δ⁻¹ • gpcDot with hQm
  have hQas : ∀ u w : V d, Qa u w = Qa w u := fun u w => by
    simp only [hQa, sub_apply, smul_apply, hQa' u w, gpcDot_comm u w]
  have hQms : ∀ u w : V d, Qm u w = Qm w u := fun u w => by
    simp only [hQm, sub_apply, smul_apply, hQm' u w, gpcDot_comm u w]
  obtain ⟨hzΩ, p, hp, hcont⟩ := hzK
  have hτ := R.τ_pos
  have hδ := R.δ_pos
  have hs := R.s_pos
  have hzΩ' := hzΩ
  obtain ⟨hz1, hz2, hz3⟩ := hzΩ'
  have hzT : z.1 < R.T := by linarith
  obtain ⟨Lc, Qc, hC, hLc, hQc⟩ := gpc_chi R.s R.T R.r z hzT
  -- the first and second order tests for `H - p·z`
  have hopen : IsOpen (Omg d R.T R.r R.τ) :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt continuous_snd.norm continuous_const))
  have hg : gpcExp (fun y => R.H y - gpcDot p y) z (La + Lm + Lc - gpcDot p) (Qa + Qm + Qc) := by
    refine IsLittleO.congr_left ((IsLittleO.add (IsLittleO.add hA hM) hC)) fun ζ => ?_
    simp only [Regularized.H, ← hN, map_add, add_apply, sub_apply]
    ring
  have hmax : ∀ᶠ ζ in 𝓝 (0 : V d),
      R.H (z + ζ) - gpcDot p (z + ζ) ≤ R.H z - gpcDot p z := by
    have hc : Continuous fun ζ : V d => z + ζ := continuous_const.add continuous_id
    have ht : Tendsto (fun ζ : V d => z + ζ) (𝓝 0) (𝓝 z) := by simpa using hc.tendsto 0
    filter_upwards [ht.eventually (hopen.mem_nhds hzΩ)] with ζ hζ
    have h := hcont (z + ζ) (subset_closure hζ)
    rw [add_sub_cancel_left, ← gpcDot_apply] at h
    rw [map_add]; linarith
  obtain ⟨hL0, hQ0⟩ := gpc_max _ z _ _ hg hmax
  have htime : R.s / 2 ≤ La (1, 0) + Lm (1, 0) := by
    have h := congrArg (fun L : (V d) →L[ℝ] ℝ => L (1, 0)) hL0
    simp only [sub_apply, add_apply, zero_apply] at h
    have hp1 : gpcDot p (1, 0) = p.1 := by simp [gpcDot_apply, dot]
    have hpk : |p.1| ≤ κ := by
      rw [gpcDot_self] at hp
      exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ‖p.2‖]) hκ.le
    have h4 : 0 ≤ R.s * (1 / (R.T - z.1) ^ 2) := by positivity
    rw [hLc, hp1] at h
    nlinarith [(abs_le.1 hpk).1]
  have hspace : ∀ ξ : Rd d, Qa (0, ξ) (0, ξ) + Qm (0, ξ) (0, ξ) + R.s * ‖ξ‖ ^ 2 ≤ 0 := by
    intro ξ
    have h := hQ0 (0, ξ)
    simp only [add_apply] at h
    rwa [hQc] at h
  -- the points `z₁`, `z₂`
  have hNz : z ∈ N := ⟨by linarith, by linarith, by linarith⟩
  have hNc : IsCompact N := by
    refine ((isCompact_Icc (a := R.τ / 2) (b := R.T - R.τ / 2)).prod
      (isCompact_closedBall (0 : Rd d) (R.r - R.τ / 2))).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_fst continuous_const).inter
          (isClosed_le continuous_snd.norm continuous_const))
    · rintro y ⟨y1, y2, y3⟩
      exact ⟨⟨y1, y2⟩, mem_closedBall_zero_iff.2 y3⟩
  have hNd : N ⊆ Dom d := by
    rintro y ⟨y1, -, -⟩
    have hy : 0 < y.1 := by linarith
    refine ⟨hy.le, fun h => ?_⟩
    rw [h] at hy
    exact lt_irrefl _ hy
  have hsq : ∀ y : V d, Continuous fun x : V d => sqd x y / (2 * R.δ) := fun y => by
    unfold sqd; fun_prop
  have hin : ∀ z' : V d, sqd z' z < (R.τ / 2) ^ 2 →
      0 < z'.1 ∧ ∀ᶠ ζ in 𝓝 (0 : V d), z' + ζ ∈ N := by
    intro z' h
    unfold sqd at h
    have h1 : |z'.1 - z.1| < R.τ / 2 :=
      abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg ‖z'.2 - z.2‖]) (by positivity)
    have h3 : ‖z'.2 - z.2‖ < R.τ / 2 := by
      have : |‖z'.2 - z.2‖| < R.τ / 2 :=
        abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (z'.1 - z.1)]) (by positivity)
      rwa [abs_norm] at this
    have h4 : ‖z'.2‖ < R.r - R.τ / 2 := by
      have := norm_le_norm_add_norm_sub' z'.2 z.2
      linarith
    obtain ⟨h5, h6⟩ := abs_lt.1 h1
    refine ⟨by linarith, ?_⟩
    have hU : IsOpen {y : V d | R.τ / 2 < y.1 ∧ y.1 < R.T - R.τ / 2 ∧ ‖y.2‖ < R.r - R.τ / 2} :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_const).inter
          (isOpen_lt continuous_snd.norm continuous_const))
    have hc : Continuous fun ζ : V d => z' + ζ := continuous_const.add continuous_id
    have ht : Tendsto (fun ζ : V d => z' + ζ) (𝓝 0) (𝓝 z') := by simpa using hc.tendsto 0
    filter_upwards [ht.eventually (hU.mem_nhds ⟨by linarith, by linarith, h4⟩)] with ζ hζ
    exact ⟨hζ.1.le, hζ.2.1.le, hζ.2.2.le⟩
  obtain ⟨z1, hz1N, hz1e⟩ := hatt_a z
  obtain ⟨z2, hz2N, hz2e⟩ := hatt_b z
  obtain ⟨hz1pos, hz1in⟩ := hin z1 (R.near_a z hNz z1 hz1N hz1e)
  obtain ⟨hz2pos, hz2in⟩ := hin z2 (R.near_b z hNz z2 hz2N hz2e)
  have hshift : ∀ z' ζ : V d, sqd (z' + ζ) (z + ζ) = sqd z' z := fun z' ζ => by
    simp [sqd, add_sub_add_right_eq_sub]
  have hsup : ∀ᶠ ζ in 𝓝 (0 : V d),
      vbar (z1 + ζ) - vbar z1 ≤ supConv N R.δ vbar (z + ζ) - supConv N R.δ vbar z := by
    filter_upwards [hz1in] with ζ hζ
    have hbdd : BddAbove ((fun z' => vbar z' - sqd z' (z + ζ) / (2 * R.δ)) '' N) :=
      hNc.bddAbove_image ((hc1.mono hNd).sub (hsq _).continuousOn)
    have h : vbar (z1 + ζ) - sqd (z1 + ζ) (z + ζ) / (2 * R.δ) ≤ supConv N R.δ vbar (z + ζ) :=
      le_csSup hbdd ⟨z1 + ζ, hζ, rfl⟩
    rw [hshift] at h
    linarith
  have hinf : ∀ᶠ ζ in 𝓝 (0 : V d),
      infConv N R.δ v (z + ζ) - infConv N R.δ v z ≤ v (z2 + ζ) - v z2 := by
    filter_upwards [hz2in] with ζ hζ
    have hbdd : BddBelow ((fun z' => v z' + sqd z' (z + ζ) / (2 * R.δ)) '' N) :=
      hNc.bddBelow_image ((hc2.mono hNd).add (hsq _).continuousOn)
    have h : infConv N R.δ v (z + ζ) ≤ v (z2 + ζ) + sqd (z2 + ζ) (z + ζ) / (2 * R.δ) :=
      csInf_le hbdd ⟨z2 + ζ, hζ, rfl⟩
    rw [hshift] at h
    linarith
  -- the touching polynomials
  have hnorm : ∀ ζ : V d, ‖ζ‖ ^ 2 ≤ gpcDot ζ ζ := fun ζ => by
    rw [gpcDot_apply, gpcDot_self, Prod.norm_def]
    rcases max_cases ‖ζ.1‖ ‖ζ.2‖ with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg ‖ζ.2‖]
    · rw [h]; nlinarith [sq_nonneg ζ.1]
  set Q1 := Qa + (R.s / 4) • gpcDot with hQ1
  set Q2 := -Qm - (R.s / 4) • gpcDot with hQ2
  have hQ1s : ∀ u w : V d, Q1 u w = Q1 w u := fun u w => by
    simp only [hQ1, add_apply, smul_apply, hQas u w, gpcDot_comm u w]
  have hQ2s : ∀ u w : V d, Q2 u w = Q2 w u := fun u w => by
    simp only [hQ2, sub_apply, neg_apply, smul_apply, hQms u w, gpcDot_comm u w]
  have hhalf : ∀ y ζ : V d, y + ζ - y = ζ := fun y ζ => add_sub_cancel_left y ζ
  have h1max : IsLocalMax (fun y => vbar y - gpcPoly La Q1 z1 y) z1 := by
    rw [IsLocalMax, IsMaxFilter, ← map_add_left_nhds_zero z1, eventually_map]
    filter_upwards [hsup, hA.def (show 0 < R.s / 8 by positivity)] with ζ h1 h3
    have h4 := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ h3)
    rw [Real.norm_of_nonneg (sq_nonneg _)] at h4
    have h5 := mul_le_mul_of_nonneg_left (hnorm ζ) (show 0 ≤ R.s / 8 by positivity)
    simp only [gpcPoly, hhalf, sub_self, map_zero, hQ1, add_apply, smul_apply, smul_eq_mul]
    linarith
  have h2min : IsLocalMin (fun y => v y - gpcPoly (-Lm) Q2 z2 y) z2 := by
    rw [IsLocalMin, IsMinFilter, ← map_add_left_nhds_zero z2, eventually_map]
    filter_upwards [hinf, hM.def (show 0 < R.s / 8 by positivity)] with ζ h1 h3
    have h4 := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ h3)
    rw [Real.norm_of_nonneg (sq_nonneg _)] at h4
    have h5 := mul_le_mul_of_nonneg_left (hnorm ζ) (show 0 ≤ R.s / 8 by positivity)
    simp only [gpcPoly, hhalf, sub_self, map_zero, hQ2, sub_apply, neg_apply, smul_apply,
      smul_eq_mul]
    linarith
  -- `v̄(z₁) > 0`
  have h1pos : 0 < vbar z1 := by
    have hzτ : R.z0 ∈ Omg d R.T R.r R.τ := R.z0_mem
    have h0sub : Omg d R.T R.r R.τ ⊆ Omg d R.T R.r 0 := by
      rintro y ⟨y1, y2, y3⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    have hH := hcont R.z0 (subset_closure hzτ)
    have hcs : gpcDot p (R.z0 - z) ≤ R.m / 8 := by
      have hbound := hsmall R.z0 (h0sub hzτ) z (h0sub hzΩ)
      have hsqd : sqd R.z0 z = dot (R.z0 - z) (R.z0 - z) := by
        rw [gpcDot_self]; rfl
      rw [hsqd] at hbound
      set w := R.z0 - z with hw
      have hcs2 : (dot p w) ^ 2 ≤ dot p p * dot w w := by
        have ha := abs_real_inner_le_norm p.2 w.2
        have hb : (⟪p.2, w.2⟫_ℝ) ^ 2 ≤ (‖p.2‖ * ‖w.2‖) ^ 2 :=
          sq_le_sq' (abs_le.1 ha).1 (abs_le.1 ha).2
        rw [gpcDot_self, gpcDot_self]
        unfold dot
        have h2ab : 2 * (p.1 * w.1) * ⟪p.2, w.2⟫_ℝ ≤
            p.1 ^ 2 * ‖w.2‖ ^ 2 + w.1 ^ 2 * ‖p.2‖ ^ 2 := by
          have h7 : |p.1 * w.1 * ⟪p.2, w.2⟫_ℝ| ≤ |p.1| * |w.1| * (‖p.2‖ * ‖w.2‖) := by
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left ha (by positivity)
          have h8 := two_mul_le_add_sq (|p.1| * ‖w.2‖) (|w.1| * ‖p.2‖)
          rw [mul_pow, mul_pow, sq_abs, sq_abs] at h8
          have h9 := (le_abs_self _).trans h7
          nlinarith
        nlinarith
      have hww : 0 ≤ dot w w := by rw [gpcDot_self]; positivity
      have h6 : (dot p w) ^ 2 ≤ (R.m / 8) ^ 2 :=
        hcs2.trans ((mul_le_mul_of_nonneg_right hp hww).trans hbound)
      rw [gpcDot_apply]
      exact (le_abs_self _).trans
        (abs_le_of_sq_le_sq h6 (by have := R.m_pos; positivity))
    rw [← gpcDot_apply] at hH
    have hhigh : R.m / 2 ≤ R.H R.z0 := R.high
    have hb0 : 0 ≤ infConv N R.δ v z := by
      rw [hz2e]
      exact add_nonneg (h2 z2 (hNd hz2N)) (div_nonneg (by unfold sqd; positivity) (by positivity))
    have hchi : chi R.s R.T R.r z ≤ 0 := by
      have h7 : ‖z.2‖ ^ 2 ≤ R.r ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
      have h8 : 0 ≤ 1 / (R.T - z.1) := by
        have : 0 ≤ R.T - z.1 := by linarith
        positivity
      exact mul_nonpos_of_nonneg_of_nonpos hs.le (by linarith)
    have hHz : R.H z = supConv N R.δ vbar z - infConv N R.δ v z + chi R.s R.T R.r z := rfl
    have hsq1 : 0 ≤ sqd z1 z / (2 * R.δ) :=
      div_nonneg (by unfold sqd; positivity) (by positivity)
    have := R.m_pos
    linarith
  -- the conclusion
  refine ⟨R.s / 2, half_pos hs, z1, hz1pos, z2, hz2pos, gpcPoly La Q1 z1,
    gpcPoly (-Lm) Q2 z2, gpcPoly_contDiff _ _ _, gpcPoly_contDiff _ _ _, h1pos, h1max, h2min,
    ?_, ?_⟩
  · refine Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun x => ?_⟩
    · refine Matrix.IsHermitian.ext fun i j => ?_
      rw [star_trivial]
      have e1 := (symHess (gpcPoly (-Lm) Q2 z2) z2).2.apply i j
      have e2 := (symHess (gpcPoly La Q1 z1) z1).2.apply i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, e1, e2, eq_comm (a := j)]
    · have key : ∀ (L : (V d) →L[ℝ] ℝ) (Q : (V d) →L[ℝ] (V d) →L[ℝ] ℝ),
          (∀ u w, Q u w = Q w u) → ∀ c : V d, (symHess (gpcPoly L Q c) c).1 =
            Matrix.of fun i j =>
              Q (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single j 1) := by
        intro L Q hQ c
        ext i j
        simp only [symHess, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
          Matrix.of_apply, gpcPoly_hess L Q hQ, smul_eq_mul]
        rw [hQ (0, EuclideanSpace.single j 1)]
        ring
      rw [key _ _ hQ2s, key _ _ hQ1s, star_trivial, Matrix.sub_mulVec, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_smul]
      have hform : ∀ Q : (V d) →L[ℝ] (V d) →L[ℝ] ℝ,
          x ⬝ᵥ (Matrix.of (fun i j =>
              Q (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single j 1))).mulVec x =
            Q (0, ∑ i, x i • EuclideanSpace.single i 1)
              (0, ∑ i, x i • EuclideanSpace.single i 1) := fun Q => gpcPoly_form Q x
      rw [hform, hform]
      set ξ : Rd d := ∑ i, x i • EuclideanSpace.single i 1 with hξ
      have hxx : x ⬝ᵥ x = ‖ξ‖ ^ 2 := by
        have hcoord : ∀ i, ξ i = x i := fun i => by
          simp [hξ, Pi.single_apply]
        rw [EuclideanSpace.real_norm_sq_eq]
        simp only [hcoord, dotProduct, sq]
      have hdot : gpcDot ((0 : ℝ), ξ) (0, ξ) = ‖ξ‖ ^ 2 := by
        rw [gpcDot_apply, gpcDot_self]; simp
      have h := hspace ξ
      rw [hxx]
      simp only [hQ1, hQ2, add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul, hdot]
      linarith
  · rw [gpcPoly_dt _ _ hQ2s, gpcPoly_dt _ _ hQ1s]
    simp only [neg_apply]
    linarith

end DirectedSandpile
