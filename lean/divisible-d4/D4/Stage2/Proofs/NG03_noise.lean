/-
NG03 (l.1579-1582 of the text): `(8 ν_*)^{-1} Δ(𝒳 + F)` is standard white noise.
On a coupling the right side of (eq:jointnoise), tested against `ψ`, is a centred Gaussian of
variance `‖ψ‖²`; the joint law of the two fields carries this to every space.  The right side is
linear in `ψ`, so it is an isometry from the tests into `L²(P)`; the tests are dense in
`L²(ℝ⁴)`, and the extension of the isometry is the white noise.
-/
import D4.Stage2.NonGauss
import Sandpile.Continuum.DomainSobolev.Fourier
import LatticeProb.Gauss.Limit
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Operator.Extend

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap RealInnerProductSpace

namespace D4

/-! ### An isometry on the tests extends to a white noise -/

/-- The squared norm in `L²` is the integral of the square. -/
private lemma NG03_noise_normSq {α : Type} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : MemLp g 2 μ) : ‖hg.toLp g‖ ^ 2 = ∫ x, g x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (hg.coeFn_toLp.mono fun x hx => ?_)
  simp only [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- The second moment of a centred Gaussian. -/
private lemma NG03_noise_second {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → ℝ}
    (hg : AEMeasurable g P) (v : ℝ≥0) (h : P.map g = gaussianReal 0 v) :
    ∫ ω, g ω ^ 2 ∂P = v := by
  have h1 : ∫ y, y ^ 2 ∂(P.map g) = ∫ ω, g ω ^ 2 ∂P :=
    integral_map hg (by fun_prop)
  have h2 : Var[fun y : ℝ => y; gaussianReal 0 v] = v := variance_fun_id_gaussianReal
  rw [variance_of_integral_eq_zero aemeasurable_id' integral_id_gaussianReal] at h2
  rw [← h1, h, h2]

/-- A linear map on the tests with `G ψ` Gaussian of variance `‖ψ‖²` extends to a white
noise. -/
private lemma NG03_noise_extend {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (G : (E4 → ℝ) → Ω → ℝ)
    (hm : ∀ ψ : E4 → ℝ, IsTestFn Set.univ ψ → MemLp (G ψ) 2 P)
    (hadd : ∀ ψ χ : E4 → ℝ, IsTestFn Set.univ ψ → IsTestFn Set.univ χ →
      G (ψ + χ) =ᵐ[P] G ψ + G χ)
    (hsmul : ∀ (a : ℝ) (ψ : E4 → ℝ), IsTestFn Set.univ ψ → G (a • ψ) =ᵐ[P] a • G ψ)
    (hlaw : ∀ ψ : E4 → ℝ, IsTestFn Set.univ ψ →
      P.map (G ψ) = gaussianReal 0 (∫ x, ψ x ^ 2).toNNReal) :
    ∃ Wn : (E4 → ℝ) → Ω → ℝ, IsWhiteNoise P Wn ∧
      ∀ ψ : E4 → ℝ, IsTestFn Set.univ ψ → Wn ψ =ᵐ[P] G ψ := by
  classical
  have hψL : ∀ ψ : testFnSubmodule (Set.univ : Set E4), MemLp ψ.1 2 (volume : Measure E4) :=
    fun ψ => ψ.2.1.continuous.memLp_of_hasCompactSupport ψ.2.2.1
  let e : testFnSubmodule (Set.univ : Set E4) →ₗ[ℝ] Lp ℝ 2 (volume : Measure E4) :=
    { toFun := fun ψ => (hψL ψ).toLp ψ.1
      map_add' := fun ψ χ => MemLp.toLp_add (hψL ψ) (hψL χ)
      map_smul' := fun a ψ => MemLp.toLp_const_smul a (hψL ψ) }
  let f : testFnSubmodule (Set.univ : Set E4) →ₗ[ℝ] Lp ℝ 2 P :=
    { toFun := fun ψ => (hm ψ.1 ψ.2).toLp (G ψ.1)
      map_add' := fun ψ χ => by
        rw [← MemLp.toLp_add (hm ψ.1 ψ.2) (hm χ.1 χ.2)]
        exact MemLp.toLp_congr _ _ (hadd ψ.1 χ.1 ψ.2 χ.2)
      map_smul' := fun a ψ => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul a (hm ψ.1 ψ.2)]
        exact MemLp.toLp_congr _ _ (hsmul a ψ.1 ψ.2) }
  have hnorm : ∀ ψ, ‖f ψ‖ = ‖e ψ‖ := by
    intro ψ
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    change ‖(hm ψ.1 ψ.2).toLp (G ψ.1)‖ ^ 2 = ‖(hψL ψ).toLp ψ.1‖ ^ 2
    rw [NG03_noise_normSq, NG03_noise_normSq,
      NG03_noise_second (hm ψ.1 ψ.2).aemeasurable _ (hlaw ψ.1 ψ.2),
      Real.coe_toNNReal _ (integral_nonneg fun x => sq_nonneg _)]
  have hdense : DenseRange e := by
    refine Dense.mono ?_ (Lp.dense_hasCompactSupport_contDiff (F := ℝ)
      (μ := (volume : Measure E4)) (p := 2) ENNReal.ofNat_ne_top)
    rintro g ⟨φ, hgφ, hφc, hφs⟩
    have hφ : IsTestFn Set.univ φ := ⟨hφs, hφc, Set.subset_univ _⟩
    refine ⟨⟨φ, hφ⟩, Lp.ext ?_⟩
    exact (hψL ⟨φ, hφ⟩).coeFn_toLp.trans hgφ.symm
  have hbd : ∃ C, ∀ ψ, ‖f ψ‖ ≤ C * ‖e ψ‖ :=
    ⟨1, fun ψ => by rw [hnorm, one_mul]⟩
  set U := f.extendOfNorm e with hU
  have hUe : ∀ ψ, U (e ψ) = f ψ := fun ψ => LinearMap.extendOfNorm_eq hdense hbd ψ
  have hUn : ∀ g, ‖U g‖ = ‖g‖ := by
    intro g
    refine hdense.induction_on (p := fun g => ‖U g‖ = ‖g‖) g
      (isClosed_eq (by fun_prop) continuous_norm) fun ψ => ?_
    rw [hUe, hnorm]
  let V : Lp ℝ 2 (volume : Measure E4) →ₗᵢ[ℝ] Lp ℝ 2 P := ⟨U.toLinearMap, hUn⟩
  -- every value of the extension is a centred Gaussian
  have hUlaw : ∀ g, P.map (U g) = gaussianReal 0 (‖g‖ ^ 2).toNNReal := by
    intro g
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (hdense g)
    choose ψ hψ using hu
    have h1 : Tendsto (fun n => U (u n)) atTop (𝓝 (U g)) := (U.continuous.tendsto g).comp hlim
    obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
    refine LatticeProb.map_eq_gaussianReal_of_tendsto_ae (X := fun n => ⇑(U (u (ns n))))
      (σ := fun n => (‖u (ns n)‖ ^ 2).toNNReal)
      (fun n => (Lp.stronglyMeasurable _).measurable) (Lp.stronglyMeasurable _).measurable
      (fun n => ?_) hae ?_
    · have h2 : ⇑(U (u (ns n))) =ᵐ[P] G (ψ (ns n)).1 := by
        rw [← hψ (ns n), hUe]
        exact (hm _ (ψ (ns n)).2).coeFn_toLp
      rw [Measure.map_congr h2, hlaw _ (ψ (ns n)).2, ← hψ (ns n)]
      change _ = gaussianReal 0 (‖(hψL (ψ (ns n))).toLp (ψ (ns n)).1‖ ^ 2).toNNReal
      rw [NG03_noise_normSq]
    · simp only [Real.coe_toNNReal _ (sq_nonneg _)]
      exact ((hlim.comp hns.tendsto_atTop).norm).pow 2
  let Wn : (E4 → ℝ) → Ω → ℝ := fun g =>
    if hg : MemLp g 2 (volume : Measure E4) then ⇑(U (hg.toLp g)) else 0
  have hWn : ∀ g (hg : MemLp g 2 (volume : Measure E4)), Wn g = ⇑(U (hg.toLp g)) :=
    fun g hg => dite_eq_left hg
  have hmeas : ∀ g : E4 → ℝ, MemLp g 2 volume → Measurable (Wn g) := fun g hg => by
    rw [hWn g hg]
    exact (Lp.stronglyMeasurable _).measurable
  refine ⟨Wn, ⟨hmeas, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨fun I => ?_⟩
    have hX : Measurable fun ω => I.restrict fun g => Wn g.1 ω :=
      measurable_pi_iff.2 fun g => hmeas g.1.1 g.1.2
    refine ⟨hX.aemeasurable, ⟨fun L => ?_⟩⟩
    set g : Lp ℝ 2 (volume : Measure E4) :=
      ∑ i : I, L (Pi.single i 1) • (i.1.2.toLp i.1.1) with hg
    have hLX : (fun ω => L (I.restrict fun g => Wn g.1 ω)) =ᵐ[P] U g := by
      have h1 : ∀ᵐ ω ∂P, U g ω = ∑ i : I, L (Pi.single i 1) * Wn i.1.1 ω := by
        have h2 : U g = ∑ i : I, L (Pi.single i 1) • U (i.1.2.toLp i.1.1) := by
          rw [hg, map_sum]
          simp only [map_smul]
        have h3 := Lp.coeFn_finsetSum Finset.univ
          (fun i : I => L (Pi.single i 1) • U (i.1.2.toLp i.1.1))
        have h4 : ∀ᵐ ω ∂P, ∀ i : I,
            (L (Pi.single i 1) • U (i.1.2.toLp i.1.1) : Lp ℝ 2 P) ω
              = L (Pi.single i 1) * U (i.1.2.toLp i.1.1) ω :=
          ae_all_iff.2 fun i => Lp.coeFn_smul _ _
        rw [h2]
        filter_upwards [h3, h4] with ω e3 e4
        rw [e3, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [e4 i, hWn _ i.1.2]
      filter_upwards [h1] with ω hω
      rw [hω]
      conv_lhs => rw [pi_eq_sum_univ' (I.restrict fun g => Wn g.1 ω)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl
    have hmap : (P.map fun ω => I.restrict fun g => Wn g.1 ω).map L
        = gaussianReal 0 (‖g‖ ^ 2).toNNReal := by
      rw [Measure.map_map L.continuous.measurable hX, ← hUlaw g]
      exact Measure.map_congr hLX
    have hmean : ∫ x, L x ∂(P.map fun ω => I.restrict fun g => Wn g.1 ω) = 0 := by
      have h := integral_map (μ := P.map fun ω => I.restrict fun g => Wn g.1 ω)
        L.continuous.measurable.aemeasurable (f := fun y : ℝ => y) (by fun_prop)
      rw [hmap, integral_id_gaussianReal] at h
      exact h.symm
    have hvar : Var[L; P.map fun ω => I.restrict fun g => Wn g.1 ω]
        = (‖g‖ ^ 2).toNNReal := by
      have h := variance_map (μ := P.map fun ω => I.restrict fun g => Wn g.1 ω)
        (X := fun y : ℝ => y) (Y := L) (by fun_prop) L.continuous.measurable.aemeasurable
      rw [hmap, variance_fun_id_gaussianReal] at h
      exact h.symm
    rw [hmap, hmean, hvar, Real.toNNReal_coe]
  · intro g hg
    have h := integral_map (μ := P) (hmeas g hg).aemeasurable (f := fun y : ℝ => y) (by fun_prop)
    rw [← h, hWn g hg, hUlaw, integral_id_gaussianReal]
  · intro g h hg hh
    have h1 : ⟪V (hg.toLp g), V (hh.toLp h)⟫ = ⟪hg.toLp g, hh.toLp h⟫ := V.inner_map_map _ _
    rw [L2.inner_def, L2.inner_def] at h1
    rw [hWn g hg, hWn h hh]
    refine (integral_congr_ae (Eventually.of_forall fun ω => ?_)).trans
      (h1.trans (integral_congr_ae ?_))
    · change U (hg.toLp g) ω * U (hh.toLp h) ω
        = ⟪U (hg.toLp g) ω, U (hh.toLp h) ω⟫
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    · filter_upwards [hg.coeFn_toLp, hh.coeFn_toLp] with x e1 e2
      rw [e1, e2, RCLike.inner_apply, conj_trivial, mul_comm]
  · intro ψ hψ
    have hψ2 := hψL ⟨ψ, hψ⟩
    rw [hWn ψ hψ2]
    have h : U (hψ2.toLp ψ) = f ⟨ψ, hψ⟩ := hUe ⟨ψ, hψ⟩
    rw [h]
    exact (hm ψ hψ).coeFn_toLp

/-! ### The Laplacian of a test function -/

private lemma NG03_noise_testLaplacian {ψ : E4 → ℝ} (hψ : IsTestFn Set.univ ψ) :
    IsTestFn Set.univ (Laplacian.laplacian ψ) := by
  have hle : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := le_of_eq rfl
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ ψ)) :=
    (hψ.1.fderiv_right hle).fderiv_right hle
  have e : Laplacian.laplacian ψ = fun z => ∑ i : Fin 4, fderiv ℝ (fderiv ℝ ψ) z
      (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
    funext z
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis ψ
      (EuclideanSpace.basisFun (Fin 4) ℝ)]
    exact Finset.sum_congr rfl fun i _ => by simp [iteratedFDeriv_two_apply]
  rw [e]
  refine ⟨?_, ?_, Set.subset_univ _⟩
  · exact ContDiff.sum fun i _ => (h2.clm_apply contDiff_const).clm_apply contDiff_const
  · refine HasCompactSupport.intro ((hψ.2.1.fderiv ℝ).fderiv ℝ) fun z hz => ?_
    simp [image_eq_zero_of_notMem_tsupport hz]

private lemma NG03_noise_lapAdd {ψ χ : E4 → ℝ} (hψ : IsTestFn Set.univ ψ)
    (hχ : IsTestFn Set.univ χ) :
    Laplacian.laplacian (ψ + χ) = Laplacian.laplacian ψ + Laplacian.laplacian χ := by
  have h2 : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  funext x
  exact (hψ.1.of_le h2).contDiffAt.laplacian_add (hχ.1.of_le h2).contDiffAt

private lemma NG03_noise_lapSmul (a : ℝ) {ψ : E4 → ℝ} (hψ : IsTestFn Set.univ ψ) :
    Laplacian.laplacian (a • ψ) = a • Laplacian.laplacian ψ := by
  have h2 : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  funext x
  exact InnerProductSpace.laplacian_smul a (hψ.1.of_le h2).contDiffAt

/-! ### The scale limit -/

private lemma NG03_noise_integrable {Ω : Type} [MeasurableSpace Ω] {χ : ℝ → ℝ}
    {P : Measure Ω} {X : ℝ≥0 → E4 → Ω → ℝ} (hX : IsScaleField χ P X) (l : ℝ≥0) (ω : Ω)
    {φ : E4 → ℝ} (hφ : IsTestFn Set.univ φ) : Integrable fun x => X l x ω * φ x :=
  (((hX.continuous ω).comp (Continuous.prodMk_right l)).mul
    hφ.1.continuous).integrable_of_hasCompactSupport (HasCompactSupport.mul_left hφ.2.1)

/-- Two limits in `L²` of the same sequence agree almost everywhere. -/
private lemma NG03_noise_limUnique {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → Ω → ℝ} {g h : Ω → ℝ}
    (h1 : Tendsto (fun i => eLpNorm (fun ω => f i ω - g ω) 2 P) l (𝓝 0))
    (h2 : Tendsto (fun i => eLpNorm (fun ω => f i ω - h ω) 2 P) l (𝓝 0)) : g =ᵐ[P] h := by
  have h0 : eLpNorm (g - h) 2 P ≤ 0 := by
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine ge_of_tendsto' hsum fun i => ?_
    have e : g - h = (fun ω => f i ω - h ω) - fun ω => f i ω - g ω := by
      funext ω
      simp only [Pi.sub_apply]
      ring
    rw [e, add_comm]
    exact eLpNorm_sub_le one_le_two
  have h3 := (eLpNorm_eq_zero_iff two_ne_zero).1 (nonpos_iff_eq_zero.1 h0)
  filter_upwards [h3] with ω hω
  exact sub_eq_zero.1 hω

/-! ### The statement -/

theorem NG03_noise_holds : NG03_noise := by
  intro h01 h02 h14 hcon χ hχ Ω _ P _ X F hin Xlim D v W hc
  -- the law of the right side, carried over from a coupling
  have hlaw : ∀ ψ : E4 → ℝ, IsTestFn Set.univ ψ →
      P.map (noiseLimit F Xlim ψ) = gaussianReal 0 (∫ x, ψ x ^ 2).toNNReal := by
    intro ψ hψ
    have hNk : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    obtain ⟨s, _, Ω₀, _, P₀, _, h, Fl, X₀, F₀, Xlim₀, hcpl⟩ :=
      h14 χ hχ (fun k : ℕ => (k : ℝ) + 1) hNk fun k => by
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
    obtain ⟨Xlim', D', v', W', hc'⟩ := hcon χ hχ Ω₀ P₀ X₀ F₀ hcpl.input
    have h1 := (h01.2 χ hχ _ Ω₀ P₀ h Fl X₀ F₀ Xlim₀ hcpl 1 one_pos ψ hψ).2.2
    have hΔ := NG03_noise_testLaplacian hψ
    have hsame : noiseLimit F₀ Xlim' ψ =ᵐ[P₀] noiseLimit F₀ Xlim₀ ψ := by
      have h3 : Xlim' (Laplacian.laplacian ψ) =ᵐ[P₀] Xlim₀ (Laplacian.laplacian ψ) :=
        NG03_noise_limUnique (hc'.scaleLimit _ hΔ).2 (hcpl.scaleLimit _ hΔ).2
      filter_upwards [h3] with ω hω
      simp only [noiseLimit, hω]
    have h2 := (h02 χ hχ Ω P X F hin Xlim D v W hc Ω₀ P₀ X₀ F₀ hcpl.input Xlim' D' v' W' hc').1
      0 Fin.elim0 Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)
      1 (fun _ => Laplacian.laplacian ψ) (fun _ => hΔ)
      1 (fun _ => Laplacian.laplacian ψ) (fun _ => ⟨hΔ.1.continuous, hΔ.2.1⟩)
    have h4 := h2.comp (u := fun q : (Fin 0 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) =>
      (q.2.1 0 + q.2.2 0) / (8 * nuStar)) (by fun_prop)
    calc P.map (noiseLimit F Xlim ψ) = P₀.map (noiseLimit F₀ Xlim' ψ) := h4.map_eq
      _ = P₀.map (noiseLimit F₀ Xlim₀ ψ) := Measure.map_congr hsame
      _ = _ := h1
  have hmem : ∀ ψ : E4 → ℝ, IsTestFn Set.univ ψ → MemLp (noiseLimit F Xlim ψ) 2 P := by
    intro ψ hψ
    have hΔ := NG03_noise_testLaplacian hψ
    have hF : StronglyMeasurable (Function.uncurry fun (x : E4) (ω : Ω) => F x ω) :=
      stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        hin.pinned.continuous (fun x => (hin.pinned.measurable x).stronglyMeasurable)
    have h1 : AEStronglyMeasurable (noiseLimit F Xlim ψ) P := by
      have h2 : StronglyMeasurable fun ω => ∫ x, F x ω * Laplacian.laplacian ψ x :=
        StronglyMeasurable.integral_prod_left' (μ := (volume : Measure E4))
          (hF.mul (hΔ.1.continuous.stronglyMeasurable.comp_measurable measurable_fst))
      exact (((hc.scaleLimit _ hΔ).1.aestronglyMeasurable.add
        h2.aestronglyMeasurable).aemeasurable.div_const (8 * nuStar)).aestronglyMeasurable
    have h3 : MemLp id 2 (P.map (noiseLimit F Xlim ψ)) := by
      rw [hlaw ψ hψ]
      exact IsGaussian.memLp_two_id
    exact (memLp_map_measure_iff (by fun_prop) h1.aemeasurable).1 h3
  have hFi : ∀ (ω : Ω) (φ : E4 → ℝ), IsTestFn Set.univ φ →
      Integrable fun x => F x ω * φ x := fun ω φ hφ =>
    ((hin.pinned.continuous ω).mul hφ.1.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left hφ.2.1)
  -- the right side is linear in the test
  have hadd : ∀ ψ φ : E4 → ℝ, IsTestFn Set.univ ψ → IsTestFn Set.univ φ →
      noiseLimit F Xlim (ψ + φ) =ᵐ[P] noiseLimit F Xlim ψ + noiseLimit F Xlim φ := by
    intro ψ φ hψ hφ
    have h1 := NG03_noise_testLaplacian hψ
    have h2 := NG03_noise_testLaplacian hφ
    have h12 : IsTestFn Set.univ (Laplacian.laplacian ψ + Laplacian.laplacian φ) :=
      (testFnSubmodule Set.univ).add_mem h1 h2
    have h3 : Xlim (Laplacian.laplacian ψ + Laplacian.laplacian φ)
        =ᵐ[P] Xlim (Laplacian.laplacian ψ) + Xlim (Laplacian.laplacian φ) := by
      refine NG03_noise_limUnique (l := (atTop : Filter ℝ≥0))
        (hc.scaleLimit _ h12).2 ?_
      have hsum := (hc.scaleLimit _ h1).2.add (hc.scaleLimit _ h2).2
      rw [add_zero] at hsum
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
        (fun _ => zero_le) fun l => ?_
      have e : (fun ω => (∫ x, X l x ω * (Laplacian.laplacian ψ + Laplacian.laplacian φ) x)
          - (Xlim (Laplacian.laplacian ψ) + Xlim (Laplacian.laplacian φ)) ω)
          = (fun ω => (∫ x, X l x ω * Laplacian.laplacian ψ x)
              - Xlim (Laplacian.laplacian ψ) ω)
            + fun ω => (∫ x, X l x ω * Laplacian.laplacian φ x)
              - Xlim (Laplacian.laplacian φ) ω := by
        funext ω
        simp only [Pi.add_apply, mul_add]
        rw [integral_add (NG03_noise_integrable hin.scale l ω h1)
          (NG03_noise_integrable hin.scale l ω h2)]
        ring
      rw [e]
      exact eLpNorm_add_le one_le_two
    filter_upwards [h3] with ω hω
    simp only [noiseLimit, NG03_noise_lapAdd hψ hφ, Pi.add_apply] at hω ⊢
    simp only [hω, mul_add]
    rw [integral_add (hFi ω _ h1) (hFi ω _ h2)]
    ring
  have hsmul : ∀ (a : ℝ) (ψ : E4 → ℝ), IsTestFn Set.univ ψ →
      noiseLimit F Xlim (a • ψ) =ᵐ[P] a • noiseLimit F Xlim ψ := by
    intro a ψ hψ
    have h1 := NG03_noise_testLaplacian hψ
    have h1a : IsTestFn Set.univ (a • Laplacian.laplacian ψ) :=
      (testFnSubmodule Set.univ).smul_mem a h1
    have h3 : Xlim (a • Laplacian.laplacian ψ)
        =ᵐ[P] a • Xlim (Laplacian.laplacian ψ) := by
      refine NG03_noise_limUnique (l := (atTop : Filter ℝ≥0))
        (hc.scaleLimit _ h1a).2 ?_
      have hsum := ENNReal.Tendsto.const_mul (a := ‖a‖ₑ) (hc.scaleLimit _ h1).2
        (Or.inr enorm_ne_top)
      rw [mul_zero] at hsum
      refine hsum.congr fun l => ?_
      have e : (fun ω => (∫ x, X l x ω * (a • Laplacian.laplacian ψ) x)
          - (a • Xlim (Laplacian.laplacian ψ)) ω)
          = a • fun ω => (∫ x, X l x ω * Laplacian.laplacian ψ x)
              - Xlim (Laplacian.laplacian ψ) ω := by
        funext ω
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, integral_const_mul, mul_sub]
      rw [e, eLpNorm_const_smul]
    filter_upwards [h3] with ω hω
    simp only [noiseLimit, NG03_noise_lapSmul a hψ, Pi.smul_apply, smul_eq_mul] at hω ⊢
    simp only [hω, mul_left_comm _ a, integral_const_mul]
    ring
  obtain ⟨Wn, hW, hWψ⟩ := NG03_noise_extend P (noiseLimit F Xlim) hmem hadd hsmul hlaw
  exact ⟨Wn, hW, fun ψ hψ => hWψ ψ hψ⟩

end D4

#print axioms D4.NG03_noise_holds
