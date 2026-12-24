-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
P08 (l.395-398): weighting a centred Gaussian family by `exp(λZ - λ² Var Z / 2)`, `Z` a
member, adds `λ Cov(Y, Z)` to the mean of each member `Y`.
Route: `Y_i = U_i + β_i Z` with `β_i = Cov(Y_i, Z) / Var Z`; the family `U` is uncorrelated
with `Z`, hence independent of it, and the weight acts on the one variable `Z` only.
-/
import D4.Pieces.Scales

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- The tilt of one centred Gaussian variable. -/
private theorem P08_tilt_real (v : ℝ≥0) (lam : ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z * ENNReal.ofReal (Real.exp (lam * z - lam ^ 2 * v / 2)) ∂(gaussianReal 0 v) =
      ∫⁻ z, f (z + lam * v) ∂(gaussianReal 0 v) := by
  by_cases hv : v = 0
  · subst hv
    simp [gaussianReal_zero_var, lintegral_dirac]
  have hshift : (gaussianReal 0 v).map (fun z => z + lam * v) = gaussianReal (lam * v) v := by
    rw [gaussianReal_map_add_const, zero_add]
  have hg : Measurable fun z : ℝ => z + lam * v := measurable_id'.add_const _
  rw [← lintegral_map hf hg, hshift,
    gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hf]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply, gaussianPDF]
  have hpdf : gaussianPDFReal 0 v z * Real.exp (lam * z - lam ^ 2 * v / 2) =
      gaussianPDFReal (lam * v) v z := by
    have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
    simp only [gaussianPDFReal]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring
  rw [← hpdf, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  ring

theorem P08_tilt_holds : P08_tilt := by
  intro Ω _ P _ ι Y hY hYm hY0 i0 lam G hG
  set Z : Ω → ℝ := Y i0 with hZdef
  set v : ℝ≥0 := (variance Z P).toNNReal with hvdef
  have hv : (v : ℝ) = variance Z P := Real.coe_toNNReal _ (variance_nonneg _ _)
  have hmem : ∀ i, MemLp (Y i) 2 P := fun i => (hY.hasGaussianLaw_eval i).memLp_two
  set β : ι → ℝ := fun i => covariance (Y i) Z P / variance Z P with hβ
  have hβv : ∀ i, β i * variance Z P = covariance (Y i) Z P := by
    intro i
    by_cases h0 : variance Z P = 0
    · have hZae : ∀ᵐ ω ∂P, Z ω = 0 := by
        have h0' : evariance Z P = 0 := by
          rw [← ENNReal.ofReal_toReal (hmem i0).evariance_lt_top.ne]
          change ENNReal.ofReal (variance Z P) = 0
          rw [h0, ENNReal.ofReal_zero]
        have h := (evariance_eq_zero_iff (hmem i0).aemeasurable).1 h0'
        filter_upwards [h] with ω hω
        exact hω.trans (hY0 i0)
      have : covariance (Y i) Z P = 0 := by
        rw [covariance]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hZae] with ω hω
        simp [hω, show ∫ x, Z x ∂P = 0 from hY0 i0]
      rw [this, h0, mul_zero]
    · exact div_mul_cancel₀ _ h0
  set U : ι → Ω → ℝ := fun i ω => Y i ω - β i * Z ω with hU
  have hUm : ∀ i, Measurable (U i) := fun i => (hYm i).sub ((hYm i0).const_mul _)
  -- `U` and `Z` are jointly Gaussian
  have hjoint : IsGaussianProcess (Sum.elim U (fun _ : Unit => Z)) P := by
    classical
    refine hY.of_isGaussianProcess fun s => ?_
    rcases s with i | u
    · refine ⟨{i, i0}, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({i, i0} : Finset ι) => ℝ)
          ⟨i, by simp⟩) - β i • (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : ({i, i0} : Finset ι) => ℝ) ⟨i0, by simp⟩), fun ω => ?_⟩
      simp [hU, hZdef, Finset.restrict]
    · refine ⟨{i0}, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({i0} : Finset ι) => ℝ)
          ⟨i0, by simp⟩, fun ω => ?_⟩
      simp [hZdef, Finset.restrict]
  have hcov : ∀ (i : ι) (_ : Unit), covariance (U i) Z P = 0 := by
    intro i _
    have h1 : covariance (U i) Z P = covariance (Y i) Z P - β i * variance Z P := by
      have h2 : U i = Y i - fun ω => β i * Z ω := rfl
      rw [h2, covariance_sub_left (hmem i) ((hmem i0).const_mul _) (hmem i0),
        covariance_const_mul_left, covariance_self (hYm i0).aemeasurable]
    rw [h1, hβv, sub_self]
  have hind : IndepFun (fun ω i => U i ω) (fun ω (_ : Unit) => Z ω) P :=
    hjoint.indepFun_of_covariance_eq_zero (fun i => (hUm i).aemeasurable)
      (fun _ => (hYm i0).aemeasurable) hcov
  have hind' : IndepFun (fun ω i => U i ω) Z P :=
    hind.comp measurable_id (measurable_pi_apply ())
  have hUv : Measurable fun ω i => U i ω := measurable_pi_iff.2 hUm
  have hZm : Measurable Z := hYm i0
  have hlawZ : P.map Z = gaussianReal 0 v := by
    have h := (hY.hasGaussianLaw_eval i0).map_eq_gaussianReal
    rw [show ∫ x, Z x ∂P = 0 from hY0 i0] at h
    exact h
  set μU : Measure (ι → ℝ) := P.map (fun ω i => U i ω) with hμU
  have : IsProbabilityMeasure μU := (Measure.isProbabilityMeasure_map_iff hUv.aemeasurable).2
      inferInstance
  have hlaw : P.map (fun ω => ((fun i => U i ω), Z ω)) = μU.prod (gaussianReal 0 v) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hUv.aemeasurable hZm.aemeasurable).1 hind', hlawZ]
  have hrec : Measurable fun p : (ι → ℝ) × ℝ => G (fun i => p.1 i + β i * p.2) :=
    hG.comp (measurable_pi_iff.2 fun i =>
      ((measurable_pi_apply i).comp measurable_fst).add (measurable_snd.const_mul _))
  have key : ∀ F : (ι → ℝ) × ℝ → ℝ≥0∞, Measurable F →
      ∫⁻ ω, F ((fun i => U i ω), Z ω) ∂P = ∫⁻ u, ∫⁻ z, F (u, z) ∂(gaussianReal 0 v) ∂μU := by
    intro F hF
    rw [← lintegral_map hF (hUv.prodMk hZm), hlaw, lintegral_prod _ hF.aemeasurable]
  have hY_U : ∀ ω, (fun i => Y i ω) = fun i => U i ω + β i * Z ω := by
    intro ω; funext i; simp [hU]
  have hshift : ∀ ω, (fun i => Y i ω + lam * covariance (Y i) Z P) =
      fun i => U i ω + β i * (Z ω + lam * v) := by
    intro ω; funext i
    rw [hv, ← hβv i]
    simp only [hU]
    ring
  have hL := key (fun p => G (fun i => p.1 i + β i * p.2) *
      ENNReal.ofReal (Real.exp (lam * p.2 - lam ^ 2 * v / 2)))
    (hrec.mul (by fun_prop))
  have hR := key (fun p => G (fun i => p.1 i + β i * (p.2 + lam * v)))
    (hrec.comp (measurable_fst.prodMk (measurable_snd.add_const _)))
  simp only [← hv, hY_U]
  rw [hL]
  simp only [hshift]
  rw [hR]
  refine lintegral_congr fun u => ?_
  exact P08_tilt_real v lam (fun z => G (fun i => u i + β i * z))
    (hrec.comp (measurable_const.prodMk measurable_id))

end D4
