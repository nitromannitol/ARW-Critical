/-
NG09: the two shift bounds (l.1625-1700 of the text).  The tilt by `𝒲(a)` is a
shift of the finitely many cells that the tested odometer sees; a positive shift is
bounded below by the walk, a negative one by a shorter time.
-/
import D4.Stage2.NonGauss
import Sandpile.External.LocalCLTProved
import Sandpile.Support.ContCell
import Sandpile.Support.Iterate
import Sandpile.Support.Smoothed
import Sandpile.Support.LinStationary
import Sandpile.Support.Odometer
import Sandpile.Support.TightD4Covariance
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import D4.Stage2.Proofs.Shared.CellSet

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### The shift of a finite Gaussian vector -/

private lemma NG09_tilt_one (c : ℝ) :
    gaussianReal c 1 = (gaussianReal 0 1).withDensity
      (fun v => ENNReal.ofReal (Real.exp (c * v - c ^ 2 / 2))) := by
  rw [gaussianReal_of_var_ne_zero c one_ne_zero, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  congr 1
  funext v
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal]
  rw [mul_assoc _ (Real.exp _), ← Real.exp_add]
  congr 2
  push_cast
  ring

private lemma NG09_pi {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    Measure.pi (fun i => gaussianReal (c i) 1) =
      (Measure.pi fun _ : ι => gaussianReal 0 1).withDensity
        (fun v => ENNReal.ofReal (∏ i, Real.exp (c i * v i - c i ^ 2 / 2))) := by
  refine Measure.pi_eq fun s hs => ?_
  have hd : ∀ i, Integrable (fun v => Real.exp (c i * v - c i ^ 2 / 2))
      ((gaussianReal 0 1).restrict (s i)) := by
    intro i
    refine Integrable.restrict ?_
    simp only [sub_eq_add_neg, Real.exp_add]
    exact (integrable_exp_mul_gaussianReal (c i)).mul_const _
  have h0 : ∀ i (v : ℝ), 0 ≤ Real.exp (c i * v - c i ^ 2 / 2) := fun i v =>
    (Real.exp_pos _).le
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod (𝕜 := ℝ) hd)
      (Eventually.of_forall fun v => Finset.prod_nonneg fun i _ => h0 i _),
    integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun i v => Real.exp (c i * v - c i ^ 2 / 2)),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (h0 i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hd i) (Eventually.of_forall (h0 i)),
    NG09_tilt_one (c i), withDensity_apply _ (hs i)]

private lemma NG09_shift_pi {ι : Type*} [Fintype ι] (c : ι → ℝ) (F : (ι → ℝ) → ℝ)
    (hF : Measurable F) :
    ∫ v, F v * ∏ i, Real.exp (c i * v i - c i ^ 2 / 2)
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      ∫ v, F (fun i => v i + c i) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have hmap : (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun v i => v i + c i) =
      Measure.pi fun i => gaussianReal (c i) 1 := by
    have h1 : ∀ i, (gaussianReal 0 1).map (fun v => v + c i) = gaussianReal (c i) 1 := by
      intro i
      rw [gaussianReal_map_add_const, zero_add]
    have : ∀ i, SigmaFinite ((gaussianReal 0 1).map (fun v => v + c i)) := fun i => by
      rw [h1 i]; infer_instance
    rw [Measure.pi_map_pi (f := fun i v => v + c i) fun i => by fun_prop]
    simp only [h1]
  have hm : Measurable fun (v : ι → ℝ) i => v i + c i := by fun_prop
  rw [← integral_map hm.aemeasurable hF.aestronglyMeasurable, hmap, NG09_pi c,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun v => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le), mul_comm]

/-! ### Cells and the white noise -/

private lemma NG09_memLp_mul {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Wn : (E4 → ℝ) → Ω → ℝ} (hW : IsWhiteNoise P Wn) (f : E4 → ℝ) (hf : MemLp f 2 volume) :
    MemLp (Wn f) 2 P :=
  (hW.gaussian.hasGaussianLaw_eval ⟨f, hf⟩).memLp_two

/-- Cameron-Martin for the finitely many cells of `Y`. -/
private lemma NG09_cm {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Wn : (E4 → ℝ) → Ω → ℝ) (hW : IsWhiteNoise P Wn) (N : ℝ) (hN : 0 < N)
    (Y : Finset (Sandpile.Site 4)) (a : E4 → ℝ) (haL : MemLp a 2 volume)
    (ha1 : ∫ x, a x ^ 2 = 1) (θ : ℝ) (F : (Y → ℝ) → ℝ) (hF : Measurable F)
    (hlaw : P.map (fun ω (y : Y) => N ^ 2 * Wn ((cellSet N y.1).indicator 1) ω) =
      Measure.pi fun _ : Y => gaussianReal 0 1) :
    ∫ ω, F (fun y => N ^ 2 * Wn ((cellSet N y.1).indicator 1) ω) *
        Real.exp (θ * Wn a ω - θ ^ 2 / 2) ∂P =
      ∫ v, F (fun y => v y + θ * (N ^ 2 * ∫ z in cellSet N y.1, a z))
        ∂(Measure.pi fun _ : Y => gaussianReal 0 1) := by
  classical
  set f : Y → E4 → ℝ := fun y => (cellSet N y.1).indicator 1 with hf
  set β : Y → ℝ := fun y => N ^ 2 * ∫ z in cellSet N y.1, a z with hβ
  have hfL : ∀ y, MemLp (f y) 2 volume := fun y =>
    memLp_indicator_const 2 (cellSet_volume N hN y.1).1 (1 : ℝ)
      (Or.inr (by rw [(cellSet_volume N hN y.1).2]; exact ENNReal.ofReal_ne_top))
  set h : E4 → ℝ := fun z => ∑ y, β y * N ^ 2 * f y z with hh
  have hhL : MemLp h 2 volume :=
    memLp_finsetSum _ fun y _ => (hfL y).const_mul (β y * N ^ 2)
  set g : E4 → ℝ := fun z => a z - h z with hg
  have hgL : MemLp g 2 volume := haL.sub hhL
  have hpt : ∀ y z, f y z * g z = (cellSet N y.1).indicator (fun w => a w - β y * N ^ 2) z := by
    intro y z
    by_cases hz : z ∈ cellSet N y.1
    · have h1 : h z = β y * N ^ 2 := by
        rw [hh]
        refine (Finset.sum_eq_single y (fun y' _ hy' => ?_) (by simp)).trans ?_
        · have : z ∉ cellSet N y'.1 := fun hz' =>
            hy' (Subtype.ext (funext fun i => (hz' i).symm.trans (hz i)))
          simp [hf, this]
        · simp [hf, hz]
      simp [hf, hg, h1, hz]
    · simp [hf, hz]
  have haI : ∀ y : Y, IntegrableOn a (cellSet N y.1) := by
    intro y
    refine ((hfL y).integrable_mul haL).integrableOn.congr_fun (fun z hz => ?_)
      (cellSet_volume N hN y.1).1
    simp [hf, hz]
  have horth : ∀ y, ∫ z, f y z * g z = 0 := by
    intro y
    have hfin : volume (cellSet N y.1) ≠ ∞ := by
      rw [(cellSet_volume N hN y.1).2]; exact ENNReal.ofReal_ne_top
    simp only [hpt]
    rw [integral_indicator (cellSet_volume N hN y.1).1,
      integral_sub (haI y) (integrableOn_const hfin), setIntegral_const, measureReal_def,
      (cellSet_volume N hN y.1).2, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    simp only [hβ]
    field_simp
    ring
  have hcovI : ∀ u w : E4 → ℝ, MemLp u 2 volume → MemLp w 2 volume →
      cov[Wn u, Wn w; P] = ∫ z, u z * w z := by
    intro u w hu hw
    rw [← hW.covariance _ _ hu hw, covariance, hW.centred _ hu, hW.centred _ hw]
    simp only [sub_zero]
  -- the variance of `Wn g`
  have hfa : ∀ y, ∫ z, f y z * a z = ∫ z in cellSet N y.1, a z := by
    intro y
    rw [← integral_indicator (cellSet_volume N hN y.1).1]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ cellSet N y.1 <;> simp [hf, hz]
  have hgg : ∫ z, g z * g z = 1 - ∑ y, β y ^ 2 := by
    have h1 : (fun z => g z * g z) =
        fun z => (a z * a z - ∑ y, β y * N ^ 2 * (f y z * a z))
          - ∑ y, β y * N ^ 2 * (f y z * g z) := by
      funext z
      have e1 : ∑ y, β y * N ^ 2 * (f y z * a z) = h z * a z := by
        rw [hh]; simp only [Finset.sum_mul, mul_assoc]
      have e2 : ∑ y, β y * N ^ 2 * (f y z * g z) = h z * g z := by
        rw [hh]; simp only [Finset.sum_mul, mul_assoc]
      rw [e1, e2, hg]; ring
    have i1 : Integrable (fun z => a z * a z) := haL.integrable_mul haL
    have i2 : ∀ y, Integrable (fun z => β y * N ^ 2 * (f y z * a z)) := fun y =>
      ((hfL y).integrable_mul haL).const_mul _
    have i3 : ∀ y, Integrable (fun z => β y * N ^ 2 * (f y z * g z)) := fun y =>
      ((hfL y).integrable_mul hgL).const_mul _
    have i4 : Integrable (fun z => ∑ y, β y * N ^ 2 * (f y z * a z)) :=
      integrable_finsetSum _ fun y _ => i2 y
    have i5 : Integrable (fun z => a z * a z - ∑ y, β y * N ^ 2 * (f y z * a z)) := i1.sub i4
    have i6 : Integrable (fun z => ∑ y, β y * N ^ 2 * (f y z * g z)) :=
      integrable_finsetSum _ fun y _ => i3 y
    rw [h1, integral_sub i5 i6, integral_sub i1 i4,
      integral_finsetSum _ fun y _ => i2 y, integral_finsetSum _ fun y _ => i3 y]
    have ea : ∫ z, a z * a z = 1 := by
      rw [← ha1]; simp only [sq]
    have e3 : ∑ y, ∫ z, β y * N ^ 2 * (f y z * g z) = 0 :=
      Finset.sum_eq_zero fun y _ => by rw [integral_const_mul, horth, mul_zero]
    have e4 : ∑ y, ∫ z, β y * N ^ 2 * (f y z * a z) = ∑ y, β y ^ 2 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [integral_const_mul, hfa]
      simp only [hβ]
      ring
    rw [ea, e3, e4, sub_zero]
  -- `Wn a` is the sum of `Wn g` and of its projection on the cells
  have hdec : ∀ᵐ ω ∂P, Wn a ω = Wn g ω + ∑ y, β y * (N ^ 2 * Wn (f y) ω) := by
    set D : Ω → ℝ := fun ω => Wn a ω - Wn g ω - ∑ y, β y * N ^ 2 * Wn (f y) ω with hD
    have hDL : MemLp D 2 P := ((NG09_memLp_mul hW a haL).sub (NG09_memLp_mul hW g hgL)).sub
      (memLp_finsetSum _ fun y _ => (NG09_memLp_mul hW _ (hfL y)).const_mul _)
    have horthD : ∀ w, MemLp w 2 volume → ∫ ω, D ω * Wn w ω ∂P = 0 := by
      intro w hw
      have hw' := NG09_memLp_mul hW w hw
      have i1 : Integrable (fun ω => Wn a ω * Wn w ω) P :=
        (NG09_memLp_mul hW a haL).integrable_mul hw'
      have i2 : Integrable (fun ω => Wn g ω * Wn w ω) P :=
        (NG09_memLp_mul hW g hgL).integrable_mul hw'
      have i3 : ∀ y, Integrable (fun ω => β y * N ^ 2 * (Wn (f y) ω * Wn w ω)) P := fun y =>
        ((NG09_memLp_mul hW _ (hfL y)).integrable_mul hw').const_mul _
      have h1 : (fun ω => D ω * Wn w ω) = fun ω => (Wn a ω * Wn w ω - Wn g ω * Wn w ω)
          - ∑ y, β y * N ^ 2 * (Wn (f y) ω * Wn w ω) := by
        funext ω
        simp only [hD, sub_mul, Finset.sum_mul, mul_assoc]
      have i12 : Integrable (fun ω => Wn a ω * Wn w ω - Wn g ω * Wn w ω) P := i1.sub i2
      have i4 : Integrable (fun ω => ∑ y, β y * N ^ 2 * (Wn (f y) ω * Wn w ω)) P :=
        integrable_finsetSum _ fun y _ => i3 y
      rw [h1, integral_sub i12 i4, integral_sub i1 i2, integral_finsetSum _ fun y _ => i3 y]
      simp only [integral_const_mul]
      rw [hW.covariance _ _ haL hw, hW.covariance _ _ hgL hw]
      simp only [hW.covariance _ _ (hfL _) hw]
      have j1 : Integrable (fun z => a z * w z) := haL.integrable_mul hw
      have j2 : Integrable (fun z => g z * w z) := hgL.integrable_mul hw
      have j3 : ∀ y, Integrable (fun z => β y * N ^ 2 * (f y z * w z)) := fun y =>
        ((hfL y).integrable_mul hw).const_mul _
      have j12 : Integrable (fun z => a z * w z - g z * w z) := j1.sub j2
      have j4 : Integrable (fun z => ∑ y, β y * N ^ 2 * (f y z * w z)) :=
        integrable_finsetSum _ fun y _ => j3 y
      simp only [← integral_const_mul]
      rw [← integral_finsetSum _ fun y _ => j3 y, ← integral_sub j1 j2, ← integral_sub j12 j4]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
      have e : ∑ y, β y * N ^ 2 * (f y z * w z) = h z * w z := by
        rw [hh]; simp only [Finset.sum_mul, mul_assoc]
      simp only [e, hg, Pi.zero_apply]
      ring
    have hDD : ∫ ω, D ω * D ω ∂P = 0 := by
      have i1 : Integrable (fun ω => D ω * Wn a ω) P :=
        hDL.integrable_mul (NG09_memLp_mul hW a haL)
      have i2 : Integrable (fun ω => D ω * Wn g ω) P :=
        hDL.integrable_mul (NG09_memLp_mul hW g hgL)
      have i3 : ∀ y, Integrable (fun ω => β y * N ^ 2 * (D ω * Wn (f y) ω)) P := fun y =>
        (hDL.integrable_mul (NG09_memLp_mul hW _ (hfL y))).const_mul _
      have h1 : (fun ω => D ω * D ω) = fun ω => (D ω * Wn a ω - D ω * Wn g ω)
          - ∑ y, β y * N ^ 2 * (D ω * Wn (f y) ω) := by
        funext ω
        have e : ∑ y, β y * N ^ 2 * (D ω * Wn (f y) ω) =
            D ω * ∑ y, β y * N ^ 2 * Wn (f y) ω := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
        rw [e, ← mul_sub, ← mul_sub]
      have i12 : Integrable (fun ω => D ω * Wn a ω - D ω * Wn g ω) P := i1.sub i2
      have i4 : Integrable (fun ω => ∑ y, β y * N ^ 2 * (D ω * Wn (f y) ω)) P :=
        integrable_finsetSum _ fun y _ => i3 y
      rw [h1, integral_sub i12 i4, integral_sub i1 i2, integral_finsetSum _ fun y _ => i3 y,
        horthD a haL, horthD g hgL]
      rw [Finset.sum_eq_zero fun y _ => by rw [integral_const_mul, horthD _ (hfL y), mul_zero]]
      simp
    have h0 : (fun ω => D ω * D ω) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg _)
        (hDL.integrable_mul hDL)).1 hDD
    filter_upwards [h0] with ω hω
    have h2 : D ω = 0 := mul_self_eq_zero.1 hω
    have e : ∑ y, β y * N ^ 2 * Wn (f y) ω = ∑ y, β y * (N ^ 2 * Wn (f y) ω) := by
      simp only [mul_assoc]
    simp only [hD, e] at h2
    linarith
  -- independence
  set V : Ω → Y → ℝ := fun ω y => N ^ 2 * Wn (f y) ω with hV
  have hVm : ∀ y, Measurable fun ω => N ^ 2 * Wn (f y) ω := fun y =>
    (hW.measurable _ (hfL y)).const_mul _
  have hgm : Measurable (Wn g) := hW.measurable _ hgL
  have hG : IsGaussianProcess
      (Sum.elim (fun y ω => N ^ 2 * Wn (f y) ω) (fun _ : Unit => Wn g)) P := by
    have := (hW.gaussian.comp_right (Sum.elim (fun y => (⟨f y, hfL y⟩ :
        {u : E4 → ℝ // MemLp u 2 volume})) (fun _ : Unit => ⟨g, hgL⟩))).smul
      (Sum.elim (fun _ : Y => N ^ 2) (fun _ : Unit => (1 : ℝ)))
    convert this using 1
    funext s ω
    rcases s with y | u <;> simp
  have hind : IndepFun V (fun ω (_ : Unit) => Wn g ω) P := by
    refine hG.indepFun_of_covariance_eq_zero (X := fun y ω => N ^ 2 * Wn (f y) ω)
      (Y := fun _ : Unit => Wn g) (fun y => (hVm y).aemeasurable)
      (fun _ => hgm.aemeasurable) fun y _ => ?_
    rw [covariance_const_mul_left, hcovI _ _ (hfL y) hgL, horth, mul_zero]
  have hVmm : Measurable V := measurable_pi_iff.2 hVm
  set φ1 : (Y → ℝ) → ℝ := fun v => F v * Real.exp (θ * ∑ y, β y * v y - θ ^ 2 / 2) with hφ1
  have hφ1m : Measurable φ1 := by
    refine hF.mul (Real.measurable_exp.comp (Measurable.sub_const (Measurable.const_mul ?_ _) _))
    exact Finset.measurable_fun_sum _ fun y _ => (measurable_pi_apply y).const_mul _
  have hφ2m : Measurable fun u : Unit → ℝ => Real.exp (θ * u ()) := by fun_prop
  have hsplit : ∫ ω, F (V ω) * Real.exp (θ * Wn a ω - θ ^ 2 / 2) ∂P =
      (∫ ω, φ1 (V ω) ∂P) * ∫ ω, Real.exp (θ * Wn g ω) ∂P := by
    have h1 : ∫ ω, F (V ω) * Real.exp (θ * Wn a ω - θ ^ 2 / 2) ∂P =
        ∫ ω, φ1 (V ω) * Real.exp (θ * Wn g ω) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hdec] with ω hω
      simp only [hφ1, hω, hV]
      rw [mul_assoc (F _), ← Real.exp_add]
      congr 2
      ring
    rw [h1]
    exact (hind.comp hφ1m hφ2m).integral_fun_mul_eq_mul_integral
      (hφ1m.comp hVmm).aestronglyMeasurable
      (hφ2m.comp (measurable_pi_iff.2 fun _ => hgm)).aestronglyMeasurable
  have hmgf : ∫ ω, Real.exp (θ * Wn g ω) ∂P = Real.exp ((1 - ∑ y, β y ^ 2) * θ ^ 2 / 2) := by
    have hG1 : HasGaussianLaw (Wn g) P := hW.gaussian.hasGaussianLaw_eval ⟨g, hgL⟩
    have hvar : Var[Wn g; P] = 1 - ∑ y, β y ^ 2 := by
      rw [← covariance_self hgm.aemeasurable, hcovI _ _ hgL hgL, hgg]
    have h0 : 0 ≤ 1 - ∑ y, β y ^ 2 := hvar ▸ variance_nonneg _ _
    have hl : P.map (Wn g) = gaussianReal 0 (1 - ∑ y, β y ^ 2).toNNReal := by
      rw [hG1.map_eq_gaussianReal, hW.centred _ hgL, hvar]
    have := mgf_gaussianReal (⟨hgm.aemeasurable, hl⟩ : HasLaw (Wn g) _ P) θ
    rw [mgf] at this
    rw [this, Real.coe_toNNReal _ h0, zero_mul, zero_add]
  rw [hsplit, hmgf, ← integral_mul_const]
  have h2 : ∫ ω, φ1 (V ω) * Real.exp ((1 - ∑ y, β y ^ 2) * θ ^ 2 / 2) ∂P =
      ∫ ω, (fun v => F v * ∏ y, Real.exp (θ * β y * v y - (θ * β y) ^ 2 / 2)) (V ω) ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [hφ1]
    rw [mul_assoc, ← Real.exp_add, ← Real.exp_sum]
    congr 2
    rw [Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_div]
    have e1 : ∑ y, (θ * β y) ^ 2 = θ ^ 2 * ∑ y, β y ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    have e2 : ∑ y, θ * (β y * V ω y) = ∑ y, θ * β y * V ω y := by
      simp only [mul_assoc]
    rw [e1, e2]
    ring
  have hm : Measurable fun v : Y → ℝ =>
      F v * ∏ y, Real.exp (θ * β y * v y - (θ * β y) ^ 2 / 2) :=
    hF.mul (Finset.measurable_fun_prod _ fun y _ => by fun_prop)
  rw [h2, ← integral_map hVmm.aemeasurable hm.aestronglyMeasurable, hlaw]
  exact NG09_shift_pi (fun y => θ * β y) F hF

/-! ### The odometer -/

private lemma NG09_odom_succ (σ : Sandpile.Site 4 → ℝ) (n : ℕ) (x : Sandpile.Site 4) :
    Sandpile.odometer σ (n + 1) x =
      max 0 ((σ x - 1) / 8 + LatticeProb.walkOp (Sandpile.odometer σ n) x) := by
  show max 0 ((σ x - 1 + LatticeProb.nbrSum (Sandpile.odometer σ n) x) / (2 * ((4 : ℕ) : ℝ))) = _
  unfold LatticeProb.walkOp
  congr 1
  push_cast
  ring

private lemma NG09_walk_mono {u v : Sandpile.Site 4 → ℝ} (h : ∀ y, u y ≤ v y)
    (x : Sandpile.Site 4) : LatticeProb.walkOp u x ≤ LatticeProb.walkOp v x := by
  unfold LatticeProb.walkOp LatticeProb.nbrSum
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => add_le_add (h _) (h _)) (by positivity)

private lemma NG09_walk_add_const (u : Sandpile.Site 4 → ℝ) (c : ℝ) (x : Sandpile.Site 4) :
    LatticeProb.walkOp (fun y => u y + c) x = LatticeProb.walkOp u x + c := by
  unfold LatticeProb.walkOp LatticeProb.nbrSum
  simp only [Fin.sum_univ_four]
  push_cast
  ring

private lemma NG09_walk_mul (u : Sandpile.Site 4 → ℝ) (c : ℝ) (x : Sandpile.Site 4) :
    LatticeProb.walkOp (fun y => c * u y) x = c * LatticeProb.walkOp u x := by
  unfold LatticeProb.walkOp LatticeProb.nbrSum
  simp only [Fin.sum_univ_four]
  ring

private lemma NG09_odom_shift_le (σ τ : Sandpile.Site 4 → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ y, σ y - b ≤ τ y) : ∀ (n : ℕ) (x : Sandpile.Site 4),
    Sandpile.odometer σ n x ≤ Sandpile.odometer τ n x + n * b / 8 := by
  intro n
  induction n with
  | zero => intro x; simp [Sandpile.odometer]
  | succ n ih =>
    intro x
    have h1 := NG09_walk_mono ih x
    rw [NG09_walk_add_const] at h1
    rw [NG09_odom_succ, NG09_odom_succ]
    have h2 := h x
    have h3 := le_max_right 0 ((τ x - 1) / 8 + LatticeProb.walkOp (Sandpile.odometer τ n) x)
    have h4 := le_max_left 0 ((τ x - 1) / 8 + LatticeProb.walkOp (Sandpile.odometer τ n) x)
    have h5 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * b / 8 := by positivity
    refine max_le (by linarith) ?_
    push_cast at h5 ⊢
    linarith

private lemma NG09_odom_mono_field (σ τ : Sandpile.Site 4 → ℝ) (h : ∀ y, σ y ≤ τ y)
    (n : ℕ) (x : Sandpile.Site 4) :
    Sandpile.odometer σ n x ≤ Sandpile.odometer τ n x := by
  have := NG09_odom_shift_le σ τ 0 le_rfl (fun y => by simpa using h y) n x
  simpa using this

private lemma NG09_odom_hom (σ : Sandpile.Site 4 → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    ∀ (n : ℕ) (x : Sandpile.Site 4),
    Sandpile.odometer (fun y => 1 + c * (σ y - 1)) n x = c * Sandpile.odometer σ n x := by
  intro n
  induction n with
  | zero => intro x; simp [Sandpile.odometer]
  | succ n ih =>
    intro x
    have h1 : Sandpile.odometer (fun y => 1 + c * (σ y - 1)) n =
        fun y => c * Sandpile.odometer σ n y := funext ih
    rw [NG09_odom_succ, NG09_odom_succ, h1, NG09_walk_mul, mul_max_of_nonneg _ _ hc, mul_zero]
    congr 1
    ring

private lemma NG09_odom_local : ∀ (n : ℕ) (x : Sandpile.Site 4) (σ τ : Sandpile.Site 4 → ℝ),
    (∀ y, Sandpile.boxDist x y ≤ n → σ y = τ y) →
    Sandpile.odometer σ n x = Sandpile.odometer τ n x := by
  intro n
  induction n with
  | zero => intro x σ τ _; rfl
  | succ n ih =>
    intro x σ τ h
    rw [NG09_odom_succ, NG09_odom_succ, h x (by rw [Sandpile.boxDist_self]; omega)]
    have hstep : ∀ x' : Sandpile.Site 4, (∀ j, (x j - x' j).natAbs ≤ 1) →
        Sandpile.odometer σ n x' = Sandpile.odometer τ n x' := by
      intro x' hx'
      refine ih x' σ τ fun y hy => h y (Finset.sup_le fun j _ => ?_)
      have h1 : (x' j - y j).natAbs ≤ Sandpile.boxDist x' y :=
        Finset.le_sup (f := fun j => (x' j - y j).natAbs) (Finset.mem_univ j)
      have := hx' j
      omega
    unfold LatticeProb.walkOp LatticeProb.nbrSum
    have h1 : ∀ i : Fin 4, Sandpile.odometer σ n (x + LatticeProb.unit i) =
        Sandpile.odometer τ n (x + LatticeProb.unit i) := fun i => hstep _ fun j => by
      by_cases hij : j = i <;> simp [LatticeProb.unit, hij]
    have h2 : ∀ i : Fin 4, Sandpile.odometer σ n (x - LatticeProb.unit i) =
        Sandpile.odometer τ n (x - LatticeProb.unit i) := fun i => hstep _ fun j => by
      by_cases hij : j = i <;> simp [LatticeProb.unit, hij]
    simp only [h1, h2]

/-! ### The walk -/

private noncomputable def NG09_P (i : ℕ) (u : Sandpile.Site 4 → ℝ) (x : Sandpile.Site 4) : ℝ :=
  ∑' z, Sandpile.heatKernel 4 i x z * u z

private lemma NG09_P_zero (u : Sandpile.Site 4 → ℝ) (x : Sandpile.Site 4) :
    NG09_P 0 u x = u x := by
  unfold NG09_P
  rw [tsum_eq_single x]
  · have : Sandpile.heatKernel 4 0 x x = 1 := by
      show (if x = x then (1 : ℝ) else 0) = 1
      simp
    rw [this, one_mul]
  · intro z hz
    have : Sandpile.heatKernel 4 0 x z = 0 := by
      show (if x = z then (1 : ℝ) else 0) = 0
      exact ite_eq_right (Ne.symm hz)
    rw [this, zero_mul]

private lemma NG09_heat_succ (i : ℕ) (x z : Sandpile.Site 4) :
    Sandpile.heatKernel 4 (i + 1) x z =
      (∑ j : Fin 4, (Sandpile.heatKernel 4 i (x + LatticeProb.unit j) z
        + Sandpile.heatKernel 4 i (x - LatticeProb.unit j) z)) / 8 := by
  have h : Sandpile.heatKernel 4 (i + 1) x z =
      (∑ j : Fin 4, (Sandpile.heatKernel 4 i (x + LatticeProb.unit j) z
        + Sandpile.heatKernel 4 i (x - LatticeProb.unit j) z)) / (2 * ((4 : ℕ) : ℝ)) := rfl
  rw [h]
  norm_num

private lemma NG09_P_succ (i : ℕ) (u : Sandpile.Site 4 → ℝ) (x : Sandpile.Site 4) :
    NG09_P (i + 1) u x = LatticeProb.walkOp (NG09_P i u) x := by
  have hs : ∀ y : Sandpile.Site 4, Summable fun z => Sandpile.heatKernel 4 i y z * u z :=
    fun y => Sandpile.summable_heatKernel_mul i y u
  unfold LatticeProb.walkOp LatticeProb.nbrSum NG09_P
  have h1 : ∀ z, Sandpile.heatKernel 4 (i + 1) x z * u z =
      (∑ j : Fin 4, (Sandpile.heatKernel 4 i (x + LatticeProb.unit j) z * u z
        + Sandpile.heatKernel 4 i (x - LatticeProb.unit j) z * u z)) / 8 := by
    intro z
    rw [NG09_heat_succ, div_mul_eq_mul_div, Finset.sum_mul]
    simp only [add_mul]
  have h2 : ∀ j : Fin 4, Summable fun z =>
      Sandpile.heatKernel 4 i (x + LatticeProb.unit j) z * u z
        + Sandpile.heatKernel 4 i (x - LatticeProb.unit j) z * u z :=
    fun j => (hs _).add (hs _)
  rw [tsum_congr h1, tsum_div_const, Summable.tsum_finsetSum fun j _ => h2 j]
  have h3 : (2 : ℝ) * ((4 : ℕ) : ℝ) = 8 := by norm_num
  rw [h3]
  congr 1
  exact Finset.sum_congr rfl fun j _ => Summable.tsum_add (hs _) (hs _)

private lemma NG09_P_add (i : ℕ) (u v : Sandpile.Site 4 → ℝ) (x : Sandpile.Site 4) :
    NG09_P i (fun y => u y + v y) x = NG09_P i u x + NG09_P i v x := by
  unfold NG09_P
  rw [← Summable.tsum_add (Sandpile.summable_heatKernel_mul i x u)
    (Sandpile.summable_heatKernel_mul i x v)]
  exact tsum_congr fun z => mul_add _ _ _

private lemma NG09_P_box (i : ℕ) (u : Sandpile.Site 4 → ℝ) (x : Sandpile.Site 4) :
    NG09_P i u x = ∑ z ∈ Sandpile.boxFinset x i, Sandpile.heatKernel 4 i x z * u z :=
  Sandpile.tsum_heatKernel_mul_eq_sum i x u

private lemma NG09_P_mono (i : ℕ) (u v : Sandpile.Site 4 → ℝ) (h : ∀ y, u y ≤ v y)
    (x : Sandpile.Site 4) : NG09_P i u x ≤ NG09_P i v x := by
  rw [NG09_P_box, NG09_P_box]
  exact Finset.sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_left (h z) (Sandpile.heatKernel_nonneg i x z)

/-- `u_{l+m}` dominates the walked scenery up to the time `l` plus the walked `u_m`. -/
private lemma NG09_odom_walk (σ : Sandpile.Site 4 → ℝ) (m : ℕ) : ∀ (l : ℕ)
    (x : Sandpile.Site 4),
    (∑ i ∈ Finset.range l, NG09_P i (fun y => (σ y - 1) / 8) x)
      + NG09_P l (Sandpile.odometer σ m) x ≤ Sandpile.odometer σ (l + m) x := by
  intro l
  induction l with
  | zero => intro x; simp [NG09_P_zero]
  | succ l ih =>
    intro x
    have h1 := NG09_walk_mono ih x
    have h2 : LatticeProb.walkOp (fun x => (∑ i ∈ Finset.range l,
          NG09_P i (fun y => (σ y - 1) / 8) x) + NG09_P l (Sandpile.odometer σ m) x) x =
        (∑ i ∈ Finset.range l, NG09_P (i + 1) (fun y => (σ y - 1) / 8) x)
          + NG09_P (l + 1) (Sandpile.odometer σ m) x := by
      simp only [NG09_P_succ]
      unfold LatticeProb.walkOp LatticeProb.nbrSum
      rw [← Finset.sum_div, ← add_div]
      congr 1
      simp only [Fin.sum_univ_four, Finset.sum_add_distrib]
      ring
    rw [h2] at h1
    have h3 : l + 1 + m = (l + m) + 1 := by omega
    rw [h3, NG09_odom_succ, Finset.sum_range_succ', NG09_P_zero]
    refine le_trans ?_ (le_max_right _ _)
    linarith

/-! ### Positivity of the heat kernel -/

private lemma NG09_l1_step (x y : Sandpile.Site 4) (j : Fin 4) (e : ℤ) :
    (∑ i, ((x + Pi.single j e : Sandpile.Site 4) i - y i).natAbs) + (x j - y j).natAbs =
      (∑ i, (x i - y i).natAbs) + (x j + e - y j).natAbs := by
  have h1 := Finset.add_sum_erase Finset.univ
    (fun i => ((x + Pi.single j e : Sandpile.Site 4) i - y i).natAbs) (Finset.mem_univ j)
  have h2 := Finset.add_sum_erase Finset.univ (fun i => (x i - y i).natAbs) (Finset.mem_univ j)
  have h3 : ∑ i ∈ Finset.univ.erase j, ((x + Pi.single j e : Sandpile.Site 4) i - y i).natAbs =
      ∑ i ∈ Finset.univ.erase j, (x i - y i).natAbs := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [Finset.ne_of_mem_erase hi]
  have h4 : ((x + Pi.single j e : Sandpile.Site 4) j - y j) = x j + e - y j := by simp
  rw [h3, h4] at h1
  omega

private lemma NG09_heat_pos : ∀ (k : ℕ) (x y : Sandpile.Site 4),
    (∑ i, (x i - y i).natAbs) ≤ k → Even (k - ∑ i, (x i - y i).natAbs) →
    0 < Sandpile.heatKernel 4 k x y := by
  intro k
  induction k with
  | zero =>
    intro x y h _
    have hxy : x = y := by
      funext i
      have h0 : ∑ i, (x i - y i).natAbs = 0 := Nat.le_zero.1 h
      have := (Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_univ i)
      omega
    show 0 < (if x = y then (1 : ℝ) else 0)
    simp [hxy]
  | succ k ih =>
    intro x y h hev
    have key : ∃ (j : Fin 4), (∃ x' : Sandpile.Site 4,
        (x' = x + LatticeProb.unit j ∨ x' = x - LatticeProb.unit j) ∧
        (∑ i, (x' i - y i).natAbs) ≤ k ∧ Even (k - ∑ i, (x' i - y i).natAbs)) := by
      rw [Nat.even_iff] at hev
      have hplus : ∀ j : Fin 4, x + LatticeProb.unit j = x + Pi.single j 1 := fun j => rfl
      have hminus : ∀ j : Fin 4, x - LatticeProb.unit j = x + Pi.single j (-1) := by
        intro j
        rw [LatticeProb.unit, Pi.single_neg, sub_eq_add_neg]
      by_cases h0 : ∑ i, (x i - y i).natAbs = 0
      · have hj : (x 0 - y 0).natAbs = 0 := Finset.sum_eq_zero_iff.1 h0 0 (Finset.mem_univ _)
        refine ⟨0, x + LatticeProb.unit 0, Or.inl rfl, ?_⟩
        have := NG09_l1_step x y 0 1
        rw [hplus, Nat.even_iff]
        omega
      · obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
        by_cases hlt : x j < y j
        · refine ⟨j, x + LatticeProb.unit j, Or.inl rfl, ?_⟩
          have := NG09_l1_step x y j 1
          rw [hplus, Nat.even_iff]
          omega
        · refine ⟨j, x - LatticeProb.unit j, Or.inr rfl, ?_⟩
          have := NG09_l1_step x y j (-1)
          rw [hminus, Nat.even_iff]
          omega
    obtain ⟨j, x', hx', hle, hev'⟩ := key
    have hpos := ih x' y hle hev'
    rw [NG09_heat_succ]
    refine div_pos (lt_of_lt_of_le hpos ?_) (by norm_num)
    have hnn : ∀ i : Fin 4, 0 ≤ Sandpile.heatKernel 4 k (x + LatticeProb.unit i) y
        + Sandpile.heatKernel 4 k (x - LatticeProb.unit i) y := fun i =>
      add_nonneg (Sandpile.heatKernel_nonneg _ _ _)
        (Sandpile.heatKernel_nonneg _ _ _)
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ j))
    rcases hx' with rfl | rfl
    · exact le_add_of_nonneg_right (Sandpile.heatKernel_nonneg _ _ _)
    · exact le_add_of_nonneg_left (Sandpile.heatKernel_nonneg _ _ _)

/-- The near-diagonal lower bound, two consecutive times together. -/
private lemma NG09_heat_lower (T K : ℝ) (hT : 0 < T) (hK : 0 < K) :
    ∃ k0 : ℝ, 0 < k0 ∧ ∀ᶠ N : ℝ in atTop, ∀ (i : ℕ) (x y : Sandpile.Site 4),
      T / 16 * N ^ 2 ≤ (i : ℝ) → (i : ℝ) ≤ T * N ^ 2 →
      (∀ j, |((x j : ℝ)) - (y j : ℝ)| ≤ K * N) →
      k0 / N ^ 4 ≤ Sandpile.heatKernel 4 i x y + Sandpile.heatKernel 4 (i + 1) x y := by
  set h0 : ℝ := (4 * Real.pi * (2 * T) / (2 * (4 : ℕ))) ^ (-((4 : ℕ) : ℝ) / 2)
    * Real.exp (-(((4 : ℕ) : ℝ) * (4 * K ^ 2) / (2 * (T / 16)))) with hh0
  have h0pos : 0 < h0 := by
    have : 0 < 4 * Real.pi * (2 * T) / (2 * ((4 : ℕ) : ℝ)) := by
      have := Real.pi_pos
      positivity
    exact mul_pos (Real.rpow_pos_of_pos this _) (Real.exp_pos _)
  obtain ⟨R0, _, hR⟩ := Sandpile.External.localCLT 4 (by norm_num) (T / 16) (2 * T) (2 * K)
    (by positivity) (by linarith) h0 h0pos
  refine ⟨h0, h0pos, ?_⟩
  filter_upwards [eventually_ge_atTop R0, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (64 * K / T), eventually_ge_atTop (1 / T)] with N hN0 hN1 hNK hNT
  intro i x y hi1 hi2 hxy
  have hN : 0 < N := by linarith
  have hKT : 64 * K ≤ N * T := (div_le_iff₀ hT).1 hNK
  have hTN : 1 ≤ T * N ^ 2 := by
    have h1 : 1 ≤ N * T := (div_le_iff₀ hT).1 hNT
    nlinarith
  set L := ∑ j, (x j - y j).natAbs with hL
  have hLN : (L : ℝ) ≤ 4 * (K * N) := by
    rw [hL, Nat.cast_sum]
    have : ∀ j : Fin 4, (((x j - y j).natAbs : ℕ) : ℝ) ≤ K * N := by
      intro j
      rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
      exact hxy j
    refine le_trans (Finset.sum_le_sum fun j _ => this j) ?_
    simp
  have hLi : L ≤ i := by
    have : (L : ℝ) ≤ i := by
      refine le_trans hLN (le_trans ?_ hi1)
      nlinarith
    exact_mod_cast this
  have key : ∀ ℓ : ℕ, i ≤ ℓ → ℓ ≤ i + 1 → Even (ℓ - L) →
      h0 / N ^ 4 ≤ Sandpile.heatKernel 4 ℓ x y := by
    intro ℓ hℓ1 hℓ2 hev
    have hpos := NG09_heat_pos ℓ x y (le_trans hLi hℓ1) hev
    have hℓr : (i : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
    have hℓr2 : (ℓ : ℝ) ≤ i + 1 := by exact_mod_cast hℓ2
    have ht1 : T / 16 * N ^ 2 ≤ ℓ := le_trans hi1 hℓr
    have ht2 : (ℓ : ℝ) ≤ 2 * T * N ^ 2 := by linarith
    have hdist : Sandpile.External.Lclt.latticeDist x y ≤ 2 * K * N := by
      unfold Sandpile.External.Lclt.latticeDist
      rw [Real.sqrt_le_left (by positivity)]
      have : ∀ j : Fin 4, (((x j - y j : ℤ)) : ℝ) ^ 2 ≤ (K * N) ^ 2 := by
        intro j
        rw [Int.cast_sub]
        exact sq_le_sq' (abs_le.1 (hxy j)).1 (abs_le.1 (hxy j)).2
      refine le_trans (Finset.sum_le_sum fun j _ => this j) (le_of_eq ?_)
      simp
      ring
    have h := hR N hN0 ℓ x y ht1 ht2 hdist hpos
    set H := Sandpile.Continuum.heatKernelBM 4 ((ℓ : ℝ) / N ^ 2)
      (Sandpile.External.Lclt.scaledSite N x) (Sandpile.External.Lclt.scaledSite N y) with hH
    have hHge : h0 ≤ H := by
      have hs1 : T / 16 ≤ (ℓ : ℝ) / N ^ 2 := (le_div_iff₀ (by positivity)).2 ht1
      have hs2 : (ℓ : ℝ) / N ^ 2 ≤ 2 * T := (div_le_iff₀ (by positivity)).2 ht2
      have hs0 : 0 < (ℓ : ℝ) / N ^ 2 := lt_of_lt_of_le (by positivity) hs1
      have hn : ‖Sandpile.External.Lclt.scaledSite N x
          - Sandpile.External.Lclt.scaledSite N y‖ ^ 2 ≤ 4 * K ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have : ∀ j : Fin 4, ((Sandpile.External.Lclt.scaledSite N x
            - Sandpile.External.Lclt.scaledSite N y) j) ^ 2 ≤ K ^ 2 := by
          intro j
          have e : (Sandpile.External.Lclt.scaledSite N x
              - Sandpile.External.Lclt.scaledSite N y) j = ((x j : ℝ) - (y j : ℝ)) / N := by
            simp [Sandpile.External.Lclt.scaledSite, sub_div]
          rw [e, div_pow, div_le_iff₀ (by positivity), ← mul_pow]
          exact sq_le_sq' (abs_le.1 (hxy j)).1 (abs_le.1 (hxy j)).2
        refine le_trans (Finset.sum_le_sum fun j _ => this j) (le_of_eq ?_)
        simp
      rw [hH, hh0]
      unfold Sandpile.Continuum.heatKernelBM
      have hbase : 0 < 4 * Real.pi * ((ℓ : ℝ) / N ^ 2) / (2 * ((4 : ℕ) : ℝ)) := by
        have := Real.pi_pos
        positivity
      refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (Real.rpow_nonneg hbase.le _)
      · refine Real.rpow_le_rpow_of_nonpos hbase ?_ (by norm_num)
        have := Real.pi_pos
        gcongr
      · rw [Real.exp_le_exp, neg_mul, neg_div, neg_le_neg_iff]
        gcongr
    have h1 := (abs_le.1 (show |Sandpile.heatKernel 4 ℓ x y - 2 / N ^ 4 * H| ≤ h0 / N ^ 4 by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact h)).1
    have h2 : 2 * (h0 / N ^ 4) ≤ 2 / N ^ 4 * H := by
      rw [div_mul_eq_mul_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  rcases Nat.even_or_odd (i - L) with hev | hodd
  · exact le_trans (key i le_rfl (by omega) hev)
      (le_add_of_nonneg_right (Sandpile.heatKernel_nonneg _ _ _))
  · have hev : Even (i + 1 - L) := by
      rw [Nat.even_iff]
      rw [Nat.odd_iff] at hodd
      omega
    exact le_trans (key (i + 1) (by omega) le_rfl hev)
      (le_add_of_nonneg_left (Sandpile.heatKernel_nonneg _ _ _))

/-- The Green kernel up to the time `TN²/2` is at least `c/N²` near the diagonal. -/
private lemma NG09_green_lower (T K : ℝ) (hT : 0 < T) (hK : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℝ in atTop, ∀ (x y : Sandpile.Site 4),
      (∀ j, |((x j : ℝ)) - (y j : ℝ)| ≤ K * N) →
      c / N ^ 2 ≤ ∑ i ∈ Finset.range ⌊T / 2 * N ^ 2⌋₊, Sandpile.heatKernel 4 i x y := by
  obtain ⟨k0, hk0, h⟩ := NG09_heat_lower T K hT hK
  refine ⟨k0 * T / 32, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (16 / T)] with N hN hN1 hNT
  intro x y hxy
  have hN0 : 0 < N := by linarith
  have hTN : 16 ≤ T * N ^ 2 := by
    have h1 : 16 ≤ N * T := (div_le_iff₀ hT).1 hNT
    nlinarith
  set l := ⌊T / 2 * N ^ 2⌋₊ with hl
  have hl1 : (l : ℝ) ≤ T / 2 * N ^ 2 := Nat.floor_le (by positivity)
  have hl2 : T / 2 * N ^ 2 < l + 1 := Nat.lt_floor_add_one _
  have hl4 : 4 ≤ l := by
    refine Nat.le_floor ?_
    push_cast
    linarith
  set p : ℕ → ℝ := fun i => Sandpile.heatKernel 4 i x y with hp
  have hpnn : ∀ i, 0 ≤ p i := fun i => Sandpile.heatKernel_nonneg _ _ _
  set I := Finset.Ico (l / 2) (l - 1) with hI
  have h1 : (I.card : ℝ) * (k0 / N ^ 4) ≤ ∑ i ∈ I, (p i + p (i + 1)) := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun i hi => ?_
    rw [hI, Finset.mem_Ico] at hi
    refine hN i x y ?_ ?_ hxy
    · have h2 : l ≤ 2 * i + 1 := by omega
      have h3 : (l : ℝ) ≤ 2 * i + 1 := by exact_mod_cast h2
      linarith
    · have h2 : (i : ℝ) ≤ l := by exact_mod_cast (show i ≤ l by omega)
      have h3 : 0 ≤ T * N ^ 2 := by linarith
      linarith
  have h2 : ∑ i ∈ I, p i ≤ ∑ i ∈ Finset.range l, p i := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => hpnn i
    rw [hI, Finset.mem_Ico] at hi
    rw [Finset.mem_range]
    omega
  have h3 : ∑ i ∈ I, p (i + 1) ≤ ∑ i ∈ Finset.range l, p i := by
    rw [hI, Finset.sum_Ico_add' p]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => hpnn i
    rw [Finset.mem_Ico] at hi
    rw [Finset.mem_range]
    omega
  have h4 : (l : ℝ) / 4 ≤ I.card := by
    have h5 : l ≤ 4 * I.card := by
      rw [hI, Nat.card_Ico]
      omega
    have h6 : (l : ℝ) ≤ 4 * I.card := by exact_mod_cast h5
    linarith
  have h5 : T * N ^ 2 / 4 ≤ l := by linarith
  have h6 : T * N ^ 2 / 16 * (k0 / N ^ 4) ≤ (I.card : ℝ) * (k0 / N ^ 4) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h7 : k0 * T / 32 / N ^ 2 = (T * N ^ 2 / 16 * (k0 / N ^ 4)) / 2 := by
    field_simp
    ring
  rw [Finset.sum_add_distrib] at h1
  rw [h7]
  linarith

/-! ### The law of the masses -/

/-- The masses on `Y` made from the noise values, with mass one elsewhere. -/
private def NG09_S (Y : Finset (Sandpile.Site 4)) (c : ℝ) (v : Y → ℝ) : Sandpile.Site 4 → ℝ :=
  fun z => if h : z ∈ Y then 1 + c * v ⟨z, h⟩ else 1

private lemma NG09_S_meas (Y : Finset (Sandpile.Site 4)) (c : ℝ) : Measurable (NG09_S Y c) := by
  refine measurable_pi_iff.2 fun z => ?_
  unfold NG09_S
  by_cases h : z ∈ Y
  · simp only [dite_eq_left h]
    exact ((measurable_pi_apply _).const_mul _).const_add _
  · simp only [dite_eq_right h]
    exact measurable_const

private lemma NG09_mem_box (x y : Sandpile.Site 4) (m n : ℕ)
    (hx : x ∈ Sandpile.boxFinset 0 m) (hxy : Sandpile.boxDist x y ≤ n) :
    y ∈ Sandpile.boxFinset 0 (m + n) := by
  refine Sandpile.mem_boxFinset (Finset.sup_le fun j _ => ?_)
  have h1 : (x j - y j).natAbs ≤ n :=
    le_trans (Finset.le_sup (f := fun j => (x j - y j).natAbs) (Finset.mem_univ j)) hxy
  have h2 := Fintype.mem_piFinset.1 hx j
  rw [Finset.mem_Icc] at h2
  simp only [Pi.zero_apply] at h2 ⊢
  omega

private lemma NG09_law (ν : ℝ) (hν : 0 < ν) (Y : Finset (Sandpile.Site 4)) :
    (massesLaw ν).map (fun σ (y : Y) => (σ y.1 - 1) / (8 * ν)) =
      Measure.pi fun _ : Y => gaussianReal 0 1 := by
  set μ1 : Measure ℝ := (gaussianReal 0 (ν ^ 2).toNNReal).map
    (fun z => 1 + 2 * ((4 : ℕ) : ℝ) * z) with hμ1
  have : IsProbabilityMeasure μ1 :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have h0 : massesLaw ν = Measure.infinitePi fun _ : Sandpile.Site 4 => μ1 := rfl
  have h1 : μ1.map (fun w => (w - 1) / (8 * ν)) = gaussianReal 0 1 := by
    rw [hμ1, Measure.map_map (by fun_prop) (by fun_prop)]
    have e : (fun w => (w - 1) / (8 * ν)) ∘ (fun z => 1 + 2 * ((4 : ℕ) : ℝ) * z) =
        fun z => ν⁻¹ * z := by
      funext z
      simp only [Function.comp]
      push_cast
      field_simp
      ring
    rw [e, gaussianReal_map_const_mul, mul_zero]
    congr 1
    refine NNReal.eq ?_
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, Real.coe_toNNReal _ (sq_nonneg ν)]
    field_simp
  have h2 : (fun (σ : Sandpile.Site 4 → ℝ) (y : Y) => (σ y.1 - 1) / (8 * ν)) =
      (fun (w : Y → ℝ) y => (w y - 1) / (8 * ν)) ∘ Y.restrict := rfl
  have : ∀ _ : Y, SigmaFinite (μ1.map (fun w => (w - 1) / (8 * ν))) := fun _ => by
    rw [h1]; infer_instance
  have hg : Measurable fun (w : Y → ℝ) y => (w y - 1) / (8 * ν) :=
    measurable_pi_iff.2 fun y => by fun_prop
  rw [h2]
  refine (Measure.map_map hg (Finset.measurable_restrict Y)).symm.trans ?_
  rw [h0, Measure.infinitePi_map_restrict,
    Measure.pi_map_pi (f := fun _ w => (w - 1) / (8 * ν)) fun _ => by fun_prop]
  simp only [h1]

private lemma NG09_hpos (ν : ℝ) :
    Integrable (fun z => max z 0) (gaussianReal 0 (ν ^ 2).toNNReal) :=
  ((memLp_id_gaussianReal 1).integrable le_rfl).pos_part

private lemma NG09_odom_int (ν : ℝ) (n : ℕ) (x : Sandpile.Site 4) :
    Integrable (fun σ => Sandpile.odometer σ n x) (massesLaw ν) :=
  Sandpile.Support.integrable_odometer _ (NG09_hpos ν) (by norm_num) _ _

private lemma NG09_odom_mean (ν : ℝ) (n : ℕ) (x : Sandpile.Site 4) :
    ∫ σ, Sandpile.odometer σ n x ∂massesLaw ν = Sandpile.meanOdometer (massesLaw ν) n :=
  Sandpile.Support.integral_odometer_eq _ (by norm_num) _ _

private lemma NG09_mean_mono (ν : ℝ) {m n : ℕ} (h : m ≤ n) :
    Sandpile.meanOdometer (massesLaw ν) m ≤ Sandpile.meanOdometer (massesLaw ν) n := by
  rw [← NG09_odom_mean ν m 0, ← NG09_odom_mean ν n 0]
  exact integral_mono (NG09_odom_int ν m 0) (NG09_odom_int ν n 0) fun σ =>
    Sandpile.odometer_mono σ 0 h

/-- The mean odometer is homogeneous in the strength of the noise. -/
private lemma NG09_mean_hom (n : ℕ) : ∃ M : ℝ, ∀ ν : ℝ, 0 < ν →
    Sandpile.meanOdometer (massesLaw ν) n = ν * M := by
  set Y := Sandpile.boxFinset (0 : Sandpile.Site 4) n with hY
  refine ⟨∫ v, Sandpile.odometer (NG09_S Y 8 v) n 0
    ∂(Measure.pi fun _ : Y => gaussianReal 0 1), fun ν hν => ?_⟩
  have hm : Measurable fun v => Sandpile.odometer (NG09_S Y 8 v) n (0 : Sandpile.Site 4) :=
    (Sandpile.measurable_odometer n 0).comp (NG09_S_meas Y 8)
  have hr : Measurable fun (σ : Sandpile.Site 4 → ℝ) (y : Y) => (σ y.1 - 1) / (8 * ν) :=
    measurable_pi_iff.2 fun y => by fun_prop
  rw [← integral_const_mul, ← NG09_law ν hν Y,
    integral_map hr.aemeasurable (hm.const_mul ν).aestronglyMeasurable, ← NG09_odom_mean ν n 0]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only
  rw [← NG09_odom_hom _ ν hν.le]
  refine NG09_odom_local n 0 _ _ fun y hy => ?_
  have hyY : y ∈ Y := Sandpile.mem_boxFinset hy
  simp only [NG09_S, dite_eq_left hyY]
  field_simp
  ring

private lemma NG09_mean_site (ν : ℝ) (z : Sandpile.Site 4) :
    Integrable (fun σ : Sandpile.Site 4 → ℝ => (σ z - 1) / 8) (massesLaw ν) ∧
      ∫ σ, (σ z - 1) / 8 ∂massesLaw ν = 0 := by
  set μ1 : Measure ℝ := (gaussianReal 0 (ν ^ 2).toNNReal).map
    (fun z => 1 + 2 * ((4 : ℕ) : ℝ) * z) with hμ1
  have : IsProbabilityMeasure μ1 :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have h0 : massesLaw ν = Measure.infinitePi fun _ : Sandpile.Site 4 => μ1 := rfl
  have he : (massesLaw ν).map (fun σ => σ z) = μ1 := by
    rw [h0]
    exact Measure.infinitePi_map_eval _ z
  have hm : Measurable fun w : ℝ => (w - 1) / 8 := by fun_prop
  have hcomp : (fun w : ℝ => (w - 1) / 8) ∘ (fun z => 1 + 2 * ((4 : ℕ) : ℝ) * z) = id := by
    funext t
    simp only [Function.comp, id]
    push_cast
    ring
  have hi : Integrable (fun w : ℝ => (w - 1) / 8) μ1 := by
    rw [hμ1, integrable_map_measure hm.aestronglyMeasurable (by fun_prop), hcomp]
    exact (memLp_id_gaussianReal 1).integrable le_rfl
  have hv : ∫ w, (w - 1) / 8 ∂μ1 = 0 := by
    rw [hμ1, integral_map (by fun_prop) hm.aestronglyMeasurable]
    have : ∀ t : ℝ, (1 + 2 * ((4 : ℕ) : ℝ) * t - 1) / 8 = t := fun t => by
      push_cast; ring
    simp only [this]
    exact integral_id_gaussianReal
  have hz : AEMeasurable (fun σ : Sandpile.Site 4 → ℝ => σ z) (massesLaw ν) :=
    (measurable_pi_apply z).aemeasurable
  refine ⟨?_, ?_⟩
  · have := (integrable_map_measure (f := fun σ : Sandpile.Site 4 → ℝ => σ z)
      (g := fun w => (w - 1) / 8) hm.aestronglyMeasurable hz).1 (he ▸ hi)
    exact this
  · rw [← hv, ← he, integral_map hz hm.aestronglyMeasurable]

/-! ### Cells met by a test function -/

private lemma NG09_hit (f : E4 → ℝ) (K : ℝ) (hK : ∀ w, f w ≠ 0 → ‖w‖ ≤ K) (N : ℝ)
    (hN : 1 ≤ N) (w : E4) (hw : f w ≠ 0) :
    (fun i => ⌊N * w i⌋) ∈ Sandpile.boxFinset (0 : Sandpile.Site 4) ⌈(K + 1) * N⌉₊ := by
  refine Fintype.mem_piFinset.2 fun i => ?_
  have h1 : |w i| ≤ K := by
    have := PiLp.norm_apply_le w i
    rw [Real.norm_eq_abs] at this
    exact le_trans this (hK w hw)
  have h2 : (K + 1) * N ≤ (⌈(K + 1) * N⌉₊ : ℝ) := Nat.le_ceil _
  have h3 : |N * w i| ≤ N * K := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ N)]
    exact mul_le_mul_of_nonneg_left h1 (by linarith)
  have h4 := abs_le.1 h3
  have h5 := Int.floor_le (N * w i)
  have h6 := Int.lt_floor_add_one (N * w i)
  rw [Finset.mem_Icc]
  simp only [Pi.zero_apply, zero_sub, zero_add]
  constructor
  · have : (-(⌈(K + 1) * N⌉₊ : ℤ) : ℝ) ≤ (⌊N * w i⌋ : ℝ) := by
      push_cast
      nlinarith [h4.1]
    exact_mod_cast this
  · have : (⌊N * w i⌋ : ℝ) ≤ ((⌈(K + 1) * N⌉₊ : ℤ) : ℝ) := by
      push_cast
      nlinarith [h4.2]
    exact_mod_cast this

private lemma NG09_sum_cells (f : E4 → ℝ) (hf : Integrable f) (N : ℝ)
    (s : Finset (Sandpile.Site 4)) (hs : ∀ w, f w ≠ 0 → (fun i => ⌊N * w i⌋) ∈ s) :
    ∑ x ∈ s, ∫ z in cellSet N x, f z = ∫ z, f z := by
  have h := Sandpile.Support.latticePairing_eq_sum N (fun _ => (1 : ℝ)) f hf s hs
  simp only [one_mul] at h
  refine (show ∑ x ∈ s, ∫ z in cellSet N x, f z = ∑ x ∈ s, Sandpile.Support.cellMass N f x from
    rfl).trans (h.symm.trans ?_)
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show (1 : ℝ) * f z = f z
  rw [one_mul]

private lemma NG09_mass_zero (f : E4 → ℝ) (K : ℝ) (hK : ∀ w, f w ≠ 0 → ‖w‖ ≤ K) (N : ℝ)
    (hN : 1 ≤ N) (z : Sandpile.Site 4)
    (hz : z ∉ Sandpile.boxFinset (0 : Sandpile.Site 4) ⌈(K + 1) * N⌉₊) :
    ∫ w in cellSet N z, f w = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
  by_contra h
  refine hz ?_
  have e : (fun i => ⌊N * w i⌋) = z := funext hw
  exact e ▸ NG09_hit f K hK N hN w h

/-! ### The tilted mean -/

/-- The tilted mean of the tested odometer is the mean for the shifted masses. -/
private lemma NG09_identity {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Wn : (E4 → ℝ) → Ω → ℝ) (hW : IsWhiteNoise P Wn)
    (hct : CT02_cellLaw) (ν : ℝ) (hν : 0 < ν) (N : ℝ) (hN : 0 < N) (j mX : ℕ)
    (α : Sandpile.Site 4 → ℝ) (a : E4 → ℝ) (haL : MemLp a 2 volume)
    (ha1 : ∫ x, a x ^ 2 = 1) (θ B : ℝ)
    (hB : ∀ z, |8 * ν * θ * (N ^ 2 * ∫ w in cellSet N z, a w)| ≤ B) :
    ∫ ω, (∑ x ∈ Sandpile.boxFinset (0 : Sandpile.Site 4) mX,
          (Sandpile.odometer (coupledMasses ν N Wn ω) j x
            - Sandpile.meanOdometer (massesLaw ν) j) * α x) *
        Real.exp (θ * Wn a ω - θ ^ 2 / 2) ∂P =
      ∑ x ∈ Sandpile.boxFinset (0 : Sandpile.Site 4) mX,
        ((∫ σ, Sandpile.odometer
              (fun z => σ z + 8 * ν * θ * (N ^ 2 * ∫ w in cellSet N z, a w)) j x ∂massesLaw ν)
            - Sandpile.meanOdometer (massesLaw ν) j) * α x ∧
    ∀ x, Integrable (fun σ => Sandpile.odometer
      (fun z => σ z + 8 * ν * θ * (N ^ 2 * ∫ w in cellSet N z, a w)) j x) (massesLaw ν) := by
  set s : Sandpile.Site 4 → ℝ := fun z => 8 * ν * θ * (N ^ 2 * ∫ w in cellSet N z, a w)
    with hs
  have hsm : Measurable fun (σ : Sandpile.Site 4 → ℝ) z => σ z + s z :=
    measurable_pi_iff.2 fun z => (measurable_pi_apply z).add_const _
  have hint : ∀ x, Integrable (fun σ => Sandpile.odometer (fun z => σ z + s z) j x)
      (massesLaw ν) := by
    intro x
    have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
    refine Integrable.mono' ((NG09_odom_int ν j x).add (integrable_const ((j : ℝ) * B / 8)))
      ((Sandpile.measurable_odometer j x).comp hsm).aestronglyMeasurable
      (Eventually.of_forall fun σ => ?_)
    have h0 : 0 ≤ Sandpile.odometer (fun z => σ z + s z) j x := by
      cases j with
      | zero => simp [Sandpile.odometer]
      | succ n => rw [NG09_odom_succ]; exact le_max_left _ _
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    refine NG09_odom_shift_le _ σ B hB0 (fun z => ?_) j x
    have := (abs_le.1 (hB z)).2
    simp only [hs]
    linarith
  refine ⟨?_, hint⟩
  set Y := Sandpile.boxFinset (0 : Sandpile.Site 4) (mX + j) with hY
  set m := Sandpile.meanOdometer (massesLaw ν) j with hm
  set F : (Y → ℝ) → ℝ := fun v => ∑ x ∈ Sandpile.boxFinset (0 : Sandpile.Site 4) mX,
    (Sandpile.odometer (NG09_S Y (8 * ν) v) j x - m) * α x with hF
  have hFm : Measurable F := Finset.measurable_fun_sum _ fun x _ =>
    (((Sandpile.measurable_odometer j x).comp (NG09_S_meas Y _)).sub_const m).mul_const _
  have hloc : ∀ x ∈ Sandpile.boxFinset (0 : Sandpile.Site 4) mX,
      ∀ (σ τ : Sandpile.Site 4 → ℝ), (∀ y ∈ Y, σ y = τ y) →
      Sandpile.odometer σ j x = Sandpile.odometer τ j x := fun x hx σ τ h =>
    NG09_odom_local j x σ τ fun y hy => h y (NG09_mem_box x y mX j hx hy)
  -- the law of the noise values on `Y`
  have hlaw : P.map (fun ω (y : Y) => N ^ 2 * Wn ((cellSet N y.1).indicator 1) ω) =
      Measure.pi fun _ : Y => gaussianReal 0 1 := by
    obtain ⟨hcm, hcl⟩ := hct Ω P Wn hW ν hν N hN
    have hr : Measurable fun (σ : Sandpile.Site 4 → ℝ) (y : Y) => (σ y.1 - 1) / (8 * ν) :=
      measurable_pi_iff.2 fun y => by fun_prop
    have e : (fun ω (y : Y) => N ^ 2 * Wn ((cellSet N y.1).indicator 1) ω) =
        (fun (σ : Sandpile.Site 4 → ℝ) (y : Y) => (σ y.1 - 1) / (8 * ν)) ∘
          coupledMasses ν N Wn := by
      funext ω y
      simp only [Function.comp, coupledMasses]
      field_simp
      ring
    rw [e, ← Measure.map_map hr hcm, hcl, NG09_law ν hν Y]
  have h1 : ∀ ω, (∑ x ∈ Sandpile.boxFinset (0 : Sandpile.Site 4) mX,
      (Sandpile.odometer (coupledMasses ν N Wn ω) j x - m) * α x) =
      F (fun y => N ^ 2 * Wn ((cellSet N y.1).indicator 1) ω) := by
    intro ω
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hloc x hx (coupledMasses ν N Wn ω) (NG09_S Y (8 * ν)
      (fun y => N ^ 2 * Wn ((cellSet N y.1).indicator 1) ω)) fun y hy => ?_]
    simp only [NG09_S, dite_eq_left hy, coupledMasses]
    ring
  simp only [h1]
  rw [NG09_cm P Wn hW N hN Y a haL ha1 θ F hFm hlaw]
  have hr : Measurable fun (σ : Sandpile.Site 4 → ℝ) (y : Y) => (σ y.1 - 1) / (8 * ν) :=
    measurable_pi_iff.2 fun y => by fun_prop
  have hG : Measurable fun v : Y → ℝ =>
      F (fun y => v y + θ * (N ^ 2 * ∫ z in cellSet N y.1, a z)) :=
    hFm.comp (measurable_pi_iff.2 fun y => (measurable_pi_apply y).add_const _)
  rw [← NG09_law ν hν Y, integral_map hr.aemeasurable hG.aestronglyMeasurable]
  have h2 : ∀ σ : Sandpile.Site 4 → ℝ,
      F (fun y => (σ y.1 - 1) / (8 * ν) + θ * (N ^ 2 * ∫ z in cellSet N y.1, a z)) =
      ∑ x ∈ Sandpile.boxFinset (0 : Sandpile.Site 4) mX,
        (Sandpile.odometer (fun z => σ z + s z) j x - m) * α x := by
    intro σ
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hloc x hx (fun z => σ z + s z) (NG09_S Y (8 * ν)
      (fun y => (σ y.1 - 1) / (8 * ν) + θ * (N ^ 2 * ∫ z in cellSet N y.1, a z)))
      fun y hy => ?_]
    simp only [NG09_S, dite_eq_left hy, hs]
    field_simp
    ring
  simp only [h2]
  have i1 : ∀ x, Integrable (fun σ =>
      (Sandpile.odometer (fun z => σ z + s z) j x - m) * α x) (massesLaw ν) := fun x =>
    ((hint x).sub (integrable_const m)).mul_const _
  rw [integral_finsetSum _ fun x _ => i1 x]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_mul_const, integral_sub (hint x) (integrable_const m), integral_const]
  simp only [probReal_univ, one_smul, hs]

/-! ### The two bounds -/

theorem NG09_shift_holds : NG09_shift := by
  intro h01 h03 _ hct Ω _ P _ Wn hW ν hν T hT φ hφ hφ0 hφpos a ha ha0 ha1 E
  obtain ⟨χ, hχ⟩ := h01
  have hφc : Continuous φ := hφ.1.continuous
  have hac : Continuous a := ha.1.continuous
  have hφi : Integrable φ := hφc.integrable_of_hasCompactSupport hφ.2.1
  have hai : Integrable a := hac.integrable_of_hasCompactSupport ha.2.1
  have haL : MemLp a 2 volume := hac.memLp_of_hasCompactSupport ha.2.1
  obtain ⟨Kφ, hKφ0, hKφ⟩ := hφ.2.1.isCompact.isBounded.exists_pos_norm_le
  obtain ⟨Ka, hKa0, hKa⟩ := ha.2.1.isCompact.isBounded.exists_pos_norm_le
  have hsφ : ∀ w, φ w ≠ 0 → ‖w‖ ≤ Kφ := fun w hw => hKφ w (subset_tsupport φ hw)
  have hsa : ∀ w, a w ≠ 0 → ‖w‖ ≤ Ka := fun w hw => hKa w (subset_tsupport a hw)
  obtain ⟨Ma, hMa⟩ := ha.2.1.exists_bound_of_continuous hac
  set Iφ : ℝ := ∫ x, φ x with hIφ
  set Ia : ℝ := ∫ x, a x with hIa
  have hIapos : 0 < Ia := by
    refine lt_of_le_of_ne (integral_nonneg ha0) fun h => ?_
    have h0 : a =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg ha0 hai).1 h.symm
    have h1 : ∫ x, a x ^ 2 = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h0] with x hx
      simp [hx]
    rw [ha1] at h1
    exact one_ne_zero h1
  have hstar : 0 < nuStar := div_pos Real.pi_pos (Real.sqrt_pos.2 (by norm_num))
  -- the masses of the cells of the mesh
  set α : ℝ → Sandpile.Site 4 → ℝ := fun N x => ∫ w in cellSet N x, φ w with hα
  set mX : ℝ → ℕ := fun N => ⌈(Kφ + 1) * N⌉₊ with hmX
  have hα0 : ∀ N x, 0 ≤ α N x := fun N x => integral_nonneg hφ0
  have hαsum : ∀ N : ℝ, 1 ≤ N →
      ∑ x ∈ Sandpile.boxFinset (0 : Sandpile.Site 4) (mX N), α N x = Iφ := fun N hN =>
    NG09_sum_cells φ hφi N _ fun w hw => NG09_hit φ Kφ hsφ N hN w hw
  have hαle : ∀ N : ℝ, 0 < N → ∀ z, |∫ w in cellSet N z, a w| ≤ Ma * N⁻¹ ^ 4 := by
    intro N hN z
    have hfin : volume (cellSet N z) < ∞ := by
      rw [(cellSet_volume N hN z).2]; exact ENNReal.ofReal_lt_top
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := a) hfin fun x _ => hMa x
    rwa [Real.norm_eq_abs, measureReal_def, (cellSet_volume N hN z).2,
      ENNReal.toReal_ofReal (by positivity)] at this
  have hB : ∀ (θ N : ℝ), 0 < N → ∀ z,
      |8 * ν * θ * (N ^ 2 * ∫ w in cellSet N z, a w)| ≤
        |8 * ν * θ| * (N ^ 2 * (Ma * N⁻¹ ^ 4)) := by
    intro θ N hN z
    rw [abs_mul, abs_mul (N ^ 2), abs_of_nonneg (sq_nonneg N)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hαle N hN z) (sq_nonneg N)) (abs_nonneg _)
  -- the identity
  have hE : ∀ (θ N : ℝ), 1 ≤ N →
      E N θ = ∑ x ∈ Sandpile.boxFinset (0 : Sandpile.Site 4) (mX N),
        ((∫ σ, Sandpile.odometer
              (fun z => σ z + 8 * ν * θ * (N ^ 2 * ∫ w in cellSet N z, a w))
              ⌊T * N ^ 2⌋₊ x ∂massesLaw ν)
            - Sandpile.meanOdometer (massesLaw ν) ⌊T * N ^ 2⌋₊) * α N x ∧
      ∀ x, Integrable (fun σ => Sandpile.odometer
        (fun z => σ z + 8 * ν * θ * (N ^ 2 * ∫ w in cellSet N z, a w)) ⌊T * N ^ 2⌋₊ x)
        (massesLaw ν) := by
    intro θ N hN
    have hN0 : 0 < N := by linarith
    have h := NG09_identity P Wn hW hct ν hν N hN0 ⌊T * N ^ 2⌋₊ (mX N) (α N) a haL ha1 θ _
      (hB θ N hN0)
    refine ⟨?_, h.2⟩
    rw [← h.1]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have e : testedCommon ν T N Wn φ ω =
        ∑ x ∈ Sandpile.boxFinset (0 : Sandpile.Site 4) (mX N),
          (Sandpile.odometer (coupledMasses ν N Wn ω) ⌊T * N ^ 2⌋₊ x
            - Sandpile.meanOdometer (massesLaw ν) ⌊T * N ^ 2⌋₊) * α N x :=
      Sandpile.Support.latticePairing_eq_sum N _ φ hφi _ fun w hw =>
        NG09_hit φ Kφ hsφ N hN w hw
    simp only [e]
  -- the mean odometer at two times
  have hmean : ∀ T' : ℝ, 0 < T' → ∃ C : ℝ, ∀ᶠ N : ℝ in atTop,
      Sandpile.meanOdometer (massesLaw ν) ⌊T * N ^ 2⌋₊
        - Sandpile.meanOdometer (massesLaw ν) ⌊T' * N ^ 2⌋₊ ≤ C := by
    intro T' hT'
    obtain ⟨C1, h1⟩ := h03 χ hχ T 1 hT one_pos
    obtain ⟨C2, h2⟩ := h03 χ hχ T' 1 hT' one_pos
    refine ⟨ν / nuStar * (C1 + C2), ?_⟩
    filter_upwards [h1, h2] with N e1 e2
    have a1 := (abs_le.1 e1.2).2
    have a2 := (abs_le.1 e2.2).1
    have hh : ∀ n : ℕ, Sandpile.meanOdometer (massesLaw ν) n =
        ν / nuStar * Sandpile.meanOdometer (massesLaw nuStar) n := by
      intro n
      obtain ⟨M, hM⟩ := NG09_mean_hom n
      rw [hM ν hν, hM nuStar hstar]
      field_simp
    rw [hh, hh, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hν.le hstar.le)
  constructor
  · -- a positive shift
    obtain ⟨C1, hC1⟩ := hmean (T / 2) (by linarith)
    obtain ⟨c0, hc0, hgreen⟩ := NG09_green_lower T (Kφ + Ka + 4) hT (by linarith)
    refine ⟨C1 * Iφ, c0 * ν * Ia * Iφ, by positivity, fun θ hθ => ?_⟩
    filter_upwards [hC1, hgreen, eventually_ge_atTop (1 : ℝ)] with N hm hg hN
    have hN0 : 0 < N := by linarith
    obtain ⟨heq, hint⟩ := hE θ N hN
    set j := ⌊T * N ^ 2⌋₊ with hj
    set l := ⌊T / 2 * N ^ 2⌋₊ with hl
    have hlj : 2 * l ≤ j := by
      refine Nat.le_floor ?_
      have := Nat.floor_le (show 0 ≤ T / 2 * N ^ 2 by positivity)
      rw [← hl] at this
      push_cast
      linarith
    set t : Sandpile.Site 4 → ℝ := fun z => ν * θ * (N ^ 2 * ∫ w in cellSet N z, a w) with ht
    have ht0 : ∀ z, 0 ≤ t z := fun z => by
      have : 0 ≤ ∫ w in cellSet N z, a w := integral_nonneg ha0
      simp only [ht]; positivity
    set Z := Sandpile.boxFinset (0 : Sandpile.Site 4) ⌈(Ka + 1) * N⌉₊ with hZ
    have htZ : ∀ z ∉ Z, t z = 0 := fun z hz => by
      simp only [ht]
      rw [NG09_mass_zero a Ka hsa N hN z hz, mul_zero, mul_zero]
    have htsum : ∑ z ∈ Z, t z = ν * θ * N ^ 2 * Ia := by
      simp only [ht]
      rw [← Finset.mul_sum, ← Finset.mul_sum,
        NG09_sum_cells a hai N Z fun w hw => NG09_hit a Ka hsa N hN w hw]
      ring
    have hkey : ∀ x ∈ Sandpile.boxFinset (0 : Sandpile.Site 4) (mX N),
        c0 * ν * θ * Ia + Sandpile.meanOdometer (massesLaw ν) (j - l) ≤
          ∫ σ, Sandpile.odometer
            (fun z => σ z + 8 * ν * θ * (N ^ 2 * ∫ w in cellSet N z, a w)) j x ∂massesLaw ν := by
      intro x hx
      have hdist : ∀ z ∈ Z, ∀ i, |((x i : ℝ)) - (z i : ℝ)| ≤ (Kφ + Ka + 4) * N := by
        intro z hz i
        have h1 := Fintype.mem_piFinset.1 hx i
        have h2 := Fintype.mem_piFinset.1 hz i
        rw [Finset.mem_Icc] at h1 h2
        simp only [Pi.zero_apply, zero_sub, zero_add] at h1 h2
        have h3 : |x i - z i| ≤ (mX N : ℤ) + (⌈(Ka + 1) * N⌉₊ : ℤ) := by
          rw [abs_le]; omega
        have h4 : |((x i : ℝ)) - (z i : ℝ)| ≤ (mX N : ℝ) + (⌈(Ka + 1) * N⌉₊ : ℝ) := by
          exact_mod_cast h3
        have h5 : (mX N : ℝ) < (Kφ + 1) * N + 1 := Nat.ceil_lt_add_one (by positivity)
        have h6 : (⌈(Ka + 1) * N⌉₊ : ℝ) < (Ka + 1) * N + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        nlinarith
      have hwalk : c0 * ν * θ * Ia ≤ ∑ i ∈ Finset.range l, NG09_P i t x := by
        have h1 : ∀ i, NG09_P i t x = ∑ z ∈ Z, Sandpile.heatKernel 4 i x z * t z := by
          intro i
          exact tsum_eq_sum fun z hz => by rw [htZ z hz, mul_zero]
        simp only [h1]
        rw [Finset.sum_comm]
        have h2 : ∑ z ∈ Z, c0 / N ^ 2 * t z ≤
            ∑ z ∈ Z, ∑ i ∈ Finset.range l, Sandpile.heatKernel 4 i x z * t z := by
          refine Finset.sum_le_sum fun z hz => ?_
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hg x z (hdist z hz)) (ht0 z)
        refine le_trans (le_of_eq ?_) h2
        rw [← Finset.mul_sum, htsum]
        field_simp
      have hpt : ∀ σ : Sandpile.Site 4 → ℝ,
          (∑ i ∈ Finset.range l, NG09_P i (fun y => (σ y - 1) / 8) x)
            + (∑ i ∈ Finset.range l, NG09_P i t x)
            + NG09_P l (Sandpile.odometer σ (j - l)) x ≤
          Sandpile.odometer
            (fun z => σ z + 8 * ν * θ * (N ^ 2 * ∫ w in cellSet N z, a w)) j x := by
        intro σ
        set τ : Sandpile.Site 4 → ℝ :=
          fun z => σ z + 8 * ν * θ * (N ^ 2 * ∫ w in cellSet N z, a w) with hτ
        have h1 := NG09_odom_walk τ (j - l) l x
        have e : l + (j - l) = j := by omega
        have e2 : (fun y => (τ y - 1) / 8) = fun y => (σ y - 1) / 8 + t y := by
          funext y; simp only [hτ, ht]; ring
        rw [e, e2] at h1
        simp only [NG09_P_add, Finset.sum_add_distrib] at h1
        have h2 : NG09_P l (Sandpile.odometer σ (j - l)) x ≤
            NG09_P l (Sandpile.odometer τ (j - l)) x := by
          refine NG09_P_mono l _ _ (fun y => ?_) x
          refine NG09_odom_mono_field σ τ (fun z => ?_) _ _
          have := ht0 z
          simp only [hτ, ht] at this ⊢
          linarith
        linarith
      have i1 : ∀ i, Integrable (fun σ : Sandpile.Site 4 → ℝ =>
          NG09_P i (fun y => (σ y - 1) / 8) x) (massesLaw ν) ∧
          ∫ σ, NG09_P i (fun y => (σ y - 1) / 8) x ∂massesLaw ν = 0 := by
        intro i
        have hi : ∀ z, Integrable (fun σ : Sandpile.Site 4 → ℝ =>
            Sandpile.heatKernel 4 i x z * ((σ z - 1) / 8)) (massesLaw ν) := fun z =>
          (NG09_mean_site ν z).1.const_mul _
        simp only [NG09_P_box]
        refine ⟨integrable_finsetSum _ fun z _ => hi z, ?_⟩
        rw [integral_finsetSum _ fun z _ => hi z]
        refine Finset.sum_eq_zero fun z _ => ?_
        rw [integral_const_mul, (NG09_mean_site ν z).2, mul_zero]
      have i2 : Integrable (fun σ => NG09_P l (Sandpile.odometer σ (j - l)) x) (massesLaw ν) ∧
          ∫ σ, NG09_P l (Sandpile.odometer σ (j - l)) x ∂massesLaw ν =
            Sandpile.meanOdometer (massesLaw ν) (j - l) := by
        have hi : ∀ z, Integrable (fun σ : Sandpile.Site 4 → ℝ =>
            Sandpile.heatKernel 4 l x z * Sandpile.odometer σ (j - l) z) (massesLaw ν) := fun z =>
          (NG09_odom_int ν (j - l) z).const_mul _
        simp only [NG09_P_box]
        refine ⟨integrable_finsetSum _ fun z _ => hi z, ?_⟩
        rw [integral_finsetSum _ fun z _ => hi z]
        simp only [integral_const_mul, NG09_odom_mean]
        rw [← Finset.sum_mul, Sandpile.sum_heatKernel_boxFinset (by norm_num), one_mul]
      have i3 : Integrable (fun σ : Sandpile.Site 4 → ℝ =>
          ∑ i ∈ Finset.range l, NG09_P i (fun y => (σ y - 1) / 8) x) (massesLaw ν) :=
        integrable_finsetSum _ fun i _ => (i1 i).1
      have i4 : Integrable (fun σ : Sandpile.Site 4 → ℝ =>
          (∑ i ∈ Finset.range l, NG09_P i (fun y => (σ y - 1) / 8) x)
            + (∑ i ∈ Finset.range l, NG09_P i t x)) (massesLaw ν) :=
        i3.add (integrable_const _)
      have i5 : Integrable (fun σ : Sandpile.Site 4 → ℝ =>
          (∑ i ∈ Finset.range l, NG09_P i (fun y => (σ y - 1) / 8) x)
            + (∑ i ∈ Finset.range l, NG09_P i t x)
            + NG09_P l (Sandpile.odometer σ (j - l)) x) (massesLaw ν) := i4.add i2.1
      have h1 := integral_mono i5 (hint x) hpt
      rw [integral_add i4 i2.1, integral_add i3 (integrable_const _),
        integral_finsetSum _ fun i _ => (i1 i).1, i2.2, integral_const,
        Finset.sum_eq_zero fun i _ => (i1 i).2] at h1
      simp only [probReal_univ, one_smul, zero_add] at h1
      linarith
    have hmm : Sandpile.meanOdometer (massesLaw ν) j
        - Sandpile.meanOdometer (massesLaw ν) (j - l) ≤ C1 := by
      have h1 := NG09_mean_mono ν (show l ≤ j - l by omega)
      linarith
    have hsum : ∑ x ∈ Sandpile.boxFinset (0 : Sandpile.Site 4) (mX N),
        (c0 * ν * θ * Ia - C1) * α N x ≤ E N θ := by
      rw [heq]
      refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_ (hα0 N x)
      have := hkey x hx
      linarith
    rw [← Finset.mul_sum, hαsum N hN] at hsum
    refine le_trans (le_of_eq ?_) hsum
    ring
  · -- a negative shift
    intro M hM ε hε hεT
    obtain ⟨C1, hC1⟩ := hmean ε hε
    refine ⟨C1 * Iφ, fun θ hθ => ?_⟩
    filter_upwards [hC1, eventually_ge_atTop (1 : ℝ)] with N hm hN
    have hN0 : 0 < N := by linarith
    obtain ⟨heq, hint⟩ := hE θ N hN
    set j := ⌊T * N ^ 2⌋₊ with hj
    set j' := ⌊ε * N ^ 2⌋₊ with hj'
    have hjj : j' ≤ j := by
      refine Nat.floor_le_floor ?_
      exact mul_le_mul_of_nonneg_right hεT.le (sq_nonneg N)
    have hM0 : 0 ≤ M := le_trans (ha0 0) (hM 0)
    set b : ℝ := 8 * ν * |θ| * (N ^ 2 * (M * N⁻¹ ^ 4)) with hb
    have hb0 : 0 ≤ b := by positivity
    have hcell : ∀ z, ∫ w in cellSet N z, a w ≤ M * N⁻¹ ^ 4 := by
      intro z
      have hfin : volume (cellSet N z) < ∞ := by
        rw [(cellSet_volume N hN0 z).2]; exact ENNReal.ofReal_lt_top
      have := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := a) (C := M) hfin
        fun x _ => by rw [Real.norm_eq_abs, abs_of_nonneg (ha0 x)]; exact hM x
      rw [Real.norm_eq_abs, measureReal_def, (cellSet_volume N hN0 z).2,
        ENNReal.toReal_ofReal (by positivity)] at this
      exact (abs_le.1 this).2
    have hkey : ∀ x, Sandpile.meanOdometer (massesLaw ν) j' - (j' : ℝ) * b / 8 ≤
        ∫ σ, Sandpile.odometer
          (fun z => σ z + 8 * ν * θ * (N ^ 2 * ∫ w in cellSet N z, a w)) j x ∂massesLaw ν := by
      intro x
      have hpt : ∀ σ : Sandpile.Site 4 → ℝ,
          Sandpile.odometer σ j' x - (j' : ℝ) * b / 8 ≤ Sandpile.odometer
            (fun z => σ z + 8 * ν * θ * (N ^ 2 * ∫ w in cellSet N z, a w)) j x := by
        intro σ
        have h1 := NG09_odom_shift_le σ
          (fun z => σ z + 8 * ν * θ * (N ^ 2 * ∫ w in cellSet N z, a w)) b hb0
          (fun z => ?_) j' x
        · have h2 := Sandpile.odometer_mono
            (fun z => σ z + 8 * ν * θ * (N ^ 2 * ∫ w in cellSet N z, a w)) x hjj
          linarith
        · have h3 : 8 * ν * |θ| * (N ^ 2 * ∫ w in cellSet N z, a w) ≤ b := by
            rw [hb]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hcell z) (sq_nonneg N)) (by positivity)
          rw [abs_of_nonpos hθ] at h3
          linarith
      have i1 : Integrable (fun σ => Sandpile.odometer σ j' x - (j' : ℝ) * b / 8)
          (massesLaw ν) := (NG09_odom_int ν j' x).sub (integrable_const _)
      have h1 := integral_mono i1 (hint x) hpt
      rw [integral_sub (NG09_odom_int ν j' x) (integrable_const _), integral_const,
        NG09_odom_mean] at h1
      simpa only [probReal_univ, one_smul] using h1
    have hjb : (j' : ℝ) * b / 8 ≤ |θ| * ν * ε * M := by
      have h1 : (j' : ℝ) ≤ ε * N ^ 2 := Nat.floor_le (by positivity)
      have h2 : (j' : ℝ) * b / 8 ≤ ε * N ^ 2 * b / 8 := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hb0) (by norm_num)
      refine le_trans h2 (le_of_eq ?_)
      rw [hb]
      field_simp
    have hsum : ∑ x ∈ Sandpile.boxFinset (0 : Sandpile.Site 4) (mX N),
        (-C1 - |θ| * ν * ε * M) * α N x ≤ E N θ := by
      rw [heq]
      refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (hα0 N x)
      have := hkey x
      linarith
    rw [← Finset.mul_sum, hαsum N hN] at hsum
    refine le_trans (le_of_eq ?_) hsum
    ring

end D4

#print axioms D4.NG09_shift_holds
