/-
CT03: the step fields at one time converge in `L²(P; H^{-s}(U))` (l.1737-1757).
-/
import D4.Stage2.MeanTime
import LatticeProb.Analysis.Sobolev.NegEnergy
import LatticeProb.Analysis.Sobolev.Basic
import LatticeProb.Analysis.Sobolev.PlancherelPackaging
import Sandpile.Continuum.DomainSobolev.Comparison
import Sandpile.Continuum.DomainSobolev.DualCompactness
import Sandpile.Continuum.DomainSobolev.Lattice
import Sandpile.Support.ContCell
import D4.Stage2.Proofs.Shared.FreqSplit

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap FourierTransform

namespace D4

/-- The dual element of a lattice field depends linearly on finitely many values. -/
private lemma CT03_fixedT_finite {s : ℝ} (hs : 0 ≤ s) {U : Set E4} (hU : IsDomain U) (N : ℝ) :
    ∃ S : Finset Z4, ∀ f : Z4 → ℝ,
      latticeDomainDual hs hU.2.1 hU.1.measurableSet N f =
        ∑ x ∈ S, f x • latticeDomainDual hs hU.2.1 hU.1.measurableSet N (Pi.single x 1) := by
  obtain ⟨L, hL⟩ := hU.2.1.exists_norm_le
  refine ⟨Sandpile.boxFinset (0 : Z4) (⌈|N| * L⌉₊ + 1), fun f => ?_⟩
  refine ContinuousLinearMap.ext fun u => ?_
  set v := domainL2 hs U ((domainSobolevZero hs U).subtypeL u) with hv
  have key : ∀ g : Z4 → ℝ, latticeDomainDual hs hU.2.1 hU.1.measurableSet N g u =
      ∫ z in U, embed N g z * v z := by
    intro g
    change ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict U) 2 2
      ((memLp_embed_restrict hU.2.1 hU.1.measurableSet N g).toLp (embed N g))) v = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_embed_restrict hU.2.1 hU.1.measurableSet N g).coeFn_toLp] with z hz
    simp [hz]
  rw [_root_.sum_apply]
  simp_rw [_root_.smul_apply, key, smul_eq_mul, ← integral_const_mul]
  rw [← integral_finsetSum]
  · refine setIntegral_congr_fun hU.1.measurableSet fun z hz => ?_
    have hm : (fun i => ⌊N * z i⌋) ∈ Sandpile.boxFinset (0 : Z4) (⌈|N| * L⌉₊ + 1) :=
      Sandpile.Support.floor_mem_boxFinset N z (hL z hz)
    simp only [embed, Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left hm]
  · intro x _
    exact ((memLp_embed_restrict hU.2.1 hU.1.measurableSet N (Pi.single x 1)).integrable_mul
      (Lp.memLp v)).const_mul (f x)

/-- The Fourier energy of the cut-off lattice field, as a function of the field. -/
private noncomputable def CT03_fixedT_E (cut : E4 → ℝ) (t N : ℝ) (f : Z4 → ℝ) : ℝ≥0∞ :=
  fourierNegEnergy 4 t (fun z => cut z * embed N f z)

private lemma CT03_fixedT_E_meas {cut : E4 → ℝ} (hcut : IsTestFn Set.univ cut) (t N : ℝ) :
    Measurable (CT03_fixedT_E cut t N) := by
  have hev : Measurable fun q : (Z4 → ℝ) × E4 => embed N q.1 q.2 := by
    have h : Measurable fun p : (Z4 → ℝ) × Z4 => p.1 p.2 :=
      measurable_from_prod_countable_left fun x => measurable_pi_apply x
    exact h.comp (measurable_fst.prodMk ((Measurable.of_eval fun i =>
      Sandpile.Support.measurable_coord N i).comp measurable_snd))
  have hF : StronglyMeasurable fun q : (Z4 → ℝ) × E4 =>
      𝓕 (fun z => ((cut z * embed N q.1 z : ℝ) : ℂ)) q.2 := by
    simp_rw [Real.fourier_eq, Circle.smul_def, smul_eq_mul]
    refine StronglyMeasurable.integral_prod_right' (ν := volume)
      (f := fun p : ((Z4 → ℝ) × E4) × E4 =>
        (Real.fourierChar (-(inner ℝ p.2 p.1.2)) : ℂ) *
          ((cut p.2 * embed N p.1.1 p.2 : ℝ) : ℂ)) ?_
    refine Measurable.stronglyMeasurable (Measurable.mul ?_ ?_)
    · exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (by fun_prop))).measurable
    · exact Complex.measurable_ofReal.comp
        ((hcut.1.continuous.measurable.comp measurable_snd).mul
          (hev.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  refine Measurable.lintegral_prod_right' (ν := volume)
    (f := fun q : (Z4 → ℝ) × E4 => ENNReal.ofReal
      ((1 + (2 * Real.pi * ‖q.2‖) ^ 2) ^ (-t) *
        ‖𝓕 (fun z => ((cut z * embed N q.1 z : ℝ) : ℂ)) q.2‖ ^ 2)) ?_
  refine (Measurable.mul (Measurable.pow_const (by fun_prop) _)
    (hF.measurable.norm.pow_const 2)).ennreal_ofReal

private lemma CT03_fixedT_integrable (N : ℝ) (f : Z4 → ℝ) (φ : E4 → ℝ)
    (hφ : IsTestFn Set.univ φ) : Integrable fun y => embed N f y * φ y := by
  obtain ⟨_, L, _, _, _, hsupp, hφint⟩ := Sandpile.Support.exists_bound_of_isTestFn hφ
  set S : Finset Z4 := Sandpile.boxFinset (0 : Z4) (⌈|N| * L⌉₊ + 1) with hS
  have hs : ∀ z : E4, φ z ≠ 0 → (fun i => ⌊N * z i⌋) ∈ S := fun z hz =>
    Sandpile.Support.floor_mem_boxFinset N z (hsupp z hz)
  simp_rw [Sandpile.Support.embed_mul_eq_sum N f φ S hs]
  exact integrable_finsetSum S fun x _ =>
    (hφint.const_mul (f x)).indicator (Sandpile.Support.measurableSet_cell 4 N x)

/-- The energy of a difference: the first part keeps its energy, the second is bounded
by its `L²` norm. -/
private lemma CT03_fixedT_split {t : ℝ} (ht : 0 ≤ t) (r : ℝ) {a b : E4 → ℝ}
    (ha : Integrable a) (hb : Integrable b) (hb2 : MemLp b 2) :
    fourierNegEnergy 4 t (fun z => r * b z - r * a z) ≤
      ENNReal.ofReal (2 * r ^ 2) * (fourierNegEnergy 4 t a + ∫⁻ z, ‖b z‖ₑ ^ 2) := by
  set A : E4 → ℂ := fun z => (a z : ℂ) with hA
  set B : E4 → ℂ := fun z => (b z : ℂ) with hB
  have hAi : Integrable A := ha.ofReal
  have hBi : Integrable B := hb.ofReal
  have hB2 : MemLp B 2 volume := hb2.ofReal
  have hlin : ∀ ξ, 𝓕 (fun z => ((r * b z - r * a z : ℝ) : ℂ)) ξ =
      (r : ℂ) * (𝓕 B ξ - 𝓕 A ξ) := by
    intro ξ
    have hi : ∀ F : E4 → ℂ, Integrable F →
        Integrable (fun v => (Real.fourierChar (-(inner ℝ v ξ)) : ℂ) * F v) := fun F hF =>
      hF.bdd_mul (c := 1) ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (by fun_prop))).aestronglyMeasurable) (ae_of_all _ fun v => (Circle.norm_coe _).le)
    simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul]
    rw [← integral_sub (hi B hBi) (hi A hAi), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [hA, hB]
    push_cast
    ring
  have hpoint : ∀ ξ : E4, ENNReal.ofReal ((1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (-t) *
        ‖𝓕 (fun z => ((r * b z - r * a z : ℝ) : ℂ)) ξ‖ ^ 2) ≤
      ENNReal.ofReal (2 * r ^ 2) * (ENNReal.ofReal ((1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (-t) *
        ‖𝓕 A ξ‖ ^ 2) + ‖𝓕 B ξ‖ₑ ^ 2) := by
    intro ξ
    set w : ℝ := (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (-t) with hw
    have hw0 : 0 ≤ w := by positivity
    have hw1 : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
      (le_add_of_nonneg_right (sq_nonneg _)) (neg_nonpos.2 ht)
    have e : ‖𝓕 B ξ‖ₑ ^ 2 = ENNReal.ofReal (‖𝓕 B ξ‖ ^ 2) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [e, ← ENNReal.ofReal_add (mul_nonneg hw0 (sq_nonneg _)) (sq_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), hlin, norm_mul, Complex.norm_real, mul_pow,
      Real.norm_eq_abs, sq_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ‖𝓕 B ξ - 𝓕 A ξ‖ ^ 2 ≤ 2 * (‖𝓕 B ξ‖ ^ 2 + ‖𝓕 A ξ‖ ^ 2) :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (add_sq_le)
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hw0 (sq_nonneg r))
    have h3 : w * ‖𝓕 B ξ‖ ^ 2 ≤ ‖𝓕 B ξ‖ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hw1
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg zero_le_two (sq_nonneg r))
    nlinarith
  have hBm : Measurable fun ξ => ‖𝓕 B ξ‖ₑ ^ 2 :=
    ((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hBi).enorm).measurable.pow_const 2
  have hplanch : ∫⁻ ξ, ‖𝓕 B ξ‖ₑ ^ 2 = ∫⁻ z, ‖b z‖ₑ ^ 2 := by
    rw [lintegral_fourier_sq hB2 hBi]
    refine lintegral_congr fun z => ?_
    rw [← ofReal_norm, ← ofReal_norm]
    simp only [hB, Complex.norm_real]
  unfold fourierNegEnergy
  refine (lintegral_mono hpoint).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ hBm, hplanch]

/-- The second moment of the part of the odometer without the field `h_n`. -/
private lemma CT03_fixedT_second {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S F CN : Ω → ℝ} {c CL l C2 : ℝ} (hS : MemLp S 2 P)
    (hSint : ∫ ω, S ω ^ 2 ∂P ≤ CL) (hFm : AEStronglyMeasurable F P)
    (hFl : ∀ᵐ ω ∂P, |F ω| ≤ l * |CN ω|) (hCN : MemLp CN 2 P)
    (hCNint : ∫ ω, |CN ω| ^ 2 ∂P ≤ C2) (hc : |c| ≤ CL) :
    ∫⁻ ω, ENNReal.ofReal ((S ω - F ω + c) ^ 2) ∂P ≤
      ENNReal.ofReal (3 * (CL + l ^ 2 * C2 + CL ^ 2)) := by
  have hF2 : MemLp F 2 P := by
    refine MemLp.of_le_mul (c := l) hCN hFm ?_
    filter_upwards [hFl] with ω hω
    simpa only [Real.norm_eq_abs] using hω
  have hFint : ∫ ω, F ω ^ 2 ∂P ≤ l ^ 2 * C2 := by
    have h5 : Integrable (fun ω => |CN ω| ^ 2) P := by
      simp only [sq_abs]
      exact hCN.integrable_sq
    refine (integral_mono_ae hF2.integrable_sq (h5.const_mul (l ^ 2)) ?_).trans ?_
    · filter_upwards [hFl] with ω hω
      have := pow_le_pow_left₀ (abs_nonneg _) hω 2
      rwa [sq_abs, mul_pow] at this
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hCNint (sq_nonneg _)
  have hc2 : c ^ 2 ≤ CL ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hc 2
    rwa [sq_abs] at this
  have hAc : MemLp (fun ω => S ω - F ω + c) 2 P := (hS.sub hF2).add (memLp_const c)
  rw [← ofReal_integral_eq_lintegral_ofReal hAc.integrable_sq
    (ae_of_all _ fun _ => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h9 : Integrable (fun ω => S ω ^ 2 + F ω ^ 2) P := hS.integrable_sq.add hF2.integrable_sq
  refine (integral_mono hAc.integrable_sq ((h9.add (integrable_const (c ^ 2))).const_mul 3)
    fun ω => ?_).trans ?_
  · simp only [Pi.add_apply]
    nlinarith [sq_nonneg (S ω + F ω), sq_nonneg (S ω - c), sq_nonneg (F ω - c)]
  · rw [integral_const_mul, integral_add' h9 (integrable_const (c ^ 2)),
      integral_add hS.integrable_sq hF2.integrable_sq, integral_const, probReal_univ, one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hSint hFint) hc2) (by norm_num)

/-- The lattice site of a point of a ball lies in a ball of radius of order `N`. -/
private lemma CT03_fixedT_cell {N L : ℝ} (hN : 1 ≤ N) (z : E4) (hz : ‖z‖ ≤ L) :
    ‖toE (fun i => ⌊N * z i⌋)‖ ≤ (L + 2) * N := by
  have hN0 : 0 < N := lt_of_lt_of_le one_pos hN
  set x : Z4 := fun i => ⌊N * z i⌋ with hx
  have h6 : ‖toE x - N • z‖ ≤ 2 := by
    have h7 : ‖toE x - N • z‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h8 : ∀ i : Fin 4, ‖(toE x - N • z) i‖ ^ 2 ≤ 1 := by
        intro i
        have e' : (toE x - N • z) i = (⌊N * z i⌋ : ℝ) - N * z i := by
          simp [toE, hx]
        have a := Int.floor_le (N * z i)
        have b := Int.lt_floor_add_one (N * z i)
        rw [e', Real.norm_eq_abs, sq_abs]
        nlinarith
      refine (Finset.sum_le_sum fun i _ => h8 i).trans ?_
      norm_num
    exact (abs_le_of_sq_le_sq' h7 zero_le_two).2
  have h9 := norm_le_norm_add_norm_sub' (toE x) (N • z)
  rw [norm_smul, Real.norm_of_nonneg hN0.le] at h9
  have h10 := mul_le_mul_of_nonneg_left hz hN0.le
  nlinarith

/-- The mean `L²` norm of the cut-off rest of the odometer. -/
private lemma CT03_fixedT_rest {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℝ} (hN : 1 ≤ N) (c K : ℝ) (cut : E4 → ℝ)
    (hcut : IsTestFn Set.univ cut) (L : ℝ) (hsupp : ∀ z, cut z ≠ 0 → ‖z‖ ≤ L)
    (A : Z4 → Ω → ℝ) (hAm : ∀ x, AEMeasurable (A x) P)
    (hsec : ∀ x : Z4, ‖toE x‖ ≤ (L + 2) * N →
      ∫⁻ ω, ENNReal.ofReal ((A x ω + c) ^ 2) ∂P ≤ ENNReal.ofReal K) :
    ∫⁻ ω, (∫⁻ z, ‖cut z * embed N (fun x => A x ω + c) z‖ₑ ^ 2) ∂P ≤
      ENNReal.ofReal K * ∫⁻ z, ENNReal.ofReal (cut z * cut z) := by
  obtain ⟨A', hA'm, hA'e⟩ : ∃ A' : Z4 → Ω → ℝ,
      (∀ x, Measurable (A' x)) ∧ ∀ x, A x =ᵐ[P] A' x :=
    ⟨fun x => (hAm x).mk _, fun x => (hAm x).measurable_mk, fun x => (hAm x).ae_eq_mk⟩
  have hae : ∀ᵐ ω ∂P, ∀ x, A x ω = A' x ω := ae_all_iff.2 hA'e
  have h5 : Measurable fun p : Ω × Z4 => A' p.2 p.1 + c :=
    (measurable_from_prod_countable_left fun x => hA'm x).add_const c
  have h6 : Measurable fun q : Ω × E4 => embed N (fun x => A' x q.1 + c) q.2 :=
    h5.comp (measurable_fst.prodMk ((Measurable.of_eval fun i =>
      Sandpile.Support.measurable_coord N i).comp measurable_snd))
  have hjm : Measurable fun q : Ω × E4 =>
      ‖cut q.2 * embed N (fun x => A' x q.1 + c) q.2‖ₑ ^ 2 :=
    (((hcut.1.continuous.measurable.comp measurable_snd).mul h6).enorm).pow_const 2
  have e1 : ∫⁻ ω, (∫⁻ z, ‖cut z * embed N (fun x => A x ω + c) z‖ₑ ^ 2) ∂P =
      ∫⁻ ω, (∫⁻ z, ‖cut z * embed N (fun x => A' x ω + c) z‖ₑ ^ 2) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with ω hω
    simp only [hω]
  rw [e1, lintegral_lintegral_swap hjm.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  have e : ∀ ω, ‖cut z * embed N (fun x => A' x ω + c) z‖ₑ ^ 2 =
      ENNReal.ofReal (cut z * cut z) *
        ENNReal.ofReal ((A' (fun i => ⌊N * z i⌋) ω + c) ^ 2) := by
    intro ω
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs,
      ← ENNReal.ofReal_mul (mul_self_nonneg _)]
    congr 1
    simp only [embed]
    ring
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm (ENNReal.ofReal K)]
  by_cases hz : cut z = 0
  · simp [hz]
  refine mul_le_mul_right ?_ _
  refine le_of_eq_of_le (lintegral_congr_ae ?_) (hsec _ (CT03_fixedT_cell hN z (hsupp z hz)))
  filter_upwards [hA'e (fun i => ⌊N * z i⌋)] with ω hω
  rw [hω]

/-- l.1747-1751: the energy of the centred odometer is bounded in mean. -/
private lemma CT03_fixedT_energy (h1 : CT01_scaleEnergy) (h9 : S09_latticeInput)
    (h12 : S12_pinnedGrowthLattice) (h15 : S15_representation) (h3 : L03_moments)
    (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) (ν T t : ℝ) (hν : 0 < ν) (hT : 0 < T) (ht : 0 < t)
    (cut : E4 → ℝ) (hcut : IsTestFn Set.univ cut) :
    ∃ B : ℝ≥0, ∀ᶠ N : ℝ in atTop,
      ∫⁻ σ, CT03_fixedT_E cut t N (centredOdometer ν ⌊T * N ^ 2⌋₊ σ) ∂massesLaw ν ≤ B := by
  obtain ⟨C1, hC1⟩ := h1 χ hχ cut hcut t ht
  obtain ⟨_, L, _, hL0, _, hsupp, _⟩ := Sandpile.Support.exists_bound_of_isTestFn hcut
  obtain ⟨CL, hCL⟩ := h3 χ hχ T (L + 2) hT (by positivity)
  obtain ⟨Cp, hCp⟩ := h12 χ hχ
  set l : ℝ := Real.log (L + 4) with hl
  set K : ℝ := 3 * (CL + l ^ 2 * Cp 2 + CL ^ 2) with hK
  set r : ℝ := ν / nuStar with hr
  have hcut2 : IsTestFn Set.univ fun z => cut z * cut z :=
    ⟨hcut.1.mul hcut.1, hcut.2.1.mul_right, Set.subset_univ _⟩
  have hI : Integrable fun z => cut z * cut z :=
    hcut2.1.continuous.integrable_of_hasCompactSupport hcut2.2.1
  set I : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (cut z * cut z) with hIdef
  have hItop : I ≠ ⊤ := hI.lintegral_lt_top.ne
  set Bd : ℝ≥0∞ := ENNReal.ofReal (2 * r ^ 2) * (C1 + ENNReal.ofReal K * I) with hBd
  have hBdtop : Bd ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hItop⟩)
  refine ⟨Bd.toNNReal, ?_⟩
  filter_upwards [hCL, eventually_ge_atTop (1 : ℝ)] with N hN3 hN
  rw [ENNReal.coe_toNNReal hBdtop]
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le one_pos hN
  set j : ℕ := ⌊T * N ^ 2⌋₊ with hj
  obtain ⟨Ω, _, P, _, h, Fl, hin⟩ := h9 χ hχ N hN
  obtain ⟨hS, hmean⟩ := hN3
  set n : ℝ := Vsc χ N with hn
  -- the mean of the odometer through the representation
  have hm : ∀ ν' : ℝ, 0 < ν' → Sandpile.meanOdometer (massesLaw ν') j =
      ν' / nuStar * ∫ ω, (Sval (YN χ N h Fl ω) j 0 - YN χ N h Fl ω 0) ∂P := by
    intro ν' hν'
    have h0 := ((h15 χ hχ N hN Ω P h Fl hin ν' hν' j).comp
      (measurable_pi_apply (0 : Z4))).integral_eq
    rw [← integral_const_mul]
    exact h0
  have hstar : (0 : ℝ) < nuStar := by
    unfold nuStar
    positivity
  set ms : ℝ := Sandpile.meanOdometer (massesLaw nuStar) j with hms
  have hmν : Sandpile.meanOdometer (massesLaw ν) j = r * ms := by
    rw [hm ν hν, hms, hm nuStar hstar, div_self hstar.ne', one_mul]
  set c : ℝ := mlat n - ms with hc
  set A : Z4 → Ω → ℝ := fun x ω => Sval (YN χ N h Fl ω) j x - mlat n - Fl x ω with hA
  have hid := h15 χ hχ N hN Ω P h Fl hin ν hν j
  have hr0 : r ≠ 0 := (div_pos hν hstar).ne'
  -- transfer to the lattice family
  have hG : Measurable fun u : Z4 → ℝ =>
      CT03_fixedT_E cut t N (fun x => u x - Sandpile.meanOdometer (massesLaw ν) j) :=
    (CT03_fixedT_E_meas hcut t N).comp
      (Measurable.of_eval fun x => (measurable_pi_apply x).sub_const _)
  have htr := (hid.comp hG).lintegral_eq
  change (∫⁻ σ, CT03_fixedT_E cut t N (centredOdometer ν j σ) ∂massesLaw ν) = _ at htr
  rw [htr]
  -- the field of the energy bound, and the rest
  obtain ⟨hEm, hEint⟩ := hC1 N hN Ω P h Fl hin
  have hai : ∀ g : Z4 → ℝ, Integrable fun z => cut z * embed N g z := fun g => by
    simpa only [mul_comm] using CT03_fixedT_integrable N g cut hcut
  have hbm : ∀ g : Z4 → ℝ, MemLp (fun z => cut z * embed N g z) 2 volume := by
    intro g
    refine (memLp_two_iff_integrable_sq (hai g).aestronglyMeasurable).2 ?_
    refine (CT03_fixedT_integrable N (fun x => g x ^ 2) _ hcut2).congr (ae_of_all _ fun z => ?_)
    simp only [embed]
    ring
  have hpt : ∀ ω, CT03_fixedT_E cut t N
      (fun x => r * (Sval (YN χ N h Fl ω) j x - YN χ N h Fl ω x) -
        Sandpile.meanOdometer (massesLaw ν) j) ≤
      ENNReal.ofReal (2 * r ^ 2) *
        (fourierNegEnergy 4 t (fun z => cut z * embed N (fun x => h n x ω) z) +
          ∫⁻ z, ‖cut z * embed N (fun x => A x ω + c) z‖ₑ ^ 2) := by
    intro ω
    refine le_trans (le_of_eq ?_) (CT03_fixedT_split ht.le r (hai (fun x => h n x ω))
      (hai (fun x => A x ω + c)) (hbm (fun x => A x ω + c)))
    unfold CT03_fixedT_E
    congr 1
    funext z
    simp only [embed, hmν, hA, hc, YN, ← hn]
    ring
  -- measurable versions of the rest
  have hAm : ∀ x, AEMeasurable (A x) P := by
    intro x
    have h5 : AEMeasurable
        (fun ω => r * (Sval (YN χ N h Fl ω) j x - YN χ N h Fl ω x)) P :=
      (measurable_pi_apply x).comp_aemeasurable hid.aemeasurable_snd
    have hY : Measurable fun ω => YN χ N h Fl ω x :=
      (hin.measurable_h _ x).add (hin.measurable_F x)
    refine ((((h5.const_mul r⁻¹).add hY.aemeasurable).sub_const (mlat n)).sub
      (hin.measurable_F x).aemeasurable).congr (ae_of_all _ fun ω => ?_)
    simp only [hA, Pi.add_apply, Pi.sub_apply]
    rw [inv_mul_cancel_left₀ hr0]
    ring
  have hsec : ∀ x : Z4, ‖toE x‖ ≤ (L + 2) * N →
      ∫⁻ ω, ENNReal.ofReal ((A x ω + c) ^ 2) ∂P ≤ ENNReal.ofReal K := by
    intro x hx
    obtain ⟨hS2, hSint⟩ := hS Ω P h Fl hin x hx
    obtain ⟨CN, hCN, hCNp⟩ := hCp N hN Ω P h Fl hin
    obtain ⟨hCN2, hCNint⟩ := hCNp 2 one_le_two
    have hc2 : |c| ≤ CL := by rw [hc, abs_sub_comm]; exact hmean
    refine CT03_fixedT_second hS2 hSint (hin.measurable_F x).aestronglyMeasurable ?_
      (by simpa using hCN2) hCNint hc2
    filter_upwards [hCN] with ω hω
    have h5 : ‖toE x‖ / N ≤ L + 2 := (div_le_iff₀ hN0).2 hx
    have h6 : (0 : ℝ) ≤ ‖toE x‖ / N := div_nonneg (norm_nonneg _) hN0.le
    have h7 : Real.log (2 + ‖toE x‖ / N) ≤ l :=
      Real.log_le_log (by positivity) (by linarith)
    have h8 : 0 ≤ Real.log (2 + ‖toE x‖ / N) := Real.log_nonneg (by linarith)
    refine (hω x).trans ?_
    rw [mul_comm l]
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) h8).trans
      (mul_le_mul_of_nonneg_left h7 (abs_nonneg _))
  have hrest := CT03_fixedT_rest (P := P) hN c K cut hcut L hsupp A hAm hsec
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hEm, hBd]
  rw [← hIdef] at hrest
  exact mul_le_mul_right (add_le_add hEint hrest) _

set_option backward.isDefEq.respectTransparency false in
/-- l.1752-1757: finitely many tests and a small multiple of a weaker norm. -/
private lemma CT03_fixedT_compact (s : ℝ) (hs : 0 < s) (U : Set E4) (hU : IsSmoothDomain U) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (ψ : Fin n → E4 → ℝ),
      (∀ i, IsTestFn U (ψ i)) ∧ ∀ (N M : ℝ) (f g : Z4 → ℝ) (a b : ℝ), 0 ≤ a → 0 ≤ b →
        negSobolevNorm 4 (s / 2) U (latticePairing N f) ≤ ENNReal.ofReal a →
        negSobolevNorm 4 (s / 2) U (latticePairing M g) ≤ ENNReal.ofReal b →
        ‖latticeDomainDual hs.le hU.1.2.1 hU.1.1.measurableSet N f -
            latticeDomainDual hs.le hU.1.2.1 hU.1.1.measurableSet M g‖ ≤
          C * ((∑ i, |latticePairing N f (ψ i) - latticePairing M g (ψ i)|) + ε * (a + b)) := by
  have hne : (Uᶜ).Nonempty := by
    rw [Set.nonempty_compl]
    intro h
    exact NormedSpace.unbounded_univ ℝ E4 (h ▸ hU.1.2.1)
  obtain ⟨t, hat, -, C, hC, hcomp⟩ :=
    Sandpile.Continuum.exists_globalTestNorm_le_domain_at_intermediate_order (d := 4)
      (by norm_num) hU.1.1 hU.1.2.1 hne
      (fun p hp => (hU.2 p hp).some.nonempty_localBoundaryGraph)
      (a := s / 2) (s := s) (by positivity) (by linarith)
  refine ⟨C, hC, fun ε hε => ?_⟩
  obtain ⟨n, ψ, hψ, hnet⟩ :=
    negSobolevNorm_le_finset_sup_add_of_le U hU.1 (s₀ := s / 2) (t := t) (r := 1) (ε := ε)
      hat one_pos hε
  refine ⟨n, ψ, hψ, fun N M f g a b ha hb hfa hgb => ?_⟩
  set X := latticeDomainDual hs.le hU.1.2.1 hU.1.1.measurableSet N f with hX
  set Y := latticeDomainDual hs.le hU.1.2.1 hU.1.1.measurableSet M g with hY
  have hcongr : ∀ F G : (E4 → ℝ) → ℝ, (∀ φ, IsTestFn U φ → F φ = G φ) →
      negSobolevNorm 4 (s / 2) U F = negSobolevNorm 4 (s / 2) U G := by
    intro F G h
    unfold negSobolevNorm
    congr 1
    ext v
    exact exists_congr fun φ => and_congr_right fun hφ => by rw [h φ hφ]
  obtain ⟨F, hF, -⟩ := exists_raw_domain_dual_extension hs.le U X
  obtain ⟨G, hG, -⟩ := exists_raw_domain_dual_extension hs.le U Y
  have hFt : ∀ φ, IsTestFn U φ → F φ = latticePairing N f φ := fun φ hφ =>
    (hF ⟨φ, hφ⟩).trans (latticeDomainDual_test _ _ _ _ _ _)
  have hGt : ∀ φ, IsTestFn U φ → G φ = latticePairing M g φ := fun φ hφ =>
    (hG ⟨φ, hφ⟩).trans (latticeDomainDual_test _ _ _ _ _ _)
  set S : ℝ := ∑ i, |latticePairing N f (ψ i) - latticePairing M g (ψ i)| with hS
  have hmain : ∀ r : ℝ, 0 < r → a + b ≤ r → ‖X - Y‖ ≤ C * (S + ε * r) := by
    intro r hr hab
    set H : (E4 → ℝ) →ₗ[ℝ] ℝ := r⁻¹ • (F - G) with hH
    have hsub : negSobolevNorm 4 (s / 2) U (F - G : (E4 → ℝ) →ₗ[ℝ] ℝ) ≤
        ENNReal.ofReal r := by
      refine (negSobolevNorm_sub_le (s / 2) U F G).trans ?_
      rw [hcongr F _ hFt, hcongr G _ hGt]
      exact (add_le_add hfa hgb).trans ((ENNReal.ofReal_add ha hb).symm.trans_le
        (ENNReal.ofReal_le_ofReal hab))
    have h1 : negSobolevNorm 4 (s / 2) U H ≤ ENNReal.ofReal 1 := by
      refine (negSobolevNorm_smul_le (s / 2) U r⁻¹ (F - G : (E4 → ℝ) →ₗ[ℝ] ℝ)).trans ?_
      rw [abs_of_pos (inv_pos.2 hr)]
      refine (mul_le_mul_right hsub _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hr.le), inv_mul_cancel₀ hr.ne']
    have h2 := hnet H h1
    have hsup : (⨆ i, ENNReal.ofReal |H (ψ i)|) ≤ ENNReal.ofReal (r⁻¹ * S) := by
      refine iSup_le fun i => ENNReal.ofReal_le_ofReal ?_
      have e : H (ψ i) = r⁻¹ * (latticePairing N f (ψ i) - latticePairing M g (ψ i)) := by
        change r⁻¹ * (F (ψ i) - G (ψ i)) = _
        rw [hFt _ (hψ i), hGt _ (hψ i)]
      rw [e, abs_mul, abs_of_pos (inv_pos.2 hr)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hr.le)
      exact Finset.single_le_sum
        (f := fun i => |latticePairing N f (ψ i) - latticePairing M g (ψ i)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have hS0 : 0 ≤ r⁻¹ * S :=
      mul_nonneg (inv_nonneg.2 hr.le) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have h3 : negSobolevNorm 4 t U H ≤ ENNReal.ofReal (r⁻¹ * S + ε) :=
      h2.trans ((add_le_add hsup le_rfl).trans_eq (ENNReal.ofReal_add hS0 hε.le).symm)
    have h4 : negSobolevNorm 4 t U (F - G : (E4 → ℝ) →ₗ[ℝ] ℝ) ≤
        ENNReal.ofReal (S + ε * r) := by
      have e : ((F - G : (E4 → ℝ) →ₗ[ℝ] ℝ) : (E4 → ℝ) → ℝ) = fun φ => r * H φ := by
        funext φ
        change F φ - G φ = r * (r⁻¹ * (F φ - G φ))
        rw [mul_inv_cancel_left₀ hr.ne']
      rw [e]
      refine (negSobolevNorm_smul_le t U r H).trans ?_
      rw [abs_of_pos hr]
      refine (mul_le_mul_right h3 _).trans_eq ?_
      rw [← ENNReal.ofReal_mul hr.le, mul_add, mul_inv_cancel_left₀ hr.ne', mul_comm r ε]
    have h5 : ‖X - Y‖ ≤ C * (negSobolevNorm 4 t U (F - G : (E4 → ℝ) →ₗ[ℝ] ℝ)).toReal := by
      refine domain_dual_norm_le_negSobolevNorm hs.le U (X - Y) (F - G) (fun φ => ?_) C hC.le
        hcomp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h4)
      change F φ.1 - G φ.1 =
        X (domainTestMapZero hs.le U φ) - Y (domainTestMapZero hs.le U φ)
      rw [hF φ, hG φ]
    have hS1 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
    exact h5.trans (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_le_of_le_ofReal (add_nonneg hS1 (mul_nonneg hε.le hr.le)) h4) hC.le)
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hCε : 0 < C * ε := mul_pos hC hε
  have h := hmain (a + b + δ / (C * ε))
    (add_pos_of_nonneg_of_pos (add_nonneg ha hb) (div_pos hδ hCε))
    (le_add_of_nonneg_right (div_pos hδ hCε).le)
  refine h.trans_eq ?_
  field_simp
  ring

/-- A family which is Cauchy in `L²` along `atTop` has a limit in `L²`. -/
private lemma CT03_fixedT_complete {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [CompleteSpace E] (f : ℝ → Ω → E)
    (hf : ∀ᶠ N : ℝ in atTop, MemLp (f N) 2 P)
    (hc : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ N : ℝ in atTop, ∀ᶠ M : ℝ in atTop,
      eLpNorm (f N - f M) 2 P ≤ ε) :
    ∃ Z : Ω → E, StronglyMeasurable Z ∧ MemLp Z 2 P ∧
      Tendsto (fun N => eLpNorm (f N - Z) 2 P) atTop (𝓝 0) := by
  classical
  set F : ℝ → Lp E 2 P := fun N => if h : MemLp (f N) 2 P then h.toLp (f N) else 0 with hF
  have hFf : ∀ᶠ N : ℝ in atTop, (F N : Ω → E) =ᵐ[P] f N := by
    filter_upwards [hf] with N hN
    simp only [hF, dite_eq_left hN]
    exact hN.coeFn_toLp
  have hcau : CauchySeq F := by
    refine EMetric.cauchySeq_iff.2 fun ε hε => ?_
    set δ : ℝ≥0∞ := min ε 1 / 3 with hδ
    have hδ0 : 0 < δ := ENNReal.div_pos (lt_min hε one_pos).ne' ENNReal.ofNat_ne_top
    have hδt : δ ≠ ⊤ :=
      ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
        three_ne_zero
    obtain ⟨K, hK⟩ := eventually_atTop.1 ((hc δ hδ0).and hFf)
    refine ⟨K, fun m hm n hn => ?_⟩
    obtain ⟨M, ⟨h1, h2⟩, h3⟩ := (((hK m hm).1.and (hK n hn).1).and hFf).exists
    have key : ∀ a, K ≤ a → eLpNorm (f a - f M) 2 P ≤ δ → edist (F a) (F M) ≤ δ := by
      intro a ha h
      rw [Lp.edist_def]
      exact (eLpNorm_congr_ae ((hK a ha).2.sub h3)).trans_le h
    calc edist (F m) (F n) ≤ edist (F m) (F M) + edist (F n) (F M) := edist_triangle_right _ _ _
      _ ≤ δ + δ := add_le_add (key m hm h1) (key n hn h2)
      _ < δ + δ + δ := ENNReal.lt_add_right (ENNReal.add_ne_top.2 ⟨hδt, hδt⟩) hδ0.ne'
      _ = min ε 1 := ENNReal.add_thirds _
      _ ≤ ε := min_le_left _ _
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hcau
  have hZ : (G : Ω → E) =ᵐ[P] (Lp.aestronglyMeasurable G).mk G :=
    (Lp.aestronglyMeasurable G).ae_eq_mk
  refine ⟨(Lp.aestronglyMeasurable G).mk G, (Lp.aestronglyMeasurable G).stronglyMeasurable_mk,
    (Lp.memLp G).ae_eq hZ, ?_⟩
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' F G).1 hG).congr' ?_
  filter_upwards [hFf] with N hN
  exact eLpNorm_congr_ae (hN.sub hZ)

private lemma CT03_fixedT_zero (N t : ℝ) (U : Set E4) :
    negSobolevNorm 4 t U (latticePairing N (0 : Z4 → ℝ)) = ENNReal.ofReal 0 := by
  have e : ∀ φ : E4 → ℝ, latticePairing N (0 : Z4 → ℝ) φ = 0 := fun φ => by
    simp [latticePairing, embed]
  rw [ENNReal.ofReal_zero]
  refine le_antisymm (sSup_le ?_) bot_le
  rintro v ⟨φ, -, -, rfl⟩
  simp [e]

/-- The limit of a family which is controlled by finitely many converging coordinates and
a small multiple of a family bounded in `L²`. -/
private lemma CT03_fixedT_core {Ω E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → Ω → E) (hfm : ∀ N : ℝ, 0 < N → StronglyMeasurable (f N))
    (L : ℝ → ι → Ω → ℝ) (l : ι → Ω → ℝ)
    (hlim : ∀ i, MemLp (l i) 2 P ∧ (∀ N : ℝ, 1 ≤ N → MemLp (L N i) 2 P) ∧
      Tendsto (fun N => eLpNorm (fun ω => L N i ω - l i ω) 2 P) atTop (𝓝 0))
    (a : ℝ → Ω → ℝ) (ha0 : ∀ N ω, 0 ≤ a N ω)
    (_ham : ∀ N : ℝ, 0 < N → AEStronglyMeasurable (a N) P)
    {sB : ℝ≥0∞} (hsBtop : sB ≠ ⊤) (haL : ∀ᶠ N : ℝ in atTop, eLpNorm (a N) 2 P ≤ sB)
    {C : ℝ} (_hC : 0 < C)
    (hcomp : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (ψ : Fin n → ι),
      (∀ᶠ N : ℝ in atTop, ∀ᵐ ω ∂P, ‖f N ω‖ ≤ C * ((∑ i, |L N (ψ i) ω|) + ε * a N ω)) ∧
      ∀ᶠ N : ℝ in atTop, ∀ᶠ M : ℝ in atTop, ∀ᵐ ω ∂P,
        ‖f N ω - f M ω‖ ≤
          C * ((∑ i, |L N (ψ i) ω - L M (ψ i) ω|) + ε * (a N ω + a M ω))) :
    ∃ Z : Ω → E, StronglyMeasurable Z ∧
      (∀ (T : E →L[ℝ] ℝ) (i : ι), (∀ N : ℝ, 1 ≤ N → ∀ ω, T (f N ω) = L N i ω) →
        ∀ᵐ ω ∂P, T (Z ω) = l i ω) ∧
      (∀ N : ℝ, 1 ≤ N → AEMeasurable (fun ω => ‖f N ω - Z ω‖ₑ) P) ∧
      Tendsto (fun N => ∫⁻ ω, ‖f N ω - Z ω‖ₑ ^ 2 ∂P) atTop (𝓝 0) := by
  have hL2 : ∀ᶠ N : ℝ in atTop, MemLp (a N) 2 P := by
    filter_upwards [haL] with N h5
    exact h5.trans_lt hsBtop.lt_top
  have hfL : ∀ᶠ N : ℝ in atTop, MemLp (f N) 2 P := by
    obtain ⟨n, ψ, hb, -⟩ := hcomp 1 one_pos
    filter_upwards [hb, hL2, eventually_ge_atTop (1 : ℝ)] with N h5 h6 h7
    have hN0 : (0 : ℝ) < N := lt_of_lt_of_le one_pos h7
    have hsum : MemLp (fun ω => ∑ i, |L N (ψ i) ω|) 2 P :=
      memLp_finsetSum _ fun i _ => ((hlim (ψ i)).2.1 N h7).abs
    refine MemLp.of_le_mul (f := f N) (c := C) (hsum.add h6)
      (hfm N hN0).aestronglyMeasurable ?_
    filter_upwards [h5] with ω hω
    refine hω.trans (le_of_eq ?_)
    rw [Pi.add_apply, one_mul, Real.norm_of_nonneg
      (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (ha0 N ω))]
  have hcauchy : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ N : ℝ in atTop, ∀ᶠ M : ℝ in atTop,
      eLpNorm (f N - f M) 2 P ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧
        ENNReal.ofReal C * (ENNReal.ofReal δ * sB) < ε / 2 := by
      have ht : Tendsto (fun δ : ℝ => ENNReal.ofReal C * (ENNReal.ofReal δ * sB))
          (𝓝[>] 0) (𝓝 0) := by
        have h5 : Tendsto (fun δ : ℝ => ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
          have := (ENNReal.continuous_ofReal.tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi 0))
          rwa [ENNReal.ofReal_zero] at this
        have h6 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C)
          (ENNReal.Tendsto.mul_const h5 (Or.inr hsBtop)) (Or.inr ENNReal.ofReal_ne_top)
        simpa using h6
      obtain ⟨δ, h7, h8⟩ := ((ht.eventually_lt_const (ENNReal.half_pos hε.ne')).and
        self_mem_nhdsWithin).exists
      exact ⟨δ, h8, h7⟩
    obtain ⟨n, ψ, -, hb⟩ := hcomp δ hδ0
    set e : ℝ → ℝ≥0∞ := fun N => ENNReal.ofReal C *
      ((∑ i, eLpNorm (fun ω => L N (ψ i) ω - l (ψ i) ω) 2 P) +
        ENNReal.ofReal δ * sB) with he
    have het : Tendsto e atTop (𝓝 (ENNReal.ofReal C * (ENNReal.ofReal δ * sB))) := by
      have h5 := tendsto_finsetSum (Finset.univ : Finset (Fin n))
        fun i _ => (hlim (ψ i)).2.2
      have h6 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C)
        (h5.add_const (ENNReal.ofReal δ * sB)) (Or.inr ENNReal.ofReal_ne_top)
      simpa using h6
    have hev : ∀ᶠ N : ℝ in atTop, e N ≤ ε / 2 :=
      (het.eventually_lt_const hδ).mono fun _ h => h.le
    have hall := hL2.and (haL.and ((eventually_ge_atTop (1 : ℝ)).and hev))
    filter_upwards [hall, hb] with N hN hbN
    filter_upwards [hall, hbN] with M hM hbM
    obtain ⟨n6, n7, n8, n9⟩ := hN
    obtain ⟨m6, m7, m8, m9⟩ := hM
    have hN0 : (0 : ℝ) < N := lt_of_lt_of_le one_pos n8
    have hM0 : (0 : ℝ) < M := lt_of_lt_of_le one_pos m8
    set d : Fin n → Ω → ℝ := fun i ω => L N (ψ i) ω - L M (ψ i) ω with hd
    have hdm : ∀ i, MemLp (d i) 2 P := fun i =>
      ((hlim (ψ i)).2.1 N n8).sub ((hlim (ψ i)).2.1 M m8)
    have hsum : MemLp (fun ω => ∑ i, |d i ω|) 2 P := memLp_finsetSum _ fun i _ => (hdm i).abs
    have hab : MemLp (fun ω => δ * (a N ω + a M ω)) 2 P := (n6.add m6).const_mul δ
    have h10 : eLpNorm (f N - f M) 2 P ≤ ENNReal.ofReal C *
        eLpNorm (fun ω => (∑ i, |d i ω|) + δ * (a N ω + a M ω)) 2 P := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := f N - f M)
        ((hfm N hN0).sub (hfm M hM0)).aestronglyMeasurable ?_ 2
      filter_upwards [hbM] with ω hω
      refine hω.trans (le_of_eq ?_)
      rw [Real.norm_of_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (mul_nonneg hδ0.le (add_nonneg (ha0 N ω) (ha0 M ω))))]
    have h13 : eLpNorm (fun ω => ∑ i, |d i ω|) 2 P ≤ ∑ i, eLpNorm (d i) 2 P := by
      have e2 : (fun ω => ∑ i, |d i ω|) = ∑ i, fun ω => |d i ω| := by
        funext ω; rw [Finset.sum_apply]
      rw [e2]
      refine (eLpNorm_sum_le one_le_two).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      exact eLpNorm_norm (d i) (hdm i).aestronglyMeasurable
    have h14 : eLpNorm (fun ω => δ * (a N ω + a M ω)) 2 P ≤
        ENNReal.ofReal δ * (sB + sB) := by
      have e2 : (fun ω => δ * (a N ω + a M ω)) = δ • (a N + a M) := rfl
      rw [e2, eLpNorm_const_smul, Real.enorm_of_nonneg hδ0.le]
      exact mul_le_mul_right ((eLpNorm_add_le one_le_two).trans (add_le_add n7 m7)) _
    have h15' : ∀ i, eLpNorm (d i) 2 P ≤
        eLpNorm (fun ω => L N (ψ i) ω - l (ψ i) ω) 2 P +
          eLpNorm (fun ω => L M (ψ i) ω - l (ψ i) ω) 2 P := by
      intro i
      have e2 : d i = (fun ω => L N (ψ i) ω - l (ψ i) ω) -
          fun ω => L M (ψ i) ω - l (ψ i) ω := by
        funext ω; simp only [hd, Pi.sub_apply]; ring
      rw [e2]
      exact eLpNorm_sub_le one_le_two
    refine h10.trans ?_
    have h16 : ENNReal.ofReal C * eLpNorm (fun ω => (∑ i, |d i ω|) + δ * (a N ω + a M ω)) 2 P ≤
        e N + e M := by
      rw [he]
      dsimp only
      rw [← mul_add]
      refine mul_le_mul_right ((eLpNorm_add_le one_le_two).trans ?_) _
      refine (add_le_add (h13.trans (Finset.sum_le_sum fun i _ => h15' i)) h14).trans_eq ?_
      rw [Finset.sum_add_distrib, mul_add]
      ring
    exact h16.trans ((add_le_add n9 m9).trans_eq (ENNReal.add_halves ε))
  obtain ⟨Z, hZm, -, hZt⟩ := CT03_fixedT_complete f hfL hcauchy
  refine ⟨Z, hZm, fun T i hT => ?_, fun N hN => ?_, ?_⟩
  · obtain ⟨hl2, hL2', hLt⟩ := hlim i
    have hZa : AEStronglyMeasurable (fun ω => T (Z ω)) P :=
      T.continuous.comp_aestronglyMeasurable hZm.aestronglyMeasurable
    have hbound : ∀ᶠ N : ℝ in atTop, eLpNorm (fun ω => T (Z ω) - l i ω) 2 P ≤
        ENNReal.ofReal ‖T‖ * eLpNorm (f N - Z) 2 P +
          eLpNorm (fun ω => L N i ω - l i ω) 2 P := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
      have hLm := (hL2' N hN).aestronglyMeasurable
      have e2 : (fun ω => T (Z ω) - l i ω) =
          (fun ω => T (Z ω) - L N i ω) + fun ω => L N i ω - l i ω := by
        funext ω; simp only [Pi.add_apply]; ring
      rw [e2]
      refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ le_rfl)
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hZa.sub hLm) (ae_of_all _ fun ω => ?_) 2
      simp only [Pi.sub_apply]
      rw [← hT N hN ω, ← map_sub, norm_sub_rev (f N ω)]
      exact T.le_opNorm _
    have hzero : eLpNorm (fun ω => T (Z ω) - l i ω) 2 P = 0 := by
      refine le_antisymm (ge_of_tendsto ?_ hbound) bot_le
      have h5 := (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖T‖) hZt
        (Or.inr ENNReal.ofReal_ne_top)).add hLt
      simpa using h5
    have h6 := (eLpNorm_eq_zero_iff two_ne_zero).1 hzero
    filter_upwards [h6] with ω hω
    exact sub_eq_zero.1 hω
  · have hN0 : (0 : ℝ) < N := lt_of_lt_of_le one_pos hN
    exact ((hfm N hN0).sub hZm).aestronglyMeasurable.enorm
  · have h5 : Tendsto (fun N => eLpNorm (f N - Z) 2 P ^ 2) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.pow (n := 2) hZt
      simpa using this
    refine h5.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
    have hN0 : (0 : ℝ) < N := lt_of_lt_of_le one_pos hN
    have hm := ((hfm N hN0).sub hZm).aestronglyMeasurable (μ := P)
    have := eLpNorm_nnreal_pow_eq_lintegral (μ := P) (f := f N - Z) (p := 2) two_ne_zero hm
    simpa using this

set_option backward.isDefEq.respectTransparency false in
theorem CT03_fixedT_holds : CT03_fixedT := by
  intro h1 h2 h9 h12 h15 h3 hcl ν hν s hs U hU χ hχ Ω _ P _ X F hin Xlim D v W hcon Wn hWn T hT
  let : MeasurableSpace (domainSobolevZero hs.le U →L[ℝ] ℝ) := borel _
  have : BorelSpace (domainSobolevZero hs.le U →L[ℝ] ℝ) := ⟨rfl⟩
  set j : ℝ → ℕ := fun N => ⌊T * N ^ 2⌋₊ with hj
  set σ : ℝ → Ω → Z4 → ℝ := fun N ω => coupledMasses ν N Wn ω with hσ
  set g : ℝ → Ω → Z4 → ℝ := fun N ω => centredOdometer ν (j N) (σ N ω) with hg
  set f : ℝ → Ω → domainSobolevZero hs.le U →L[ℝ] ℝ := fun N ω =>
    latticeDomainDual hs.le hU.1.2.1 hU.1.1.measurableSet N (g N ω) with hf
  set L : ℝ → (E4 → ℝ) → Ω → ℝ := fun N φ ω => latticePairing N (g N ω) φ with hL
  have hlim : ∀ φ : E4 → ℝ, IsTestFn U φ →
      MemLp (limitField ν P F Xlim W T φ) 2 P ∧ (∀ N : ℝ, 1 ≤ N → MemLp (L N φ) 2 P) ∧
      Tendsto (fun N => eLpNorm (fun ω => L N φ ω - limitField ν P F Xlim W T φ ω) 2 P)
        atTop (𝓝 0) := fun φ hφ =>
    hcl χ hχ Ω P X F hin Xlim D v W hcon Wn hWn ν hν T hT φ
      ⟨hφ.1, hφ.2.1, Set.subset_univ _⟩
  have hlaw : ∀ N : ℝ, 0 < N → Measurable (σ N) ∧ P.map (σ N) = massesLaw ν := fun N hN =>
    h2 Ω P Wn hWn.white ν hν N hN
  have hgm : ∀ N : ℝ, 0 < N → Measurable (g N) := fun N hN =>
    Measurable.of_eval fun x =>
      ((Sandpile.measurable_odometer _ x).comp (hlaw N hN).1).sub_const _
  have hfm : ∀ N : ℝ, 0 < N → StronglyMeasurable (f N) := by
    intro N hN
    obtain ⟨S, hS⟩ := CT03_fixedT_finite hs.le hU.1 N
    have e : f N = fun ω => ∑ x ∈ S, g N ω x •
        latticeDomainDual hs.le hU.1.2.1 hU.1.1.measurableSet N (Pi.single x 1) :=
      funext fun ω => hS _
    rw [e]
    exact Finset.stronglyMeasurable_fun_sum S fun x _ =>
      (((measurable_pi_apply x).comp (hgm N hN)).stronglyMeasurable).smul_const _
  -- the cut-off and the energy
  obtain ⟨cut, hcut, hcut1⟩ : ∃ cut : E4 → ℝ, IsTestFn Set.univ cut ∧ ∀ x ∈ U, cut x = 1 := by
    obtain ⟨R, hR⟩ := hU.1.2.1.exists_norm_le
    let b : ContDiffBump (0 : E4) :=
      ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
    refine ⟨b, ⟨b.contDiff, b.hasCompactSupport, Set.subset_univ _⟩, fun x hx => ?_⟩
    refine b.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR x hx).trans ((le_abs_self R).trans (by simp [b]))
  obtain ⟨B, hB⟩ := CT03_fixedT_energy h1 h9 h12 h15 h3 χ hχ ν T (s / 2) hν hT (by positivity)
    cut hcut
  set En : ℝ → Ω → ℝ≥0∞ := fun N ω => CT03_fixedT_E cut (s / 2) N (g N ω) with hEn
  set a : ℝ → Ω → ℝ := fun N ω => (En N ω ^ (1 / 2 : ℝ)).toReal with ha
  have ha0 : ∀ N ω, 0 ≤ a N ω := fun N ω => ENNReal.toReal_nonneg
  have hEm : ∀ N : ℝ, 0 < N → Measurable (En N) := fun N hN =>
    (CT03_fixedT_E_meas hcut _ _).comp (hgm N hN)
  have ham : ∀ N : ℝ, 0 < N → Measurable (a N) := fun N hN =>
    ((hEm N hN).pow_const _).ennreal_toReal
  have hgood : ∀ᶠ N : ℝ in atTop, 1 ≤ N ∧ (∫⁻ ω, En N ω ∂P) ≤ B := by
    filter_upwards [hB, eventually_ge_atTop (1 : ℝ)] with N hBN hN
    have hN0 : (0 : ℝ) < N := lt_of_lt_of_le one_pos hN
    refine ⟨hN, ?_⟩
    rw [← (hlaw N hN0).2, lintegral_map _ (hlaw N hN0).1] at hBN
    · exact hBN
    exact (CT03_fixedT_E_meas hcut _ _).comp
      (Measurable.of_eval fun x => (Sandpile.measurable_odometer _ x).sub_const _)
  set sB : ℝ≥0∞ := (B : ℝ≥0∞) ^ (1 / 2 : ℝ) with hsB
  have hsBtop : sB ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.coe_ne_top
  have haL : ∀ᶠ N : ℝ in atTop, eLpNorm (a N) 2 P ≤ sB := by
    filter_upwards [hgood] with N hN
    have hN0 : (0 : ℝ) < N := lt_of_lt_of_le one_pos hN.1
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (ham N hN0).aestronglyMeasurable, ENNReal.toReal_ofNat, hsB]
    refine ENNReal.rpow_le_rpow ((lintegral_mono fun ω => ?_).trans hN.2) (by norm_num)
    have h5 : ‖a N ω‖ₑ ≤ En N ω ^ (1 / 2 : ℝ) := by
      rw [Real.enorm_of_nonneg (ha0 N ω)]
      exact ENNReal.ofReal_toReal_le
    refine (ENNReal.rpow_le_rpow h5 zero_le_two).trans_eq ?_
    rw [← ENNReal.rpow_mul]
    norm_num
  have hfin : ∀ᶠ N : ℝ in atTop, ∀ᵐ ω ∂P,
      negSobolevNorm 4 (s / 2) U (L N · ω) ≤ ENNReal.ofReal (a N ω) := by
    filter_upwards [hgood] with N hN
    have hN0 : (0 : ℝ) < N := lt_of_lt_of_le one_pos hN.1
    filter_upwards [ae_lt_top (hEm N hN0) (ne_top_of_le_ne_top ENNReal.coe_ne_top hN.2)]
      with ω hω
    have h5 := negSobolevNorm_le_fourierNegEnergy 4 (s / 2) U cut (embed N (g N ω)) hcut hcut1
      fun φ hφ => CT03_fixedT_integrable N (g N ω) φ hφ
    rw [ha]
    dsimp only
    rw [ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hω.ne)]
    exact h5
  obtain ⟨C, hC, hcomp⟩ := CT03_fixedT_compact s hs U hU
  have hcompact : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (ψ : Fin n → testFnSubmodule U),
      (∀ᶠ N : ℝ in atTop, ∀ᵐ ω ∂P,
        ‖f N ω‖ ≤ C * ((∑ i, |L N (ψ i).1 ω|) + ε * a N ω)) ∧
      ∀ᶠ N : ℝ in atTop, ∀ᶠ M : ℝ in atTop, ∀ᵐ ω ∂P, ‖f N ω - f M ω‖ ≤
        C * ((∑ i, |L N (ψ i).1 ω - L M (ψ i).1 ω|) + ε * (a N ω + a M ω)) := by
    intro ε hε
    obtain ⟨n, ψ, hψ, hb⟩ := hcomp ε hε
    refine ⟨n, fun i => ⟨ψ i, hψ i⟩, ?_, ?_⟩
    · filter_upwards [hfin] with N h5
      filter_upwards [h5] with ω hω
      have h8 := hb N N (g N ω) 0 (a N ω) 0 (ha0 N ω) le_rfl hω
        (CT03_fixedT_zero N (s / 2) U).le
      have e0 : latticeDomainDual hs.le hU.1.2.1 hU.1.1.measurableSet N (0 : Z4 → ℝ) = 0 := by
        obtain ⟨S, hS⟩ := CT03_fixedT_finite hs.le hU.1 N
        rw [hS]; simp
      have e1 : ∀ φ : E4 → ℝ, latticePairing N (0 : Z4 → ℝ) φ = 0 := fun φ => by
        simp [latticePairing, embed]
      simp only [e0, e1, sub_zero, add_zero] at h8
      exact h8
    · filter_upwards [hfin] with N h5
      filter_upwards [hfin] with M h6
      filter_upwards [h5, h6] with ω h7 h8
      exact hb N M (g N ω) (g M ω) (a N ω) (a M ω) (ha0 N ω) (ha0 M ω) h7 h8
  obtain ⟨Z, hZm, hid, hdm, hdt⟩ :=
    CT03_fixedT_core (P := P) (E := domainSobolevZero hs.le U →L[ℝ] ℝ)
      (ι := testFnSubmodule U) f hfm (fun N φ ω => L N φ.1 ω)
      (fun φ => limitField ν P F Xlim W T φ.1) (fun φ => hlim φ.1 φ.2) a ha0
      (fun N hN => (ham N hN).aestronglyMeasurable) hsBtop haL hC hcompact
  refine ⟨Z, hZm.measurable, fun φ => ?_, hdm, hdt⟩
  exact hid (ContinuousLinearMap.apply ℝ ℝ (domainTestMapZero hs.le U φ)) φ fun N _ ω =>
    latticeDomainDual_test hs.le hU.1.2.1 hU.1.1.measurableSet N (g N ω) φ

#print axioms D4.CT03_fixedT_holds

end D4
