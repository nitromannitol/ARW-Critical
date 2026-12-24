/-
Q7, the cutoff (l.1798, 1531, 1558-1563 of the text): on tests of integral zero the law of
`W(T)` does not depend on `χ`.  On every space `∫ W(T) φ = ν_* (U_T(φ) - 𝒲(g_φ))`, where
`U_T(φ)` is the limit in `L²` of the discrete pairing of the white noise `𝒲`.  The joint law
of the discrete pairing and `𝒲(g_φ)` is that of a fixed function of a Gaussian family whose
covariances are integrals over `ℝ⁴`, hence the same on every space; so is its limit.
-/
import D4.Stage2.Large
import D4.Stage2.MeanTime
import D4.Proofs.Shared.Transfer
import D4.Proofs.Shared.PathLaw
import Sandpile.Support.LinStationary

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### The integral of `W(T)` against a test -/

/-- `∫ W(T) φ` through `U_T(φ)` and the noise at the potential of `φ`. -/
private lemma Q7_cutoff_rep {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : ℝ≥0 → E4 → Ω → ℝ} {F : E4 → Ω → ℝ}
    {Xlim : (E4 → ℝ) → Ω → ℝ} {D : ℕ → Ω → Measure E4} {v : ℕ → ℕ → Ω → ℝ → E4 → ℝ≥0∞}
    {W : ℝ → Ω → E4 → ℝ} (hc : IsConstruction P X F Xlim D v W) {T : ℝ} (hT : 0 < T)
    {Wbar : ℝ} (hmean : ∀ᵐ x : E4, ∫ ω, W T ω x ∂P = Wbar) {Wn : (E4 → ℝ) → Ω → ℝ}
    {φ g : E4 → ℝ} (hφ : IsTestFn Set.univ φ) (hφ0 : ∫ x, φ x = 0)
    (hnoise : ∀ᵐ ω ∂P, Xlim φ ω + ∫ x, F x ω * φ x = -(nuStar * Wn g ω)) :
    ∀ᵐ ω ∂P, ∫ x, W T ω x * φ x
      = nuStar * (limitField 1 P F Xlim W T φ ω - Wn g ω) := by
  have hν : nuStar ≠ 0 := by
    have : 0 < nuStar := by
      unfold nuStar
      exact div_pos Real.pi_pos (Real.sqrt_pos.2 (by norm_num))
    exact this.ne'
  obtain ⟨wA, h1, _⟩ := hc.limits T hT
  have hK : IsCompact (tsupport φ) := hφ.2.1
  have : IsFiniteMeasure (volume.restrict (tsupport φ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have h2 := ((h1 _ hK).2.2.1.integrable le_rfl).prod_right_ae
  have hφc : Continuous φ := hφ.1.continuous
  obtain ⟨C, hC⟩ := hφ.2.1.exists_bound_of_continuous hφc
  have hφi : Integrable φ := hφc.integrable_of_hasCompactSupport hφ.2.1
  filter_upwards [h2, hnoise] with ω hω hn
  have hWφ : Integrable fun x => W T ω x * φ x := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport φ)
      (Integrable.mul_bdd (c := C) hω hφc.aestronglyMeasurable
        (Eventually.of_forall hC)) fun x hx => ?_
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have h3 : ∫ x, (W T ω x - ∫ ω', W T ω' x ∂P) * φ x = ∫ x, W T ω x * φ x := by
    have e : ∫ x, (W T ω x - ∫ ω', W T ω' x ∂P) * φ x
        = ∫ x, (W T ω x * φ x - Wbar * φ x) := by
      refine integral_congr_ae (hmean.mono fun x hx => ?_)
      simp only [hx, sub_mul]
    rw [e, integral_sub hWφ (hφi.const_mul Wbar), integral_const_mul, hφ0, mul_zero, sub_zero]
  have h4 : limitPairing P F Xlim W T φ ω
      = (∫ x, W T ω x * φ x) + nuStar * Wn g ω := by
    unfold limitPairing
    rw [h3]
    linarith
  unfold limitField
  rw [h4]
  field_simp
  ring

/-! ### The joint law of the discrete pairing and the noise at the potentials -/

/-- The masses of (eq:common) from the values `z` of the noise at the cells. -/
private noncomputable def Q7_cutoff_masses {m : ℕ} (N : ℝ) (z : Sandpile.Site 4 ⊕ Fin m → ℝ) :
    Sandpile.Site 4 → ℝ :=
  fun x => 1 + 8 * (1 * N ^ 2 * z (Sum.inl x))

private lemma Q7_cutoff_measPairing (N : ℝ) (j : ℕ) {φ : E4 → ℝ} (hφ : Continuous φ) :
    Measurable fun σ : Sandpile.Site 4 → ℝ =>
      latticePairing N (centredOdometer 1 j σ) φ := by
  have h1 : Measurable fun q : (Sandpile.Site 4 → ℝ) × Sandpile.Site 4 =>
      centredOdometer 1 j q.1 q.2 :=
    measurable_from_prod_countable_left fun x =>
      (Sandpile.measurable_odometer j x).sub measurable_const
  have h2 : Measurable fun z : E4 => fun i => ⌊N * z i⌋ :=
    Measurable.of_eval fun i => Int.measurable_floor.comp
      (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i)).measurable
  have h3 : Measurable fun q : (Sandpile.Site 4 → ℝ) × E4 =>
      embed N (centredOdometer 1 j q.1) q.2 * φ q.2 :=
    (h1.comp (measurable_fst.prodMk (h2.comp measurable_snd))).mul
      (hφ.measurable.comp measurable_snd)
  exact (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure E4))
    h3.stronglyMeasurable).measurable

/-- The vector `(L_N(φ_i) - 𝒲(g_i))_i` as a function of the noise at the cells and at the
potentials. -/
private noncomputable def Q7_cutoff_fun {m : ℕ} (N : ℝ) (j : ℕ) (φ : Fin m → E4 → ℝ)
    (z : Sandpile.Site 4 ⊕ Fin m → ℝ) : Fin m → ℝ :=
  fun i => latticePairing N (centredOdometer 1 j (Q7_cutoff_masses N z)) (φ i) - z (Sum.inr i)

private lemma Q7_cutoff_measFun {m : ℕ} (N : ℝ) (j : ℕ) {φ : Fin m → E4 → ℝ}
    (hφ : ∀ i, Continuous (φ i)) : Measurable (Q7_cutoff_fun N j φ) := by
  have h : Measurable (Q7_cutoff_masses (m := m) N) :=
    Measurable.of_eval fun x =>
      (((measurable_pi_apply (Sum.inl x)).const_mul (1 * N ^ 2)).const_mul 8).const_add 1
  exact Measurable.of_eval fun i =>
    ((Q7_cutoff_measPairing N j (hφ i)).comp h).sub (measurable_pi_apply (Sum.inr i))

/-- The functions at which the noise is read: the cells and the potentials. -/
private noncomputable def Q7_cutoff_index {m : ℕ} (N : ℝ) (g : Fin m → E4 → ℝ) :
    Sandpile.Site 4 ⊕ Fin m → E4 → ℝ :=
  Sum.elim (fun x => (cellSet N x).indicator 1) g

private lemma Q7_cutoff_memIndex {m : ℕ} (N : ℝ) (hN : 0 < N) {g : Fin m → E4 → ℝ}
    (hg : ∀ i, MemLp (g i) 2 volume) (k : Sandpile.Site 4 ⊕ Fin m) :
    MemLp (Q7_cutoff_index N g k) 2 volume := by
  rcases k with x | i
  · have he : cellSet N x = WithLp.ofLp ⁻¹'
        Set.univ.pi fun i => Set.Ico ((x i : ℝ) / N) (((x i : ℝ) + 1) / N) := by
      ext z
      simp only [cellSet, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ico,
        Int.floor_eq_iff, div_le_iff₀ hN, lt_div_iff₀ hN, mul_comm N]
    have hm : MeasurableSet
        (Set.univ.pi fun i => Set.Ico ((x i : ℝ) / N) (((x i : ℝ) + 1) / N)) :=
      MeasurableSet.univ_pi fun i => measurableSet_Ico
    have hp := PiLp.volume_preserving_ofLp (Fin 4)
    refine memLp_indicator_const 2 (he ▸ hp.measurable hm) (1 : ℝ) (Or.inr ?_)
    rw [he, hp.measure_preimage hm.nullMeasurableSet, volume_pi_pi]
    exact ENNReal.prod_ne_top fun i _ => by
      rw [Real.volume_Ico]
      exact ENNReal.ofReal_ne_top
  · exact hg i

/-- The noise read at these functions has one law on all spaces. -/
private lemma Q7_cutoff_family {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {Wn : (E4 → ℝ) → Ω → ℝ} {Wn' : (E4 → ℝ) → Ω' → ℝ} (hW : IsWhiteNoise P Wn)
    (hW' : IsWhiteNoise P' Wn') {ι : Type} (f : ι → E4 → ℝ) (hf : ∀ k, MemLp (f k) 2 volume) :
    IdentDistrib (fun ω k => Wn (f k) ω) (fun ω k => Wn' (f k) ω) P P' := by
  have mX : AEMeasurable (fun ω k => Wn (f k) ω) P :=
    (Measurable.of_eval fun k => hW.measurable _ (hf k)).aemeasurable
  have mY : AEMeasurable (fun ω k => Wn' (f k) ω) P' :=
    (Measurable.of_eval fun k => hW'.measurable _ (hf k)).aemeasurable
  refine ⟨mX, mY, pathLaw_gauss_eq (X := fun k => Wn (f k)) (Y := fun k => Wn' (f k))
    (hW.gaussian.comp_right fun k => ⟨f k, hf k⟩)
    (hW'.gaussian.comp_right fun k => ⟨f k, hf k⟩) mX mY
    (fun k => hW.centred _ (hf k)) (fun k => hW'.centred _ (hf k)) fun k l => ?_⟩
  simp only [covariance, hW.centred _ (hf k), hW.centred _ (hf l), hW'.centred _ (hf k),
    hW'.centred _ (hf l), sub_zero]
  rw [hW.covariance _ _ (hf k) (hf l), hW'.covariance _ _ (hf k) (hf l)]

/-- The limit of `(L_N(φ_i) - 𝒲(g_i))_i` along `N = n + 1`, and its form. -/
private lemma Q7_cutoff_limit (hCL : CoupledL2) {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → E4 → Ω → ℝ} {F : E4 → Ω → ℝ} (hin : IsInput χ P X F)
    {Xlim : (E4 → ℝ) → Ω → ℝ} {D : ℕ → Ω → Measure E4} {v : ℕ → ℕ → Ω → ℝ → E4 → ℝ≥0∞}
    {W : ℝ → Ω → E4 → ℝ} (hc : IsConstruction P X F Xlim D v W) {Wn : (E4 → ℝ) → Ω → ℝ}
    (hN : IsNoise P F Xlim Wn) {T : ℝ} (hT : 0 < T) {m : ℕ} {φ g : Fin m → E4 → ℝ}
    (hφ : ∀ i, IsTestFn Set.univ (φ i)) (_hg : ∀ i, MemLp (g i) 2 volume) :
    TendstoInMeasure P
      (fun n : ℕ => fun ω => Q7_cutoff_fun ((n : ℝ) + 1) ⌊T * ((n : ℝ) + 1) ^ 2⌋₊ φ
        (fun k => Wn (Q7_cutoff_index ((n : ℝ) + 1) g k) ω)) atTop
      (fun ω i => limitField 1 P F Xlim W T (φ i) ω - Wn (g i) ω) := by
  refine Transfer_pi fun i => ?_
  have h := hCL χ hχ Ω P X F hin Xlim D v W hc Wn hN 1 one_pos T hT (φ i) (hφ i)
  have h1 : ∀ n : ℕ, (1 : ℝ) ≤ (n : ℝ) + 1 := fun n => by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero ?_
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  refine (h.2.2.comp hn).congr fun n => ?_
  refine eLpNorm_congr_ae (Eventually.of_forall fun ω => ?_)
  change _ = (latticePairing ((n : ℝ) + 1)
      (centredOdometer 1 ⌊T * ((n : ℝ) + 1) ^ 2⌋₊ (coupledMasses 1 ((n : ℝ) + 1) Wn ω)) (φ i)
    - Wn (g i) ω) - (limitField 1 P F Xlim W T (φ i) ω - Wn (g i) ω)
  ring

/-! ### The statement -/

theorem Q7_cutoff_holds (_h07 : H07_measurable) (_h04 : M04_properties) (hNE : NoiseExists)
    (hCL : CoupledL2) (_hct : CT02_cellLaw) (h1 : Q1_potential) (h2 : Q2_noise)
    (h3 : Q3_mean) : Q7_cutoff := by
  intro χ hχ χ' hχ' Ω _ P _ X F hin Xlim D v W hc Ω' _ P' _ X' F' hin' Xlim' D' v' W' hc'
    T hT m φ hφ hφ0
  obtain ⟨Wn, hN⟩ := hNE χ hχ Ω P X F hin Xlim D v W hc
  obtain ⟨Wn', hN'⟩ := hNE χ' hχ' Ω' P' X' F' hin' Xlim' D' v' W' hc'
  choose g hg hpot _ using fun i => h1 (φ i) (hφ i) (hφ0 i)
  obtain ⟨Wbar, hbar⟩ := h3 χ hχ Ω P X F hin Xlim D v W hc T hT
  obtain ⟨Wbar', hbar'⟩ := h3 χ' hχ' Ω' P' X' F' hin' Xlim' D' v' W' hc' T hT
  -- the limits have one law
  have hlaw : IdentDistrib
      (fun ω i => limitField 1 P F Xlim W T (φ i) ω - Wn (g i) ω)
      (fun ω i => limitField 1 P' F' Xlim' W' T (φ i) ω - Wn' (g i) ω) P P' := by
    refine Transfer_identLimit (Q7_cutoff_limit hCL hχ hin hc hN hT hφ hg)
      (Q7_cutoff_limit hCL hχ' hin' hc' hN' hT hφ hg) fun n => ?_
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact (Q7_cutoff_family hN.white hN'.white (Q7_cutoff_index ((n : ℝ) + 1) g)
      (Q7_cutoff_memIndex _ hn hg)).comp
      (Q7_cutoff_measFun _ _ fun i => (hφ i).1.continuous)
  have hsmul := hlaw.comp (u := fun z : Fin m → ℝ => fun i => nuStar * z i)
    (Measurable.of_eval fun i =>
      (measurable_const.mul (measurable_pi_apply (X := fun _ : Fin m => ℝ) i) :
        Measurable fun z : Fin m → ℝ => nuStar * z i))
  have hrep : (fun ω i => nuStar * (limitField 1 P F Xlim W T (φ i) ω - Wn (g i) ω))
      =ᵐ[P] fun ω i => ∫ x, W T ω x * φ i x := by
    have h : ∀ᵐ ω ∂P, ∀ i, ∫ x, W T ω x * φ i x
        = nuStar * (limitField 1 P F Xlim W T (φ i) ω - Wn (g i) ω) :=
      ae_all_iff.2 fun i => Q7_cutoff_rep P hc hT hbar (hφ i) (hφ0 i)
        (h2 χ hχ Ω P X F hin Xlim hc.scaleLimit Wn hN (φ i) (hφ i) (hφ0 i) (g i) (hg i)
          (hpot i))
    exact h.mono fun ω hω => funext fun i => (hω i).symm
  have hrep' : (fun ω i => nuStar * (limitField 1 P' F' Xlim' W' T (φ i) ω - Wn' (g i) ω))
      =ᵐ[P'] fun ω i => ∫ x, W' T ω x * φ i x := by
    have h : ∀ᵐ ω ∂P', ∀ i, ∫ x, W' T ω x * φ i x
        = nuStar * (limitField 1 P' F' Xlim' W' T (φ i) ω - Wn' (g i) ω) :=
      ae_all_iff.2 fun i => Q7_cutoff_rep P' hc' hT hbar' (hφ i) (hφ0 i)
        (h2 χ' hχ' Ω' P' X' F' hin' Xlim' hc'.scaleLimit Wn' hN' (φ i) (hφ i) (hφ0 i) (g i)
          (hg i) (hpot i))
    exact h.mono fun ω hω => funext fun i => (hω i).symm
  have ha : AEMeasurable (fun ω i => nuStar * (limitField 1 P F Xlim W T (φ i) ω
      - Wn (g i) ω)) P := hsmul.aemeasurable_fst
  have ha' : AEMeasurable (fun ω i => nuStar * (limitField 1 P' F' Xlim' W' T (φ i) ω
      - Wn' (g i) ω)) P' := hsmul.aemeasurable_snd
  exact (IdentDistrib.of_ae_eq ha hrep).symm.trans
    (hsmul.trans (IdentDistrib.of_ae_eq ha' hrep'))

end D4

#print axioms D4.Q7_cutoff_holds
