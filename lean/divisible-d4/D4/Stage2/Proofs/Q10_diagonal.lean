/- Q10, eq:diagonal (l.1933-1940): tested convergence, tightness in `H^{-s}(U)`, and a
term that tends to zero in probability. -/
import D4.Stage2.Proofs.Shared.DualField
import Sandpile.Continuum.DomainSobolev.Comparison
import Sandpile.Continuum.DomainSobolev.DualCompactness
import Mathlib.MeasureTheory.Measure.Portmanteau

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false

private lemma Q10_diagonal_smul {s : ℝ} (hs : 0 ≤ s) {U : Set E4}
    (hUb : Bornology.IsBounded U) (hUm : MeasurableSet U) (R c : ℝ) (f : Z4 → ℝ) :
    latticeDomainDual hs hUb hUm R (fun x => c * f x) =
      c • latticeDomainDual hs hUb hUm R f := by
  ext u
  simp only [smul_apply, smul_eq_mul, latticeDomainDual_apply_eq_integral]
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    simp only [embed, mul_assoc])

/-- A test with `H^s` norm at most one has norm at most one in `H_0^s(U)`. -/
private lemma Q10_diagonal_testNorm {s : ℝ} (hs : 0 ≤ s) {U : Set E4}
    (φ : testFnSubmodule U) (h : sobolevNormSq 4 s φ.1 ≤ 1) :
    ‖domainTestMapZero hs U φ‖ ≤ 1 := by
  have h1 : ‖domainTestMapZero hs U φ‖
      = ‖domainQuotientMap hs U (realWeightedFourierTestMap hs U φ)‖ := rfl
  have h2 : ‖realWeightedFourierTestMap hs U φ‖ ^ 2 ≤ 1 := by
    rw [realWeightedFourierTestMap_norm_sq]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h)
  have h3 : ‖realWeightedFourierTestMap hs U φ‖ ≤ 1 := by
    nlinarith [norm_nonneg (realWeightedFourierTestMap hs U φ)]
  rw [h1]
  exact (domainQuotientMap_norm_le hs U _).trans h3

/-- Balls of the dual at half the order have compact closure in the dual at order `s`. -/
private lemma Q10_diagonal_compact {s : ℝ} (hs : 0 < s) {U : Set E4}
    (hU : IsSmoothDomain U) (R : ℝ) (hR : 0 < R) :
    IsCompact (closure (rawDualBall hs.le U (s / 2) R)) := by
  have hUo : IsOpen U := hU.1.1
  have hUb : Bornology.IsBounded U := hU.1.2.1
  have hne : (Uᶜ).Nonempty := by
    refine Set.nonempty_compl.2 fun h => ?_
    rw [h] at hUb
    exact NormedSpace.unbounded_univ ℝ E4 hUb
  have hgraph : ∀ p ∈ frontier U, Nonempty (LocalBoundaryGraph (Space 3) E4 U p) := by
    intro p hp
    obtain ⟨G⟩ := hU.2 p hp
    exact G.nonempty_localBoundaryGraph
  obtain ⟨t, hat, _, C, hC, hcmp⟩ :=
    exists_globalTestNorm_le_domain_at_intermediate_order (d := 4) (by norm_num) hUo hUb hne
      hgraph (a := s / 2) (s := s) (by linarith) (by linarith)
  exact isCompact_closure_rawDualBall hs.le U hU.1 hat C hC hcmp R hR

/-- A functional bounded on `H_0^{s/2}` lies in a raw ball of the dual of `H_0^s`. -/
private lemma Q10_diagonal_mem {s : ℝ} (hs : 0 ≤ s) (hs2 : 0 ≤ s / 2) {U : Set E4}
    (Z : domainSobolevZero hs U →L[ℝ] ℝ) (V : domainSobolevZero hs2 U →L[ℝ] ℝ)
    (c M : ℝ) (hc : 0 ≤ c) (hM : 0 ≤ M) (hV : ‖V‖ ≤ M)
    (h : ∀ φ : testFnSubmodule U,
      Z (domainTestMapZero hs U φ) = c * V (domainTestMapZero hs2 U φ)) :
    Z ∈ rawDualBall hs U (s / 2) (c * M + 1) := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (p := testFnSubmodule U)
    (Z.toLinearMap.comp (domainTestMapZero hs U))
  have hg' : ∀ φ : testFnSubmodule U, g φ.1 = Z (domainTestMapZero hs U φ) := fun φ =>
    LinearMap.congr_fun hg φ
  refine ⟨g, hg', ?_⟩
  unfold negSobolevNorm
  refine sSup_le ?_
  rintro v ⟨φ, hφ, hn, rfl⟩
  refine ENNReal.ofReal_le_ofReal ?_
  let ψ : testFnSubmodule U := ⟨φ, hφ⟩
  have e : g φ = c * V (domainTestMapZero hs2 U ψ) := (hg' ψ).trans (h ψ)
  have h1 : |V (domainTestMapZero hs2 U ψ)| ≤ M := by
    have := V.le_opNorm (domainTestMapZero hs2 U ψ)
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    have := mul_le_mul hV (Q10_diagonal_testNorm hs2 ψ hn) (norm_nonneg _) hM
    simpa using this
  rw [e, abs_mul, abs_of_nonneg hc]
  nlinarith [mul_le_mul_of_nonneg_left h1 hc]

/-- A difference that tends to zero in probability does not change the weak limit,
also when the probability space depends on the index. -/
private lemma Q10_diagonal_slutsky {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k))
    [∀ k, IsProbabilityMeasure (P k)] (X Y : ∀ k, Ω k → E)
    (hX : ∀ k, AEMeasurable (X k) (P k)) (hY : ∀ k, AEMeasurable (Y k) (P k))
    (μX μY : ℕ → ProbabilityMeasure E) (μ : ProbabilityMeasure E)
    (eX : ∀ k, (μX k : Measure E) = (P k).map (X k))
    (eY : ∀ k, (μY k : Measure E) = (P k).map (Y k))
    (hlim : Tendsto μX atTop (𝓝 μ))
    (hsmall : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k => (P k).real {ω | ε < ‖Y k ω - X k ω‖}) atTop (𝓝 0)) :
    Tendsto μY atTop (𝓝 μ) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  intro f ⟨C, hC⟩ ⟨L, hL⟩
  have hX' := (tendsto_iff_forall_lipschitz_integral_tendsto.1 hlim) f ⟨C, hC⟩ ⟨L, hL⟩
  have hC0 : 0 ≤ C := dist_nonneg.trans (hC 0 0)
  have hfc : Continuous f := hL.continuous
  have hfb : ∀ x, ‖f x‖ ≤ ‖f 0‖ + C := by
    intro x
    have h1 := norm_le_norm_add_norm_sub (f 0) (f x)
    have h2 : ‖f 0 - f x‖ ≤ C := by rw [← dist_eq_norm]; exact hC _ _
    linarith
  have hint : ∀ k (Z : Ω k → E), AEMeasurable Z (P k) →
      Integrable (fun ω => f (Z ω)) (P k) := fun k Z hZ =>
    Integrable.of_bound (hfc.measurable.comp_aemeasurable hZ).aestronglyMeasurable (‖f 0‖ + C)
      (Filter.Eventually.of_forall fun ω => hfb _)
  have hmap : ∀ k (Z : Ω k → E), AEMeasurable Z (P k) →
      ∫ x, f x ∂((P k).map Z) = ∫ ω, f (Z ω) ∂(P k) := fun k Z hZ =>
    integral_map hZ hfc.aestronglyMeasurable
  have hdiff : Tendsto (fun k => (∫ x, f x ∂(μY k : Measure E)) -
      ∫ x, f x ∂(μX k : Measure E)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    have hε : 0 < η / (2 * (L + 1)) := by positivity
    have h0 := (hsmall _ hε).const_mul C
    rw [mul_zero] at h0
    filter_upwards [h0.eventually (gt_mem_nhds (half_pos hη))] with k hk
    set ε := η / (2 * (L + 1)) with hεdef
    have hD : AEMeasurable (fun ω => ‖Y k ω - X k ω‖) (P k) := ((hY k).sub (hX k)).norm
    set B : Set (Ω k) := toMeasurable (P k) {ω | ε < ‖Y k ω - X k ω‖} with hB
    have hBm : MeasurableSet B := measurableSet_toMeasurable _ _
    have hBr : (P k).real B = (P k).real {ω | ε < ‖Y k ω - X k ω‖} := by
      simp only [Measure.real, hB, measure_toMeasurable]
    have hpt : ∀ ω, ‖f (Y k ω) - f (X k ω)‖ ≤ L * ε + B.indicator (fun _ => C) ω := by
      intro ω
      have hLε : 0 ≤ (L : ℝ) * ε := mul_nonneg L.coe_nonneg hε.le
      by_cases hω : ω ∈ B
      · rw [Set.indicator_of_mem hω, ← dist_eq_norm]
        exact (hC _ _).trans (le_add_of_nonneg_left hLε)
      · rw [Set.indicator_of_notMem hω, add_zero]
        have h1 : ‖Y k ω - X k ω‖ ≤ ε :=
          not_lt.1 fun h => hω (subset_toMeasurable _ _ h)
        rw [← dist_eq_norm]
        refine (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
        rwa [dist_eq_norm]
    have hb : ‖∫ ω, (f (Y k ω) - f (X k ω)) ∂(P k)‖ ≤ L * ε + C * (P k).real B := by
      have hi : Integrable (fun ω => L * ε + B.indicator (fun _ => C) ω) (P k) :=
        (integrable_const _).add ((integrable_const C).indicator hBm)
      refine (norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall hpt)).trans
        (le_of_eq ?_)
      rw [integral_add (integrable_const _) ((integrable_const C).indicator hBm),
        integral_indicator_const _ hBm, integral_const]
      simp [mul_comm]
    rw [dist_zero_right, eY, eX, hmap k _ (hY k), hmap k _ (hX k),
      ← integral_sub (hint k _ (hY k)) (hint k _ (hX k))]
    refine lt_of_le_of_lt hb ?_
    rw [hBr]
    have h1 : (L : ℝ) * ε ≤ η / 2 := by
      have h2 : (L + 1 : ℝ) * ε = η / 2 := by
        rw [hεdef]
        have : (L : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      nlinarith [hε.le]
    linarith
  have := hdiff.add hX'
  simpa using this

/-- Markov's inequality for the part of the field that tends to zero. -/
private lemma Q10_diagonal_markov {s : ℝ} (hs : 0 ≤ s) {U : Set E4}
    (hUb : Bornology.IsBounded U) (hUm : MeasurableSet U) (w : testFnSubmodule U)
    (hw1 : ∫ x in U, w.1 x = 1)
    (proj : (domainSobolevZero hs U →L[ℝ] ℝ) →L[ℝ] (domainSobolevZero hs U →L[ℝ] ℝ))
    (hp : IsOmegaProj hs U w proj)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℝ) (S : Ω → Z4 → ℝ) (b ε : ℝ) (hε : 0 < ε) (hb : 0 ≤ b)
    (hd : MemLp (fun q : Ω × E4 => embed N (S q.1) q.2 -
      ∫ y in U, embed N (S q.1) y * w.1 y) 2 (P.prod (volume.restrict U)))
    (hdn : eLpNorm (fun q : Ω × E4 => embed N (S q.1) q.2 -
      ∫ y in U, embed N (S q.1) y * w.1 y) 2 (P.prod (volume.restrict U)) ≤
        ENNReal.ofReal b) :
    P.real {ω | ε < ‖proj (latticeDomainDual hs hUb hUm N (S ω))‖} ≤
      (b * (‖proj‖ + 1) / ε) ^ 2 := by
  set d : Ω × E4 → ℝ := fun q => embed N (S q.1) q.2 - ∫ y in U, embed N (S q.1) y * w.1 y
    with hddef
  set K := ‖proj‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  have hfin : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  have hdm : AEMeasurable (fun q => ‖d q‖ₑ ^ (2 : ℝ)) (P.prod (volume.restrict U)) :=
    hd.aestronglyMeasurable.enorm.pow_const _
  have hinner : AEMeasurable (fun ω => ∫⁻ y, ‖d (ω, y)‖ₑ ^ (2 : ℝ) ∂(volume.restrict U)) P :=
    hdm.lintegral_prod_right'
  have htot : ∫⁻ ω, ∫⁻ y, ‖d (ω, y)‖ₑ ^ (2 : ℝ) ∂(volume.restrict U) ∂P ≤
      ENNReal.ofReal (b ^ 2) := by
    rw [← lintegral_prod _ hdm]
    have h1 := eLpNorm_nnreal_pow_eq_lintegral (μ := P.prod (volume.restrict U)) (f := d)
      (p := 2) two_ne_zero hd.aestronglyMeasurable
    have h2 : (eLpNorm d 2 (P.prod (volume.restrict U))) ^ (2 : ℝ) =
        ∫⁻ q, ‖d q‖ₑ ^ (2 : ℝ) ∂(P.prod (volume.restrict U)) := by
      simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat] at h1
      exact h1
    rw [← h2, ENNReal.ofReal_pow hb, ← ENNReal.rpow_natCast, Nat.cast_ofNat]
    exact ENNReal.rpow_le_rpow hdn (by norm_num)
  have hsub : {ω | ε < ‖proj (latticeDomainDual hs hUb hUm N (S ω))‖} ⊆
      {ω | ENNReal.ofReal ((ε / K) ^ 2) ≤
        ∫⁻ y, ‖d (ω, y)‖ₑ ^ (2 : ℝ) ∂(volume.restrict U)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    set κ := ∫ y in U, embed N (S ω) y * w.1 y with hκ
    have hmem : MemLp (embed N (fun x => S ω x - κ)) 2 (volume.restrict U) :=
      memLp_embed_restrict hUb hUm N _
    have hz : proj (latticeDomainDual hs hUb hUm N (S ω)) =
        proj (latticeDomainDual hs hUb hUm N (fun x => S ω x - κ)) := by
      rw [latticeDomainDual_sub, map_sub,
        IsOmegaProj.eq_omegaProj hs hUb hUm hp, omegaProj_const hs hUb hUm hw1, sub_zero]
    set J := ∫ x in U, embed N (fun x => S ω x - κ) x ^ 2 with hJ
    have hJ0 : 0 ≤ J := integral_nonneg fun x => sq_nonneg _
    have h1 : ε ^ 2 ≤ K ^ 2 * J := by
      have h2 : ε ≤ K * ‖latticeDomainDual hs hUb hUm N (fun x => S ω x - κ)‖ := by
        rw [hz] at hω
        refine hω.le.trans ((proj.le_opNorm _).trans ?_)
        exact mul_le_mul_of_nonneg_right (by rw [hK]; linarith) (norm_nonneg _)
      have h3 := pow_le_pow_left₀ hε.le h2 2
      rw [mul_pow] at h3
      exact h3.trans (mul_le_mul_of_nonneg_left
        (norm_latticeDomainDual_sq_le hs hUb hUm N _) (sq_nonneg _))
    have h4 : (ε / K) ^ 2 ≤ J := by
      rw [div_pow, div_le_iff₀ (by positivity), mul_comm]
      exact h1
    have h5 : ∫⁻ y, ‖d (ω, y)‖ₑ ^ (2 : ℝ) ∂(volume.restrict U) = ENNReal.ofReal J := by
      rw [hJ, ofReal_integral_eq_lintegral_ofReal hmem.integrable_sq
        (Filter.Eventually.of_forall fun x => sq_nonneg _)]
      refine lintegral_congr fun y => ?_
      have e : d (ω, y) = embed N (fun x => S ω x - κ) y := rfl
      rw [e, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
        (by norm_num), Real.rpow_two, sq_abs]
    rw [h5]
    exact ENNReal.ofReal_le_ofReal h4
  have hmk := mul_meas_ge_le_lintegral₀ hinner (ENNReal.ofReal ((ε / K) ^ 2))
  have h6 : ENNReal.ofReal ((ε / K) ^ 2) *
      P {ω | ε < ‖proj (latticeDomainDual hs hUb hUm N (S ω))‖} ≤ ENNReal.ofReal (b ^ 2) :=
    (mul_le_mul' le_rfl (measure_mono hsub)).trans (hmk.trans htot)
  have h7 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h6
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (sq_nonneg _)] at h7
  have h8 : (b * K / ε) ^ 2 = b ^ 2 / (ε / K) ^ 2 := by
    field_simp
  rw [h8, le_div_iff₀ (by positivity), mul_comm]
  exact h7

theorem Q10_diagonal_holds (s09 : S09_latticeInput) (s15 : S15_representation)
    (q7 : Q7_lattice) (q8t : Q8_tight) (q8d : Q8_tested) (q10p : Q10_proj) :
    Q10_diagonal := by
  intro χ hχ Ω _ P _ X F hin Xlim hX ν hν s hs U hU w hw j hj proj hp Γ hΓm hΓ
  let : MeasurableSpace (domainSobolevZero hs.le U →L[ℝ] ℝ) := borel _
  have : BorelSpace (domainSobolevZero hs.le U →L[ℝ] ℝ) := ⟨rfl⟩
  let : MeasurableSpace (domainSobolevZero hs.le U) := borel _
  have : BorelSpace (domainSobolevZero hs.le U) := ⟨rfl⟩
  have : SecondCountableTopology (domainSobolevZero hs.le U →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ (domainSobolevZero hs.le U)).symm.toHomeomorph
      |>.secondCountableTopology
  have hUb : Bornology.IsBounded U := hU.1.2.1
  have hUm : MeasurableSet U := hU.1.1.measurableSet
  have hw1 : ∫ x in U, w.1 x = 1 := hw.2.2
  set c : ℝ := ν / nuStar with hcdef
  have hstar : 0 < nuStar := by unfold nuStar; positivity
  have hc : 0 < c := div_pos hν hstar
  set L : ℝ → (Z4 → ℝ) → (domainSobolevZero hs.le U →L[ℝ] ℝ) :=
    fun N => latticeDomainDual hs.le hUb hUm N with hL
  have hLm : ∀ N, Measurable (L N) := fun N => measurable_latticeDomainDual hs.le hUb hUm N
  have hprojm : Measurable proj := proj.continuous.measurable
  have hcen : ∀ (N : ℝ) (n : ℕ), Measurable fun σ => centredOdometer ν n σ := fun N n =>
    Measurable.of_eval fun x => (Sandpile.measurable_odometer _ x).sub measurable_const
  have hVm : ∀ N : ℝ, Measurable fun σ => proj (stepField hs.le hU.1 ν N (j N) σ) := fun N =>
    hprojm.comp ((hLm N).comp (hcen N (j N)))
  refine ⟨fun N => (hVm N).aemeasurable, hΓm.aemeasurable, ?_⟩
  refine tendsto_of_seq_tendsto fun Nk hNk => ?_
  -- lattice inputs along the sequence
  set M : ℕ → ℝ := fun k => max (Nk k) 1 with hMdef
  have hM1 : ∀ k, 1 ≤ M k := fun k => le_max_right _ _
  have hMev : ∀ᶠ k in atTop, M k = Nk k := by
    filter_upwards [hNk.eventually_ge_atTop 1] with k hk
    exact max_eq_left hk
  have hMt : Tendsto M atTop atTop := tendsto_atTop_mono (fun k => le_max_left _ _) hNk
  choose Ωk mΩ Pk hPk h Fl hlat using fun k => s09 χ hχ (M k) (hM1 k)
  set Y : ∀ k, Ωk k → Z4 → ℝ := fun k ω => YN χ (M k) (h k) (Fl k) ω with hY
  have hYm : ∀ k, Measurable (Y k) := fun k =>
    Measurable.of_eval fun x => ((hlat k).measurable_h _ x).add ((hlat k).measurable_F x)
  set S : ∀ k, Ωk k → Z4 → ℝ := fun k ω => Sval (Y k ω) (j (M k)) with hS
  set B : ∀ k, Ωk k → (domainSobolevZero hs.le U →L[ℝ] ℝ) :=
    fun k ω => proj (L (M k) (Y k ω)) with hB
  set D : ∀ k, Ωk k → (domainSobolevZero hs.le U →L[ℝ] ℝ) :=
    fun k ω => proj (L (M k) (fun x => S k ω x - Y k ω x)) with hD
  have hBm : ∀ k, Measurable (B k) := fun k => hprojm.comp ((hLm _).comp (hYm k))
  -- the representation
  have hrep : ∀ k, IdentDistrib
      (fun σ => proj (stepField hs.le hU.1 ν (M k) (j (M k)) σ))
      (fun ω => c • D k ω) (massesLaw ν) (Pk k) := by
    intro k
    set G : (Z4 → ℝ) → (domainSobolevZero hs.le U →L[ℝ] ℝ) := fun u => proj (L (M k) u) with hG
    have hGm : Measurable G := hprojm.comp (hLm _)
    have h1 := (s15 χ hχ (M k) (hM1 k) (Ωk k) (Pk k) (h k) (Fl k) (hlat k) ν hν (j (M k))).comp hGm
    have e1 : (G ∘ fun σ x => Sandpile.odometer σ (j (M k)) x) =
        fun σ => proj (stepField hs.le hU.1 ν (M k) (j (M k)) σ) := by
      funext σ
      have e : proj (stepField hs.le hU.1 ν (M k) (j (M k)) σ) =
          proj (L (M k) fun x => Sandpile.odometer σ (j (M k)) x) -
            proj (L (M k) fun _ => Sandpile.meanOdometer (massesLaw ν) (j (M k))) := by
        rw [← map_sub]
        exact congrArg proj (latticeDomainDual_sub hs.le hUb hUm (M k)
          (fun x => Sandpile.odometer σ (j (M k)) x)
          (fun _ => Sandpile.meanOdometer (massesLaw ν) (j (M k))))
      have e0 : proj (L (M k) fun _ => Sandpile.meanOdometer (massesLaw ν) (j (M k))) = 0 := by
        rw [IsOmegaProj.eq_omegaProj hs.le hUb hUm hp]
        exact omegaProj_const hs.le hUb hUm hw1 _ _
      rw [e, e0, sub_zero]
      rfl
    have e2 : (G ∘ fun ω x => ν / nuStar *
        (Sval (YN χ (M k) (h k) (Fl k) ω) (j (M k)) x - YN χ (M k) (h k) (Fl k) ω x)) =
        fun ω => c • D k ω := by
      funext ω
      change proj (L (M k) (fun x => c * (S k ω x - Y k ω x))) =
        c • proj (L (M k) (fun x => S k ω x - Y k ω x))
      rw [← map_smul]
      exact congrArg proj (Q10_diagonal_smul hs.le hUb hUm (M k) c
        (fun x => S k ω x - Y k ω x))
    rw [e1, e2] at h1
    exact h1
  have hcDm : ∀ k, AEMeasurable (fun ω => c • D k ω) (Pk k) := fun k => (hrep k).aemeasurable_snd
  have hXm : ∀ k, AEMeasurable (fun ω => (-c) • B k ω) (Pk k) := fun k =>
    ((hBm k).const_smul (-c)).aemeasurable
  -- the part that tends to zero
  have hADB : ∀ k ω, D k ω + B k ω = proj (L (M k) (S k ω)) := by
    intro k ω
    change proj (L (M k) (fun x => S k ω x - Y k ω x)) + proj (L (M k) (Y k ω)) =
      proj (L (M k) (S k ω))
    rw [← map_add]
    refine congrArg proj ?_
    have e : L (M k) (fun x => S k ω x - Y k ω x) = L (M k) (S k ω) - L (M k) (Y k ω) :=
      latticeDomainDual_sub hs.le hUb hUm (M k) (S k ω) (Y k ω)
    rw [e, sub_add_cancel]
  have hA : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k => (Pk k).real {ω | ε < ‖proj (L (M k) (S k ω))‖}) atTop (𝓝 0) := by
    intro ε hε
    obtain ⟨C, hC⟩ := q7 χ hχ U hU w.1 hw
    have hq : Tendsto (fun N : ℝ => max C 0 * (N ^ 2 / (j N : ℝ)) ^ (1 / 5 : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℝ => N ^ 2 / (j N : ℝ)) atTop (𝓝 0) := by
        have := hj.inv_tendsto_atTop
        refine this.congr fun N => ?_
        simp [inv_div]
      have h2 := (h1.rpow_const (p := 1 / 5) (Or.inr (by norm_num))).const_mul (max C 0)
      rwa [Real.zero_rpow (by norm_num), mul_zero] at h2
    have hbound : Tendsto (fun k => (max C 0 * (M k ^ 2 / (j (M k) : ℝ)) ^ (1 / 5 : ℝ) *
        (‖proj‖ + 1) / ε) ^ 2) atTop (𝓝 0) := by
      have := (((hq.comp hMt).mul_const (‖proj‖ + 1)).div_const ε).pow 2
      simpa [Function.comp_def] using this
    have hlarge : ∀ᶠ N : ℝ in atTop, 64 * N ^ 2 ≤ (j N : ℝ) := by
      filter_upwards [hj.eventually_ge_atTop 64, eventually_gt_atTop 0] with N h1 h2
      rwa [le_div_iff₀ (by positivity)] at h1
    refine squeeze_zero' (Filter.Eventually.of_forall fun k => measureReal_nonneg) ?_ hbound
    filter_upwards [hMt.eventually hC, hMt.eventually hlarge] with k hk hjk
    obtain ⟨hd, hdn⟩ := hk (Ωk k) (Pk k) (h k) (Fl k) (hlat k) (j (M k)) hjk
    refine Q10_diagonal_markov hs.le hUb hUm w hw1 proj hp (Pk k) (M k) (S k) _ ε hε
      (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)) hd
      (hdn.trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
  -- the laws of the scenery part
  set μX : ℕ → ProbabilityMeasure (domainSobolevZero hs.le U →L[ℝ] ℝ) :=
    fun k => ⟨(Pk k).map fun ω => (-c) • B k ω, inferInstance⟩ with hμX
  have hevm : ∀ v : domainSobolevZero hs.le U,
      Measurable fun Z : domainSobolevZero hs.le U →L[ℝ] ℝ => Z v := fun v =>
    (continuous_eval_const v).measurable
  set Q : domainSobolevZero hs.le U → ProbabilityMeasure ℝ :=
    fun v => ⟨P.map fun ω => Γ ω v, inferInstance⟩ with hQ
  set T := Set.range (domainTestMapZero hs.le U) with hT
  have hTd : Dense T := domainTestMapZero_denseRange hs.le U
  -- tested convergence
  have htest : ∀ v ∈ T, Tendsto (fun k => (μX k).map
      (fun Z : domainSobolevZero hs.le U →L[ℝ] ℝ => Z v)) atTop (𝓝 (Q v)) := by
    rintro _ ⟨φ, rfl⟩
    set φ' : testFnSubmodule U := φ - (∫ y in U, φ.1 y) • w with hφ'
    have hφ'fun : φ'.1 = fun x => φ.1 x - w.1 x * ∫ y in U, φ.1 y := by
      funext x
      change φ.1 x - (∫ y in U, φ.1 y) * w.1 x = _
      ring
    have hfull : ∀ ψ : testFnSubmodule U, ∫ x, ψ.1 x = ∫ x in U, ψ.1 x := fun ψ =>
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        image_eq_zero_of_notMem_tsupport fun h => hx (ψ.property.2.2 h)).symm
    have h0 : ∫ x, φ'.1 x = 0 := by
      have hi : ∀ ψ : testFnSubmodule U, Integrable ψ.1 := fun ψ =>
        ψ.property.1.continuous.integrable_of_hasCompactSupport ψ.property.2.1
      simp only [hφ'fun]
      rw [integral_sub (hi φ) ((hi w).mul_const _), integral_mul_const, hfull w, hw1,
        hfull φ, one_mul, sub_self]
    have huniv : IsTestFn Set.univ φ'.1 :=
      ⟨φ'.property.1, φ'.property.2.1, Set.subset_univ _⟩
    have hev : ∀ k ω, B k ω (domainTestMapZero hs.le U φ) = latticePairing (M k) (Y k ω) φ'.1 := by
      intro k ω
      change proj (L (M k) (Y k ω)) (domainTestMapZero hs.le U φ) = _
      rw [hp, ← latticeDomainDual_test hs.le hUb hUm (M k) (Y k ω) φ', hφ']
      simp only [hL, map_sub, map_smul]
    have hΓv : (fun ω => Γ ω (domainTestMapZero hs.le U φ)) =ᵐ[P]
        fun ω => (-c) * (Xlim φ'.1 ω + ∫ x, F x ω * φ'.1 x) := by
      filter_upwards [hΓ φ] with ω hω
      rw [hω, hφ'fun]
      rfl
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro g
    let f : BoundedContinuousFunction (Fin 1 → ℝ) ℝ :=
      g.compContinuous ⟨fun x => (-c) * x 0, continuous_const.mul (continuous_apply 0)⟩
    have hQg : ∫ x, g x ∂(Q (domainTestMapZero hs.le U φ) : Measure ℝ) =
        ∫ ω, f (fun _ => Xlim φ'.1 ω + ∫ x, F x ω * φ'.1 x) ∂P := by
      change ∫ x, g x ∂(P.map fun ω => Γ ω (domainTestMapZero hs.le U φ)) = _
      have hm : AEMeasurable (fun ω => Γ ω (domainTestMapZero hs.le U φ)) P :=
        ((hevm _).comp hΓm).aemeasurable
      rw [integral_map hm g.continuous.aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [hΓv] with ω hω
      rw [hω]
      rfl
    have hPg : ∀ k, ∫ x, g x ∂(((μX k).map
        (fun Z : domainSobolevZero hs.le U →L[ℝ] ℝ => Z (domainTestMapZero hs.le U φ))) :
          Measure ℝ) = ∫ ω, f (fun _ => latticePairing (M k) (Y k ω) φ'.1) ∂(Pk k) := by
      intro k
      change ∫ x, g x ∂(((Pk k).map fun ω => (-c) • B k ω).map
        (fun Z : domainSobolevZero hs.le U →L[ℝ] ℝ => Z (domainTestMapZero hs.le U φ))) = _
      rw [AEMeasurable.map_map_of_aemeasurable (hevm _).aemeasurable (hXm k),
        integral_map ((hevm _).comp_aemeasurable (hXm k)) g.continuous.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only [Function.comp_apply, smul_apply, smul_eq_mul, hev]
      rfl
    rw [hQg]
    simp only [hPg]
    rw [Metric.tendsto_nhds]
    intro η hη
    have h1 := q8d χ hχ Ω P X F hin Xlim hX 1 (fun _ => φ'.1) (fun _ => huniv) (fun _ => h0)
      f (η / 2) (half_pos hη)
    filter_upwards [hMt.eventually h1] with k hk
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hk (Ωk k) (Pk k) (h k) (Fl k) (hlat k)) (half_lt_self hη)
  -- tightness
  have htight : IsTightMeasureSet {m : Measure (domainSobolevZero hs.le U →L[ℝ] ℝ) |
      ∃ p ∈ Set.range μX, (p : Measure (domainSobolevZero hs.le U →L[ℝ] ℝ)) = m} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    set δ : ℝ := (min ε 1).toReal with hδdef
    have hmin : min ε 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hδ : 0 < δ := ENNReal.toReal_pos (lt_min hε one_pos).ne' hmin
    have hδε : ENNReal.ofReal δ ≤ ε := by
      rw [hδdef, ENNReal.ofReal_toReal hmin]
      exact min_le_left _ _
    have hs2 : 0 < s / 2 := half_pos hs
    obtain ⟨proj2, hp2⟩ := q10p (s / 2) hs2.le U hU.1 w
    obtain ⟨R0, hR0⟩ := q8t χ hχ (s / 2) hs2 U hU w hw proj2 hp2 δ hδ
    obtain ⟨k0, hk0⟩ := eventually_atTop.1 (hMt.eventually hR0)
    set R : ℝ := c * max R0 0 + 1 with hR
    have hR1 : 0 < R := by
      have := mul_nonneg hc.le (le_max_right R0 0)
      rw [hR]; linarith
    set K1 := closure (rawDualBall hs.le U (s / 2) R) with hK1
    have hK1c : IsCompact K1 := Q10_diagonal_compact hs hU R hR1
    have hfin : ∀ k, ∃ K : Set (domainSobolevZero hs.le U →L[ℝ] ℝ), IsCompact K ∧
        (μX k : Measure (domainSobolevZero hs.le U →L[ℝ] ℝ)) Kᶜ ≤ ε := by
      intro k
      have h1 : IsTightMeasureSet
          {(μX k : Measure (domainSobolevZero hs.le U →L[ℝ] ℝ))} := isTightMeasureSet_singleton
      obtain ⟨K, hK, hKm⟩ :=
        (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 h1) ε hε
      exact ⟨K, hK, hKm _ rfl⟩
    choose Kk hKk hKkm using hfin
    refine ⟨K1 ∪ ⋃ k ∈ Finset.range k0, Kk k,
      hK1c.union ((Finset.range k0).isCompact_biUnion fun k _ => hKk k), ?_⟩
    rintro m ⟨p, ⟨k, rfl⟩, rfl⟩
    by_cases hk : k < k0
    · refine le_trans (measure_mono (Set.compl_subset_compl.2 ?_)) (hKkm k)
      exact fun x hx => Or.inr (Set.mem_biUnion (Finset.mem_range.2 hk) hx)
    · refine le_trans (measure_mono (Set.compl_subset_compl.2 Set.subset_union_left)) ?_
      change (Pk k).map (fun ω => (-c) • B k ω) K1ᶜ ≤ ε
      rw [Measure.map_apply_of_aemeasurable (hXm k) isClosed_closure.measurableSet.compl]
      refine le_trans (measure_mono ?_) ((hk0 k (not_lt.1 hk) (Ωk k) (Pk k) (h k) (Fl k)
        (hlat k)).trans hδε)
      intro ω hω
      by_contra hn
      refine hω (subset_closure ?_)
      have hV : ‖proj2 (latticeDomainDual hs2.le hUb hUm (M k) (Y k ω))‖ ≤ max R0 0 :=
        (not_lt.1 hn).trans (le_max_left _ _)
      have hneg : (-c) • B k ω ∈ rawDualBall hs.le U (s / 2) R := by
        refine Q10_diagonal_mem hs.le hs2.le _
          (-(proj2 (latticeDomainDual hs2.le hUb hUm (M k) (Y k ω))))
          c (max R0 0) hc.le (le_max_right _ _) (by rwa [norm_neg]) fun φ => ?_
        simp only [smul_apply, neg_apply, smul_eq_mul, hB, hL]
        rw [hp, hp2, ← map_smul, ← map_sub, ← map_smul, ← map_sub,
          latticeDomainDual_test, latticeDomainDual_test]
        ring
      exact hneg
  obtain ⟨ρ, hρ, hρQ⟩ := exists_tendsto_strongDual_of_tight_test_laws
    (H := domainSobolevZero hs.le U) hTd μX Q (T := Set.range μX) htight
    (Filter.Eventually.of_forall fun k => ⟨k, rfl⟩) htest
  -- the limit is the law of `Γ`
  have hρΓ : (ρ : Measure (domainSobolevZero hs.le U →L[ℝ] ℝ)) = P.map Γ := by
    set r := InnerProductSpace.toDual ℝ (domainSobolevZero hs.le U) with hr
    have hem : Measurable r.symm := r.symm.continuous.measurable
    have hrm : Measurable r := r.continuous.measurable
    have key : (ρ : Measure _).map r.symm = (P.map Γ).map r.symm := by
      have : IsFiniteMeasure ((ρ : Measure _).map r.symm) := Measure.isFiniteMeasure_map _ _
      have : IsFiniteMeasure ((P.map Γ).map r.symm) := Measure.isFiniteMeasure_map _ _
      refine measure_eq_of_dense_scalar_laws hTd fun v hv => ?_
      have hcomp : (InnerProductSpace.toDualMap ℝ (domainSobolevZero hs.le U) v) ∘ r.symm =
          fun Z : domainSobolevZero hs.le U →L[ℝ] ℝ => Z v := by
        funext Z
        simp only [Function.comp_apply, InnerProductSpace.toDualMap_apply_apply]
        rw [real_inner_comm]
        exact InnerProductSpace.toDual_symm_apply
      have hdm :=
        (InnerProductSpace.toDualMap ℝ (domainSobolevZero hs.le U) v).continuous.measurable
      rw [Measure.map_map hdm hem, Measure.map_map hdm hem, hcomp,
        Measure.map_map (hevm v) hΓm]
      exact congrArg ProbabilityMeasure.toMeasure (hρQ v hv)
    have hback : ∀ m : Measure (domainSobolevZero hs.le U →L[ℝ] ℝ),
        (m.map r.symm).map r = m := by
      intro m
      rw [Measure.map_map hrm hem]
      convert Measure.map_id using 2
      funext Z
      exact r.apply_symm_apply Z
    rw [← hback (ρ : Measure _), key, hback]
  have hρeq : ρ = ⟨P.map Γ, inferInstance⟩ := ProbabilityMeasure.toMeasure_injective hρΓ
  -- add the small term and pass to the sandpile
  have hY' := Q10_diagonal_slutsky Pk (fun k ω => (-c) • B k ω) (fun k ω => c • D k ω) hXm hcDm
    μX (fun k => ⟨(Pk k).map fun ω => c • D k ω, inferInstance⟩) ρ (fun _ => rfl) (fun _ => rfl) hρ
    (by
      intro ε hε
      have h1 := hA (ε / c) (div_pos hε hc)
      refine h1.congr fun k => ?_
      congr 1
      ext ω
      have e : c • D k ω - (-c) • B k ω = c • proj (L (M k) (S k ω)) := by
        rw [neg_smul, sub_neg_eq_add, ← smul_add, hADB]
      simp only [Set.mem_ofPred_eq]
      rw [e, norm_smul, Real.norm_of_nonneg hc.le, div_lt_iff₀' hc])
  rw [hρeq] at hY'
  refine hY'.congr' ?_
  filter_upwards [hMev] with k hk
  refine ProbabilityMeasure.toMeasure_injective ?_
  change (Pk k).map (fun ω => c • D k ω) =
    (massesLaw ν).map (fun σ => proj (stepField hs.le hU.1 ν (Nk k) (j (Nk k)) σ))
  rw [← hk]
  exact (hrep k).map_eq.symm

end D4

#print axioms D4.Q10_diagonal_holds
