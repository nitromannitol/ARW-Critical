/-
`P(E_x) ≍ N^{-2}` and the strip estimate.  The process `h_·(x)` on `[0, n]` has the law
of Brownian motion, so both statements follow from the density of Brownian motion with
drift killed at a barrier.
-/
import D4.Pieces.Scales
import LatticeProb.Gauss.BrownianCont

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- Centred Gaussian processes with the same covariance have the same law. -/
private lemma P04_law {ι : Type*} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : ι → Ω → ℝ} {Y : ι → Ω' → ℝ} (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y Q)
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ i, Measurable (Y i))
    (hX0 : ∀ i, ∫ ω, X i ω ∂P = 0) (hY0 : ∀ i, ∫ ω, Y i ω ∂Q = 0)
    (hcov : ∀ i j, ∫ ω, X i ω * X j ω ∂P = ∫ ω, Y i ω * Y j ω ∂Q) :
    P.map (fun ω i => X i ω) = Q.map (fun ω i => Y i ω) := by
  classical
  have hXv : Measurable fun ω i => X i ω := measurable_pi_iff.mpr hXm
  have hYv : Measurable fun ω i => Y i ω := measurable_pi_iff.mpr hYm
  have hfin : ∀ I : Finset ι, (P.map fun ω i => X i ω).map I.restrict
      = (Q.map fun ω i => Y i ω).map I.restrict := by
    intro I
    rw [Measure.map_map (by fun_prop) hXv, Measure.map_map (by fun_prop) hYv]
    refine Measure.ext_of_charFunDual ?_
    funext L
    have hXI : HasGaussianLaw (fun ω => I.restrict (X · ω)) P := hX.hasGaussianLaw I
    have hYI : HasGaussianLaw (fun ω => I.restrict (Y · ω)) Q := hY.hasGaussianLaw I
    have := hXI.isGaussian_map
    have := hYI.isGaussian_map
    have hXI' : IsGaussian (P.map (I.restrict ∘ fun ω i => X i ω)) := hXI.isGaussian_map
    have hYI' : IsGaussian (Q.map (I.restrict ∘ fun ω i => Y i ω)) := hYI.isGaussian_map
    -- the linear functional in coordinates
    set c : I → ℝ := fun i => L (Pi.single i 1) with hc
    have hL : ∀ v : I → ℝ, L v = ∑ i, v i * c i := by
      intro v
      conv_lhs => rw [← Finset.univ_sum_single v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : Pi.single i (v i) = v i • (Pi.single i 1 : I → ℝ) := by
        rw [← Pi.single_smul]
        simp
      rw [this, map_smul, smul_eq_mul]
    have key : ∀ {Ω'' : Type} [MeasurableSpace Ω''] (ρ : Measure Ω'') [IsProbabilityMeasure ρ]
        (Z : ι → Ω'' → ℝ), IsGaussianProcess Z ρ → (∀ i, Measurable (Z i)) →
        (∀ i, ∫ ω, Z i ω ∂ρ = 0) →
        (∫ v, L v ∂(ρ.map (I.restrict ∘ fun ω i => Z i ω))) = 0 ∧
        Var[L; ρ.map (I.restrict ∘ fun ω i => Z i ω)]
          = ∑ i, ∑ j, c i * c j * ∫ ω, Z i ω * Z j ω ∂ρ := by
      intro Ω'' _ ρ _ Z hZ hZm hZ0
      have hmv : Measurable (I.restrict ∘ fun ω i => Z i ω) := by
        refine measurable_pi_iff.mpr fun i => hZm i
      have h2 : ∀ i : ι, MemLp (Z i) 2 ρ := fun i =>
        (hZ.hasGaussianLaw_eval i).memLp_two
      have hS : MemLp (fun ω => ∑ i : I, c i * Z i ω) 2 ρ :=
        memLp_finsetSum _ fun i _ => (h2 i).const_mul _
      have hLZ : (fun ω => L ((I.restrict ∘ fun ω i => Z i ω) ω))
          = fun ω => ∑ i : I, c i * Z i ω := by
        funext ω
        rw [hL]
        exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
      have hmean : ∫ ω, ∑ i : I, c i * Z i ω ∂ρ = 0 := by
        have hi : ∀ i : I, Integrable (fun ω => c i * Z i ω) ρ := fun i =>
          ((h2 i).integrable one_le_two).const_mul _
        rw [integral_finsetSum Finset.univ (f := fun (i : I) ω => c i * Z i ω) fun i _ => hi i]
        exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, hZ0, mul_zero]
      constructor
      · rw [integral_map hmv.aemeasurable L.continuous.aestronglyMeasurable, hLZ, hmean]
      · rw [variance_map L.continuous.measurable.aemeasurable hmv.aemeasurable]
        rw [show (L ∘ (I.restrict ∘ fun ω i => Z i ω)) = fun ω => ∑ i : I, c i * Z i ω from hLZ]
        rw [variance_of_integral_eq_zero hS.aemeasurable hmean]
        have hsq : ∀ ω, (∑ i : I, c i * Z i ω) ^ 2
            = ∑ i : I, ∑ j : I, c i * c j * (Z i ω * Z j ω) := by
          intro ω
          rw [sq, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hsq]
        have hij : ∀ i j : I, Integrable (fun ω => c i * c j * (Z i ω * Z j ω)) ρ :=
          fun i j => ((h2 i).integrable_mul (h2 j)).const_mul _
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => hij i j]
        exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    obtain ⟨m1, v1⟩ := key P X hX hXm hX0
    obtain ⟨m2, v2⟩ := key Q Y hY hYm hY0
    rw [IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq]
    rw [integral_complex_ofReal, integral_complex_ofReal, m1, m2, v1, v2]
    simp_rw [hcov]
  have : IsProbabilityMeasure (P.map fun ω i => X i ω) :=
    ⟨by rw [Measure.map_apply hXv MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (Q.map fun ω i => Y i ω) :=
    ⟨by rw [Measure.map_apply hYv MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have h1 : IsProjectiveLimit (P.map fun ω i => X i ω)
      (fun I : Finset ι => (P.map fun ω i => X i ω).map I.restrict) := fun _ => rfl
  have h2 : IsProjectiveLimit (Q.map fun ω i => Y i ω)
      (fun I : Finset ι => (P.map fun ω i => X i ω).map I.restrict) := fun I => (hfin I).symm
  have : ∀ I : Finset ι, IsFiniteMeasure ((P.map fun ω i => X i ω).map I.restrict) :=
    fun _ => inferInstance
  exact h1.unique h2

/-- `r ↦ exp(a (r - d) - a² n / 2) k_n(d, r)`. -/
private noncomputable def P04_dens (a n d r : ℝ) : ℝ :=
  Real.exp (a * (r - d) - a ^ 2 * n / 2) * killedDensity n d r

private lemma P04_dens_continuous (a n d : ℝ) : Continuous (P04_dens a n d) := by
  unfold P04_dens killedDensity
  fun_prop

/-- The probability of staying below `a s + d` up to `n` and ending within `K` of `a n`. -/
private lemma P04_prob (h3 : P03_killed) {χ : ℝ → ℝ} {N n a d K : ℝ} (hn : 0 < n)
    (hnV : n = Vsc χ N) (h2 : ∀ x : Z4, ∀ s ∈ Set.Icc 0 n, ∀ s' ∈ Set.Icc 0 n,
      covH χ N s s' x x = min s s')
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ) (hin : IsLatticeInput χ N P h Fl) (x : Z4)
    (hd : 0 < d) (hdK : 0 < d + K) (hkd : ∀ r ∈ Set.Ioc 0 (d + K), 0 ≤ killedDensity n d r) :
    P {ω | (∀ s ∈ Set.Icc 0 n, h s x ω - a * s ≤ d) ∧ a * n - K ≤ h n x ω}
      = ENNReal.ofReal (∫ r in (0 : ℝ)..(d + K), P04_dens a n d r) := by
  obtain ⟨Ω', mΩ', Q, B, hBm, hBr⟩ := LatticeProb.exists_isBrownianReal
  have : IsProbabilityMeasure Q := hBr.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have : Nonempty (Set.Icc (0 : ℝ) n) := ⟨⟨0, le_rfl, hn.le⟩⟩
  set τ : Option ℕ → ℝ := fun o =>
    o.elim n fun k => (TopologicalSpace.denseSeq (Set.Icc (0 : ℝ) n) k : ℝ) with hτ
  have hτI : ∀ o, τ o ∈ Set.Icc 0 n := by
    intro o
    cases o with
    | none => exact ⟨hn.le, le_rfl⟩
    | some k => exact (TopologicalSpace.denseSeq (Set.Icc (0 : ℝ) n) k).2
  set S : Set (Option ℕ → ℝ) :=
    {v | (∀ k : ℕ, v (some k) - a * τ (some k) ≤ d) ∧ a * n - K ≤ v none} with hS
  have hSm : MeasurableSet S := by
    refine MeasurableSet.inter ?_ (measurableSet_le measurable_const (measurable_pi_apply _))
    have : {v : Option ℕ → ℝ | ∀ k : ℕ, v (some k) - a * τ (some k) ≤ d}
        = ⋂ k : ℕ, {v | v (some k) - a * τ (some k) ≤ d} := by
      ext v
      simp
    change MeasurableSet {v : Option ℕ → ℝ | ∀ k : ℕ, v (some k) - a * τ (some k) ≤ d}
    rw [this]
    exact MeasurableSet.iInter fun k =>
      measurableSet_le ((measurable_pi_apply _).sub measurable_const) measurable_const
  -- a continuous path is below the barrier if it is so at the dense times
  have hdense : ∀ φ : ℝ → ℝ, ContinuousOn φ (Set.Icc 0 n) →
      (∀ k : ℕ, φ (τ (some k)) - a * τ (some k) ≤ d) → ∀ s ∈ Set.Icc 0 n, φ s - a * s ≤ d := by
    intro φ hφ hk s hs
    have hc : Continuous fun q : Set.Icc (0 : ℝ) n => φ q - a * q :=
      (continuousOn_iff_continuous_domRestrict.mp hφ).sub
        (continuous_const.mul continuous_subtype_val)
    have hcl : IsClosed {q : Set.Icc (0 : ℝ) n | φ q - a * q ≤ d} := isClosed_le hc continuous_const
    have hsub : Set.range (TopologicalSpace.denseSeq (Set.Icc (0 : ℝ) n))
        ⊆ {q : Set.Icc (0 : ℝ) n | φ q - a * q ≤ d} := by
      rintro q ⟨k, rfl⟩
      exact hk k
    have huniv := hcl.closure_subset_iff.mpr hsub
    rw [(TopologicalSpace.denseRange_denseSeq _).closure_range] at huniv
    exact huniv (Set.mem_univ (⟨s, hs⟩ : Set.Icc (0 : ℝ) n))
  -- the two laws
  set X : Option ℕ → Ω → ℝ := fun o ω => h (τ o) x ω with hX
  set Y : Option ℕ → Ω' → ℝ := fun o ω => B (τ o).toNNReal ω with hY
  have hXg : IsGaussianProcess X P :=
    hin.gaussian.comp_right fun o : Option ℕ => (Sum.inl (τ o, x) : (ℝ × Z4) ⊕ Z4)
  have hYg : IsGaussianProcess Y Q :=
    hBr.toIsPreBrownianReal.isGaussianProcess.comp_right fun o => (τ o).toNNReal
  have hlaw : P.map (fun ω o => X o ω) = Q.map (fun ω o => Y o ω) := by
    refine P04_law hXg hYg (fun o => hin.measurable_h _ _) (fun o => hBm _)
      (fun o => hin.centred_h _ _) (fun o => hBr.toIsPreBrownianReal.integral_eval _) fun i j => ?_
    have hcX : ∫ ω, X i ω * X j ω ∂P = min (τ i) (τ j) := by
      have hi : τ i ∈ Set.Icc 0 (Vsc χ N) := hnV ▸ hτI i
      have hj : τ j ∈ Set.Icc 0 (Vsc χ N) := hnV ▸ hτI j
      rw [hX]
      dsimp only
      rw [hin.cov_h _ hi _ hj, h2 x _ (hτI i) _ (hτI j)]
    have hcY : ∫ ω, Y i ω * Y j ω ∂Q = min (τ i) (τ j) := by
      have hcov := hBr.toIsPreBrownianReal.covariance_eval (τ i).toNNReal (τ j).toNNReal
      rw [covariance_eq_sub (hYg.hasGaussianLaw_eval i).memLp_two
        (hYg.hasGaussianLaw_eval j).memLp_two] at hcov
      have h0 : ∫ ω, B (τ i).toNNReal ω ∂Q = 0 := hBr.toIsPreBrownianReal.integral_eval _
      change (∫ ω, Y i ω * Y j ω ∂Q) - (∫ ω, B (τ i).toNNReal ω ∂Q) *
        (∫ ω, B (τ j).toNNReal ω ∂Q) = _ at hcov
      rw [h0, zero_mul, sub_zero] at hcov
      rw [hcov, NNReal.coe_min, Real.coe_toNNReal _ (hτI i).1, Real.coe_toNNReal _ (hτI j).1]
    rw [hcX, hcY]
  have hXv : Measurable fun ω o => X o ω := measurable_pi_iff.mpr fun o => hin.measurable_h _ _
  have hYv : Measurable fun ω o => Y o ω := measurable_pi_iff.mpr fun o => hBm _
  -- transfer to the Brownian motion
  have hE1 : {ω | (∀ s ∈ Set.Icc 0 n, h s x ω - a * s ≤ d) ∧ a * n - K ≤ h n x ω}
      = (fun ω o => X o ω) ⁻¹' S := by
    ext ω
    constructor
    · rintro ⟨h1, h2'⟩
      exact ⟨fun k => h1 _ (hτI (some k)), h2'⟩
    · rintro ⟨h1, h2'⟩
      exact ⟨hdense (fun s => h s x ω) (hin.continuous x ω).continuousOn h1, h2'⟩
  set nn : ℝ≥0 := n.toNNReal with hnn
  have hnnc : (nn : ℝ) = n := Real.coe_toNNReal _ hn.le
  have hE2 : ((fun ω o => Y o ω) ⁻¹' S : Set Ω')
      =ᵐ[Q] {ω | (∀ s ≤ nn, B s ω - a * s ≤ d) ∧ a * n - K ≤ B nn ω} := by
    filter_upwards [hBr.cont] with ω hω
    refine propext ⟨fun ⟨h1, h2'⟩ => ⟨fun s hs => ?_, h2'⟩, fun ⟨h1, h2'⟩ => ⟨fun k => ?_, h2'⟩⟩
    · have hφ : ContinuousOn (fun u : ℝ => B u.toNNReal ω) (Set.Icc 0 n) :=
        (hω.comp continuous_real_toNNReal).continuousOn
      have hsI : (s : ℝ) ∈ Set.Icc 0 n :=
        ⟨s.2, by rw [← hnnc]; exact_mod_cast hs⟩
      have := hdense (fun u => B u.toNNReal ω) hφ h1 s hsI
      simpa using this
    · have hk := hτI (some k)
      have hle : (τ (some k)).toNNReal ≤ nn := Real.toNNReal_le_toNNReal hk.2
      have := h1 _ hle
      rwa [Real.coe_toNNReal _ hk.1] at this
  have hPQ : P {ω | (∀ s ∈ Set.Icc 0 n, h s x ω - a * s ≤ d) ∧ a * n - K ≤ h n x ω}
      = Q {ω | (∀ s ≤ nn, B s ω - a * s ≤ d) ∧ a * n - K ≤ B nn ω} := by
    rw [hE1, ← Measure.map_apply hXv hSm, hlaw, Measure.map_apply hYv hSm]
    exact measure_congr hE2
  -- the killed density
  set g : ℝ → ℝ≥0∞ := (Set.Iic (d + K)).indicator fun _ => 1 with hg
  have hgm : Measurable g := measurable_const.indicator measurableSet_Iic
  have hnn0 : 0 < nn := by rw [hnn]; exact Real.toNNReal_pos.mpr hn
  have hk := h3 Ω' Q B hBr a d nn hd hnn0 g hgm
  have hL : ∫⁻ ω in {ω | ∀ s ≤ nn, B s ω - a * s ≤ d}, g (d + a * nn - B nn ω) ∂Q
      = Q {ω | (∀ s ≤ nn, B s ω - a * s ≤ d) ∧ a * n - K ≤ B nn ω} := by
    have hT : MeasurableSet {ω | a * n - K ≤ B nn ω} := measurableSet_le measurable_const (hBm _)
    have hgi : (fun ω => g (d + a * nn - B nn ω))
        = {ω | a * n - K ≤ B nn ω}.indicator fun _ => 1 := by
      funext ω
      rw [hg]
      simp only [Set.indicator_apply, Set.mem_Iic, Set.mem_ofPred_eq, hnnc]
      refine if_congr ?_ rfl rfl
      constructor <;> intro h <;> linarith
    rw [hgi, setLIntegral_indicator hT, setLIntegral_one, Set.inter_comm]
    rfl
  have hR : ∫⁻ r in Set.Ioi 0,
        ENNReal.ofReal (Real.exp (a * (r - d) - a ^ 2 * nn / 2) * killedDensity nn d r) * g r
      = ∫⁻ r in Set.Ioc 0 (d + K), ENNReal.ofReal (P04_dens a n d r) := by
    have hfg : (fun r => ENNReal.ofReal
          (Real.exp (a * (r - d) - a ^ 2 * nn / 2) * killedDensity nn d r) * g r)
        = (Set.Iic (d + K)).indicator fun r => ENNReal.ofReal (P04_dens a n d r) := by
      funext r
      rw [hg, hnnc]
      by_cases hr : r ∈ Set.Iic (d + K)
      · rw [Set.indicator_of_mem hr, Set.indicator_of_mem hr, mul_one]
        rfl
      · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hr, mul_zero]
    rw [hfg, setLIntegral_indicator measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic]
  rw [hPQ, ← hL, hk, hR, intervalIntegral.integral_of_le hdK.le,
    ofReal_integral_eq_lintegral_ofReal]
  · exact (P04_dens_continuous a n d).integrableOn_Ioc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact mul_nonneg (Real.exp_nonneg _) (hkd r hr)

/-- A lower bound for the killed density at bounded points. -/
private lemma P04_lower {n b r : ℝ} (hn : 1 ≤ n) (hb : 0 < b) (hr : b / 2 ≤ r) (hrb : r ≤ b) :
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-b ^ 2 / 2) * (b ^ 2 / (1 + b ^ 2))
      * n ^ (-(3 : ℝ) / 2) ≤ killedDensity n b r := by
  have hn0 : 0 < n := lt_of_lt_of_le one_pos hn
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hsplit : killedDensity n b r = (Real.sqrt (2 * Real.pi * n))⁻¹ *
      (Real.exp (-(b - r) ^ 2 / (2 * n)) * (1 - Real.exp (-(2 * b * r / n)))) := by
    have he : -(b + r) ^ 2 / (2 * n)
        = -(b - r) ^ 2 / (2 * n) + -(2 * b * r / n) := by
      field_simp
      ring
    unfold killedDensity
    rw [he, Real.exp_add]
    ring
  have h1 : Real.exp (-b ^ 2 / 2) ≤ Real.exp (-(b - r) ^ 2 / (2 * n)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    have : (b - r) ^ 2 ≤ b ^ 2 := by nlinarith
    calc (b - r) ^ 2 / (2 * n) ≤ b ^ 2 / (2 * n) := by gcongr
      _ ≤ b ^ 2 / 2 := by
          refine div_le_div_of_nonneg_left (sq_nonneg _) two_pos ?_
          linarith
  have h2 : b ^ 2 / (1 + b ^ 2) / n ≤ 1 - Real.exp (-(2 * b * r / n)) := by
    set y : ℝ := 2 * b * r / n with hy
    have hy0 : 0 ≤ y := by positivity
    have hexp : Real.exp (-y) ≤ (1 + y)⁻¹ := by
      rw [Real.exp_neg]
      refine inv_anti₀ (by positivity) ?_
      linarith [Real.add_one_le_exp y]
    have hyb : b ^ 2 / n ≤ y := by
      rw [hy]
      refine div_le_div_of_nonneg_right ?_ hn0.le
      nlinarith
    have h3 : b ^ 2 / (1 + b ^ 2) / n ≤ y / (1 + y) := by
      have h4 : b ^ 2 / (n + b ^ 2) = (b ^ 2 / n) / (1 + b ^ 2 / n) := by field_simp
      have h5 : (b ^ 2 / n) / (1 + b ^ 2 / n) ≤ y / (1 + y) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      refine le_trans ?_ (h4 ▸ h5)
      rw [div_div]
      refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
      nlinarith [sq_nonneg b, mul_le_mul_of_nonneg_left hn (sq_nonneg b)]
    have h6 : y / (1 + y) = 1 - (1 + y)⁻¹ := by
      field_simp
      ring
    linarith
  have hsq : (Real.sqrt (2 * Real.pi * n))⁻¹ * n⁻¹
      = (Real.sqrt (2 * Real.pi))⁻¹ * n ^ (-(3 : ℝ) / 2) := by
    rw [Real.sqrt_mul (by positivity), mul_inv, mul_assoc]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn0.le, ← Real.rpow_neg_one n, ← Real.rpow_add hn0]
    norm_num
  rw [hsplit]
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-b ^ 2 / 2) * (b ^ 2 / (1 + b ^ 2))
          * n ^ (-(3 : ℝ) / 2)
      = (Real.sqrt (2 * Real.pi * n))⁻¹ *
          (Real.exp (-b ^ 2 / 2) * (b ^ 2 / (1 + b ^ 2) / n)) := by
        have : (Real.sqrt (2 * Real.pi * n))⁻¹ *
              (Real.exp (-b ^ 2 / 2) * (b ^ 2 / (1 + b ^ 2) / n))
            = ((Real.sqrt (2 * Real.pi * n))⁻¹ * n⁻¹) *
              (Real.exp (-b ^ 2 / 2) * (b ^ 2 / (1 + b ^ 2))) := by
          rw [div_eq_mul_inv _ n]; ring
        rw [this, hsq]
        ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul h1 h2 (by positivity) (Real.exp_nonneg _)

/-- The difference of the killed densities at two barriers, at the same endpoint. -/
private lemma P04_diff {n d1 d2 u : ℝ} (hn : 1 ≤ n) (hu : u < d1) (hd1 : 0 < d1)
    (h12 : d1 ≤ d2) :
    killedDensity n d2 (d2 - u) - killedDensity n d1 (d1 - u)
      ≤ 2 * (d2 - d1) * (d1 + d2 - u) * n ^ (-(3 : ℝ) / 2) := by
  have hn0 : 0 < n := lt_of_lt_of_le one_pos hn
  set A : ℝ := (2 * d1 - u) ^ 2 / (2 * n) with hA
  set B : ℝ := (2 * d2 - u) ^ 2 / (2 * n) with hB
  have hk : ∀ d : ℝ, killedDensity n d (d - u) = (Real.sqrt (2 * Real.pi * n))⁻¹ *
      (Real.exp (-u ^ 2 / (2 * n)) - Real.exp (-((2 * d - u) ^ 2 / (2 * n)))) := by
    intro d
    unfold killedDensity
    congr 3
    · ring_nf
    · ring_nf
  have hAB : A ≤ B := by
    rw [hA, hB]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hexp : Real.exp (-A) - Real.exp (-B) ≤ B - A := by
    have h1 : Real.exp (-B) = Real.exp (-A) * Real.exp (-(B - A)) := by
      rw [← Real.exp_add]
      ring_nf
    have h2 : -(B - A) + 1 ≤ Real.exp (-(B - A)) := Real.add_one_le_exp _
    have h3 : Real.exp (-A) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have : 0 ≤ A := by rw [hA]; positivity
      linarith
    have h4 : 0 ≤ Real.exp (-A) := Real.exp_nonneg _
    calc Real.exp (-A) - Real.exp (-B)
        = Real.exp (-A) * (1 - Real.exp (-(B - A))) := by rw [h1]; ring
      _ ≤ Real.exp (-A) * (B - A) := mul_le_mul_of_nonneg_left (by linarith) h4
      _ ≤ 1 * (B - A) := mul_le_mul_of_nonneg_right h3 (by linarith)
      _ = B - A := one_mul _
  have hBA : B - A = 2 * (d2 - d1) * (d1 + d2 - u) / n := by
    rw [hA, hB]
    field_simp
    ring
  have hsq : (Real.sqrt (2 * Real.pi * n))⁻¹ ≤ (Real.sqrt n)⁻¹ := by
    refine inv_anti₀ (Real.sqrt_pos.mpr hn0) (Real.sqrt_le_sqrt ?_)
    nlinarith [Real.pi_gt_three]
  have hpow : (Real.sqrt n)⁻¹ / n = n ^ (-(3 : ℝ) / 2) := by
    rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hn0.le, ← Real.rpow_neg_one n,
      ← Real.rpow_add hn0]
    norm_num
  have h0 : 0 ≤ 2 * (d2 - d1) * (d1 + d2 - u) := by
    have h1 : 0 ≤ d2 - d1 := by linarith
    have h2 : 0 ≤ d1 + d2 - u := by linarith
    positivity
  rw [hk, hk, ← hA, ← hB, ← mul_sub]
  have heq : Real.exp (-u ^ 2 / (2 * n)) - Real.exp (-B)
      - (Real.exp (-u ^ 2 / (2 * n)) - Real.exp (-A)) = Real.exp (-A) - Real.exp (-B) := by ring
  rw [heq]
  calc (Real.sqrt (2 * Real.pi * n))⁻¹ * (Real.exp (-A) - Real.exp (-B))
      ≤ (Real.sqrt (2 * Real.pi * n))⁻¹ * (2 * (d2 - d1) * (d1 + d2 - u) / n) := by
        refine mul_le_mul_of_nonneg_left (hBA ▸ hexp) (by positivity)
    _ ≤ (Real.sqrt n)⁻¹ * (2 * (d2 - d1) * (d1 + d2 - u) / n) :=
        mul_le_mul_of_nonneg_right hsq (div_nonneg h0 hn0.le)
    _ = 2 * (d2 - d1) * (d1 + d2 - u) * ((Real.sqrt n)⁻¹ / n) := by ring
    _ = _ := by rw [hpow]

/-- The strip estimate. -/
private lemma P04_strip {n a b L ε s2 : ℝ} (hn1 : 1 ≤ n) (hnV : slope n = a)
    (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (hb : 0 < b) (hL : 0 ≤ L) (hε : 0 < ε) (hε1 : ε < 1)
    (hεb : ε < b / 2) (hs20 : 0 ≤ s2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : ℝ → Z4 → Ω → ℝ) (x : Z4)
    (hcont : ∀ ω, Continuous fun s => h s x ω) (hmeas : ∀ s, Measurable (h s x))
    (hmn : mlat n = a * n)
    (hkb : ∀ d r : ℝ, 0 ≤ d → 0 ≤ r → 0 ≤ killedDensity n d r ∧
      killedDensity n d r ≤ s2 * d * r * n ^ (-(3 : ℝ) / 2))
    (hprob : ∀ d K : ℝ, 0 < d → 0 < d + K →
      P {ω | (∀ s ∈ Set.Icc 0 n, h s x ω - a * s ≤ d) ∧ a * n - K ≤ h n x ω}
        = ENNReal.ofReal (∫ r in (0 : ℝ)..(d + K), P04_dens a n d r)) :
    (P {ω | |Mx n h ω x - b| ≤ ε ∧ mlat n - L - 1 ≤ h n x ω}).toReal
      ≤ Real.exp (2 * (L + 1)) *
        (5 * (2 * (2 * b) + L + 1) * (b + L + 1) + (5 / 2) * (s2 * (2 * b) * (2 * b))) *
        (Real.exp (-a ^ 2 * n / 2) * n ^ (-(3 : ℝ) / 2)) * ε := by
  have hn0 : 0 < n := by linarith
  set G : ℝ := Real.exp (-a ^ 2 * n / 2) * n ^ (-(3 : ℝ) / 2) with hG
  have hG0 : 0 < G := by
    rw [hG]
    exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hn0 _)
  set D : ℝ := 2 * b with hD
  have hbD : b ≤ D := by rw [hD]; linarith
  have hD0 : 0 < D := by rw [hD]; linarith
  have hdens0 : ∀ d r : ℝ, 0 ≤ d → 0 ≤ r → 0 ≤ P04_dens a n d r := fun d r hd hr =>
    mul_nonneg (Real.exp_nonneg _) (hkb d r hd hr).1
  have hII : ∀ d p q : ℝ, IntervalIntegrable (P04_dens a n d) volume p q := fun d p q =>
    (P04_dens_continuous a n d).intervalIntegrable p q
  set d1 : ℝ := b - 3 * ε / 2 with hd1
  set d2 : ℝ := b + ε with hd2
  set K : ℝ := L + 1 with hK
  have hd10 : 0 < d1 := by rw [hd1]; linarith
  have hd20 : 0 < d2 := by rw [hd2]; linarith
  have h12 : d1 ≤ d2 := by rw [hd1, hd2]; linarith
  have hd2D : d2 ≤ D := by rw [hd2, hD]; linarith
  set A : ℝ → Set Ω := fun d =>
    {ω | (∀ s ∈ Set.Icc 0 n, h s x ω - a * s ≤ d) ∧ a * n - K ≤ h n x ω} with hA
  have hsub : {ω | |Mx n h ω x - b| ≤ ε ∧ mlat n - L - 1 ≤ h n x ω} ⊆ A d2 \ A d1 := by
    rintro ω ⟨hM', hh⟩
    have hhh : a * n - K ≤ h n x ω := by rw [hK, ← hmn]; linarith
    have hcomp : ContinuousOn (fun s => h s x ω - a * s) (Set.Icc 0 n) :=
      ((hcont ω).sub (continuous_const.mul continuous_id)).continuousOn
    have hbdd : BddAbove ((fun s => h s x ω - a * s) '' Set.Icc 0 n) :=
      (isCompact_Icc.image_of_continuousOn hcomp).bddAbove
    have hMx : Mx n h ω x = sSup ((fun s => h s x ω - a * s) '' Set.Icc 0 n) := by
      rw [← hnV]
      rfl
    rw [abs_le, hMx] at hM'
    refine ⟨⟨fun s hs => ?_, hhh⟩, fun hc' => ?_⟩
    · have := le_csSup hbdd (Set.mem_image_of_mem _ hs)
      rw [hd2]
      linarith [hM'.2]
    · have hle : sSup ((fun s => h s x ω - a * s) '' Set.Icc 0 n) ≤ d1 := by
        refine csSup_le ?_ ?_
        · exact Set.Nonempty.image _ ⟨0, le_rfl, hn0.le⟩
        · rintro _ ⟨s, hs, rfl⟩
          exact hc'.1 s hs
      rw [hd1] at hle
      linarith [hM'.1]
  have hA12 : A d1 ⊆ A d2 := fun ω hω => ⟨fun s hs => (hω.1 s hs).trans h12, hω.2⟩
  have hAm : NullMeasurableSet (A d1) P := by
    have hm : MeasurableSet (A d1) := by
      have : A d1 = {ω | ∀ k : ℕ, h (TopologicalSpace.denseSeq ℝ k ⊓ n ⊔ 0) x ω
          - a * (TopologicalSpace.denseSeq ℝ k ⊓ n ⊔ 0) ≤ d1} ∩ {ω | a * n - K ≤ h n x ω} := by
        ext ω
        refine and_congr_left fun _ => ⟨fun H k => H _ ⟨le_sup_right,
          sup_le inf_le_right hn0.le⟩, fun H s hs => ?_⟩
        have hφ : Continuous fun q : ℝ => h (q ⊓ n ⊔ 0) x ω - a * (q ⊓ n ⊔ 0) := by
          have h5 : Continuous fun q : ℝ => q ⊓ n ⊔ 0 := by fun_prop
          exact ((hcont ω).comp h5).sub (continuous_const.mul h5)
        have hcl : IsClosed {q : ℝ | h (q ⊓ n ⊔ 0) x ω - a * (q ⊓ n ⊔ 0) ≤ d1} :=
          isClosed_le hφ continuous_const
        have huniv := hcl.closure_subset_iff.mpr (show
          Set.range (TopologicalSpace.denseSeq ℝ) ⊆ _ by
            rintro q ⟨k, rfl⟩
            exact H k)
        rw [(TopologicalSpace.denseRange_denseSeq ℝ).closure_range] at huniv
        have h6 := huniv (Set.mem_univ s)
        have h7 : s ⊓ n ⊔ 0 = s := by
          rw [inf_eq_left.mpr hs.2, sup_eq_left.mpr hs.1]
        rwa [Set.mem_ofPred_eq, h7] at h6
      rw [this]
      refine MeasurableSet.inter ?_ (measurableSet_le measurable_const (hmeas _))
      have hI : {ω | ∀ k : ℕ, h (TopologicalSpace.denseSeq ℝ k ⊓ n ⊔ 0) x ω
            - a * (TopologicalSpace.denseSeq ℝ k ⊓ n ⊔ 0) ≤ d1}
          = ⋂ k : ℕ, {ω | h (TopologicalSpace.denseSeq ℝ k ⊓ n ⊔ 0) x ω
            - a * (TopologicalSpace.denseSeq ℝ k ⊓ n ⊔ 0) ≤ d1} := by
        ext ω
        simp
      rw [hI]
      exact MeasurableSet.iInter fun k =>
        measurableSet_le ((hmeas _).sub measurable_const) measurable_const
    exact hm.nullMeasurableSet
  have hIr : ∀ d : ℝ, 0 < d → 0 ≤ ∫ r in (0 : ℝ)..(d + K), P04_dens a n d r := fun d hd =>
    intervalIntegral.integral_nonneg (by rw [hK]; linarith) fun r hr => hdens0 d r hd.le hr.1
  have hPA : ∀ d : ℝ, 0 < d → (P (A d)).toReal = ∫ r in (0 : ℝ)..(d + K), P04_dens a n d r := by
    intro d hd
    rw [hA]
    dsimp only
    rw [hprob d K hd (by rw [hK]; linarith), ENNReal.toReal_ofReal (hIr d hd)]
  have hstrip : (P {ω | |Mx n h ω x - b| ≤ ε ∧ mlat n - L - 1 ≤ h n x ω}).toReal
      ≤ (P (A d2)).toReal - (P (A d1)).toReal := by
    have h5 := measure_mono (μ := P) hsub
    rw [measure_sdiff hA12 hAm (measure_ne_top _ _)] at h5
    have h6 := ENNReal.toReal_mono (by
      exact ne_top_of_le_ne_top (measure_ne_top P (A d2)) tsub_le_self) h5
    rwa [ENNReal.toReal_sub_of_le (measure_mono hA12) (measure_ne_top _ _)] at h6
  -- the same integrals in the variable `u = h_n - a n`
  have hshift : ∀ d : ℝ, ∫ r in (0 : ℝ)..(d + K), P04_dens a n d r
      = ∫ u in (-K)..d, P04_dens a n d (d - u) := by
    intro d
    rw [intervalIntegral.integral_comp_sub_left (f := P04_dens a n d), sub_self, sub_neg_eq_add]
  have hwc : ∀ d : ℝ, Continuous fun u => P04_dens a n d (d - u) := fun d =>
    (P04_dens_continuous a n d).comp (continuous_const.sub continuous_id)
  have hwI : ∀ d p q : ℝ, IntervalIntegrable (fun u => P04_dens a n d (d - u)) volume p q :=
    fun d p q => (hwc d).intervalIntegrable p q
  have hKd1 : -K ≤ d1 := by rw [hK]; linarith
  set T1 : ℝ := Real.exp (2 * (L + 1)) * (2 * (d2 - d1) * (2 * D + L + 1)) * G with hT1
  have hfirst : ∫ u in (-K)..d1, (P04_dens a n d2 (d2 - u) - P04_dens a n d1 (d1 - u))
      ≤ ∫ _u in (-K)..d1, T1 := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hKd1 ((hwI _ _ _).sub (hwI _ _ _))
      intervalIntegrable_const fun u hu => ?_
    have hdiff := P04_diff (n := n) (d1 := d1) (d2 := d2) (u := u) hn1 hu.2 hd10 h12
    have he : -a * u ≤ 2 * (L + 1) := by
      have h5 : -u ≤ L + 1 := by rw [hK] at hu; linarith [hu.1]
      have h6 : a * -u ≤ a * (L + 1) := mul_le_mul_of_nonneg_left h5 ha0
      have h7 := h6.trans (mul_le_mul_of_nonneg_right ha2 (by linarith : (0 : ℝ) ≤ L + 1))
      linarith
    have hexp : ∀ d : ℝ, P04_dens a n d (d - u)
        = Real.exp (-a * u) * Real.exp (-a ^ 2 * n / 2) * killedDensity n d (d - u) := by
      intro d
      unfold P04_dens
      rw [← Real.exp_add]
      ring_nf
    rw [hexp, hexp, ← mul_sub, hT1, hG]
    have h8' : d1 + d2 - u ≤ 2 * D + L + 1 := by
      rw [hK] at hu
      have h9' : d1 ≤ D := h12.trans hd2D
      linarith [hu.1]
    have h9' : 0 ≤ d1 + d2 - u := by linarith [hu.2]
    have h10 : 0 ≤ d2 - d1 := by linarith
    calc Real.exp (-a * u) * Real.exp (-a ^ 2 * n / 2)
            * (killedDensity n d2 (d2 - u) - killedDensity n d1 (d1 - u))
        ≤ Real.exp (-a * u) * Real.exp (-a ^ 2 * n / 2)
            * (2 * (d2 - d1) * (2 * D + L + 1) * n ^ (-(3 : ℝ) / 2)) := by
          refine mul_le_mul_of_nonneg_left (hdiff.trans ?_) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn0.le _)
          exact mul_le_mul_of_nonneg_left h8' (by positivity)
      _ ≤ Real.exp (2 * (L + 1)) * Real.exp (-a ^ 2 * n / 2)
            * (2 * (d2 - d1) * (2 * D + L + 1) * n ^ (-(3 : ℝ) / 2)) := by
          have h11 : 0 ≤ 2 * D + L + 1 := by linarith
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr he) (Real.exp_nonneg _)) ?_
          exact mul_nonneg (mul_nonneg (by linarith) h11) (Real.rpow_nonneg hn0.le _)
      _ = _ := by ring
  set T3 : ℝ := Real.exp (2 * (L + 1)) * (s2 * D * (d2 - d1)) * G with hT3
  have hsecond : ∫ u in d1..d2, P04_dens a n d2 (d2 - u) ≤ ∫ _u in d1..d2, T3 := by
    refine intervalIntegral.integral_mono_on h12 (hwI _ _ _) intervalIntegrable_const
      fun u hu => ?_
    have hr : 0 ≤ d2 - u := by linarith [hu.2]
    have hr2 : d2 - u ≤ d2 - d1 := by linarith [hu.1]
    have he : a * (d2 - u - d2) ≤ 2 * (L + 1) := by
      have h5 : d2 - u - d2 ≤ 0 := by linarith [hu.1]
      have h6 : a * (d2 - u - d2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha0 h5
      linarith
    have hk : killedDensity n d2 (d2 - u) ≤ s2 * D * (d2 - d1) * n ^ (-(3 : ℝ) / 2) := by
      refine (hkb d2 _ hd20.le hr).2.trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn0.le _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hd2D hs20) hr2 hr (by positivity)
    have hsplit : Real.exp (a * (d2 - u - d2) - a ^ 2 * n / 2)
        = Real.exp (a * (d2 - u - d2)) * Real.exp (-a ^ 2 * n / 2) := by
      rw [← Real.exp_add]
      ring_nf
    unfold P04_dens
    rw [hsplit, hT3, hG]
    calc Real.exp (a * (d2 - u - d2)) * Real.exp (-a ^ 2 * n / 2) * killedDensity n d2 (d2 - u)
        ≤ Real.exp (2 * (L + 1)) * Real.exp (-a ^ 2 * n / 2)
            * (s2 * D * (d2 - d1) * n ^ (-(3 : ℝ) / 2)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he)
            (Real.exp_nonneg _)) hk (hkb d2 _ hd20.le hr).1 (by positivity)
      _ = _ := by ring
  have hsum : (P (A d2)).toReal - (P (A d1)).toReal
      ≤ (d1 + K) * T1 + (d2 - d1) * T3 := by
    rw [hPA d2 hd20, hPA d1 hd10, hshift, hshift,
      ← intervalIntegral.integral_add_adjacent_intervals (hwI d2 (-K) d1) (hwI d2 d1 d2)]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add] at hfirst
    rw [intervalIntegral.integral_const, smul_eq_mul] at hsecond
    rw [intervalIntegral.integral_sub (hwI _ _ _) (hwI _ _ _)] at hfirst
    linarith
  have hfin : (d1 + K) * T1 + (d2 - d1) * T3
      ≤ Real.exp (2 * (L + 1)) *
        (5 * (2 * D + L + 1) * (b + L + 1) + (5 / 2) * (s2 * D * (2 * b))) * G * ε := by
    have hgap : d2 - d1 = 5 * ε / 2 := by rw [hd1, hd2]; ring
    have hlen : d1 + K ≤ b + L + 1 := by rw [hd1, hK]; linarith
    have h11 : 0 ≤ 2 * D + L + 1 := by linarith
    have hT10 : 0 ≤ T1 := by
      rw [hT1, hgap]
      have : 0 ≤ 2 * (5 * ε / 2) * (2 * D + L + 1) := mul_nonneg (by linarith) h11
      exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) this) hG0.le
    have h12' : (d1 + K) * T1 ≤ (b + L + 1) * T1 := mul_le_mul_of_nonneg_right hlen hT10
    have h13 : (d2 - d1) * T3 ≤ Real.exp (2 * (L + 1)) * ((5 / 2) * (s2 * D * (2 * b)))
        * G * ε := by
      have h14 : (5 * ε / 2) * (5 * ε / 2) ≤ (5 / 2) * (2 * b) * ε := by
        have h2 : 5 * ε / 2 ≤ 2 * b := by linarith
        calc (5 * ε / 2) * (5 * ε / 2) ≤ (2 * b) * (5 * ε / 2) :=
              mul_le_mul_of_nonneg_right h2 (by linarith)
          _ = (5 / 2) * (2 * b) * ε := by ring
      have h15 := mul_le_mul_of_nonneg_left h14
        (show 0 ≤ Real.exp (2 * (L + 1)) * (s2 * D) * G from
          mul_nonneg (mul_nonneg (Real.exp_nonneg _) (mul_nonneg hs20 hD0.le)) hG0.le)
      rw [hT3, hgap]
      linear_combination h15
    have h16 : (b + L + 1) * T1
        = Real.exp (2 * (L + 1)) * (5 * (2 * D + L + 1) * (b + L + 1)) * G * ε := by
      rw [hT1, hgap]
      ring
    linear_combination h12' + h13 + h16
  have htot : (P {ω | |Mx n h ω x - b| ≤ ε ∧ mlat n - L - 1 ≤ h n x ω}).toReal
      ≤ Real.exp (2 * (L + 1)) *
        (5 * (2 * D + L + 1) * (b + L + 1) + (5 / 2) * (s2 * D * (2 * b))) * G * ε :=
    hstrip.trans (hsum.trans hfin)
  exact htot

/-- P04.  The one-point estimates. -/
theorem P04_onePoint_holds (h1 : P01_normalization) (h2 : P02_brownian) (h3 : P03_killed)
    (h9 : P09_killedBound) (h8 : S08_variance) : P04_onePoint := by
  intro χ hχ b L hb hL
  set s2 : ℝ := Real.sqrt (2 / Real.pi) with hs2
  have hs20 : 0 ≤ s2 := Real.sqrt_nonneg _
  set K0 : ℝ := Real.exp (-2 * cstar χ) with hK0
  have hK00 : 0 < K0 := Real.exp_pos _
  -- the constants
  set cl : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-b ^ 2 / 2) * (b ^ 2 / (1 + b ^ 2))
    with hcl
  have hcl0 : 0 < cl := by rw [hcl]; positivity
  set c : ℝ := Real.exp (-b) * cl * (b / 2) * (K0 / 2) with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  set D : ℝ := 2 * b with hD
  set M : ℝ := D + L + 1 with hM
  set C1 : ℝ := Real.exp (2 * (L + 1)) * (s2 * D * M ^ 2) * (2 * K0) with hC1
  set C2 : ℝ := Real.exp (2 * (L + 1)) *
    (5 * (2 * D + L + 1) * (b + L + 1) + (5 / 2) * (s2 * D * (2 * b))) * (2 * K0) with hC2
  refine ⟨c, max C1 C2, hc0, ?_⟩
  obtain ⟨hcont, hmono, hV0, htop, hint, htau, _⟩ := h8 χ hχ
  set F : ℝ → ℝ := fun N => N ^ 2 * Real.exp (-(slope (Vsc χ N)) ^ 2 * Vsc χ N / 2) *
    Vsc χ N ^ (-(3 : ℝ) / 2) with hF
  have hFlim : Tendsto F atTop (𝓝 K0) := h1 χ hχ
  have hFev : ∀ᶠ N in atTop, K0 / 2 < F N ∧ F N < 2 * K0 := by
    filter_upwards [hFlim.eventually (Ioo_mem_nhds (by linarith : K0 / 2 < K0)
      (by linarith : K0 < 2 * K0))] with N hN
    exact hN
  -- the slope is between 3/2 and 2
  have hslope : ∀ᶠ n : ℝ in atTop, 3 / 2 ≤ slope n ∧ slope n ≤ 2 := by
    have hlog : ∀ᶠ n : ℝ in atTop, Real.log n ≤ (2 / 3) * n := by
      have h := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 2 / 3 by norm_num)
      filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with n hn hn1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq,
        abs_of_nonneg (Real.log_nonneg hn1), abs_of_nonneg (by linarith : (0 : ℝ) ≤ n)] at hn
      exact hn
    filter_upwards [hlog, eventually_ge_atTop (1 : ℝ)] with n hn hn1
    have hn0 : 0 < n := by linarith
    have hl := Real.log_nonneg hn1
    unfold slope mlat
    constructor
    · rw [le_div_iff₀ hn0]; linarith
    · rw [div_le_iff₀ hn0]; linarith
  filter_upwards [hFev, htop.eventually hslope, htop.eventually_ge_atTop 1,
    eventually_ge_atTop (1 : ℝ)] with N hFN hsl hn1 hN1
  intro Ω _ P _ h Fl hin x
  set n : ℝ := Vsc χ N with hnV
  set a : ℝ := slope n with ha
  have hn0 : 0 < n := by linarith
  have hN0 : 0 < N := by linarith
  have hmn : mlat n = a * n := by
    rw [ha, slope, div_mul_cancel₀ _ hn0.ne']
  have ha0 : 0 ≤ a := by linarith [hsl.1]
  have ha2 : a ≤ 2 := hsl.2
  have hcov : ∀ x : Z4, ∀ s ∈ Set.Icc 0 n, ∀ s' ∈ Set.Icc 0 n, covH χ N s s' x x = min s s' :=
    fun x s hs s' hs' => h2 χ hχ N hN1 x s hs s' hs'
  set G : ℝ := Real.exp (-a ^ 2 * n / 2) * n ^ (-(3 : ℝ) / 2) with hG
  have hG0 : 0 < G := by
    rw [hG]
    exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hn0 _)
  have hFG : F N = N ^ 2 * G := by
    rw [hF, hG]
    dsimp only
    rw [← hnV, ← ha, mul_assoc]
  have hkb : ∀ d r : ℝ, 0 ≤ d → 0 ≤ r → 0 ≤ killedDensity n d r ∧
      killedDensity n d r ≤ s2 * d * r * n ^ (-(3 : ℝ) / 2) := fun d r hd hr =>
    h9.1 n d r hn0 hd hr
  have hprob : ∀ d K : ℝ, 0 < d → 0 < d + K →
      P {ω | (∀ s ∈ Set.Icc 0 n, h s x ω - a * s ≤ d) ∧ a * n - K ≤ h n x ω}
        = ENNReal.ofReal (∫ r in (0 : ℝ)..(d + K), P04_dens a n d r) := fun d K hd hdK =>
    P04_prob h3 hn0 hnV hcov P h Fl hin x hd hdK fun r hr => (hkb d r hd.le hr.1.le).1
  have hdens0 : ∀ d r : ℝ, 0 ≤ d → 0 ≤ r → 0 ≤ P04_dens a n d r := fun d r hd hr =>
    mul_nonneg (Real.exp_nonneg _) (hkb d r hd hr).1
  have hII : ∀ d p q : ℝ, IntervalIntegrable (P04_dens a n d) volume p q := fun d p q =>
    (P04_dens_continuous a n d).intervalIntegrable p q
  -- the event `E_x`
  have hEv : {ω | Ev n b L h ω x}
      = {ω | (∀ s ∈ Set.Icc 0 n, h s x ω - a * s ≤ b) ∧ a * n - L ≤ h n x ω} := by
    ext ω
    simp only [Ev, Below, hmn, ← ha, Set.mem_ofPred_eq]
  have hbL : 0 < b + L := by linarith
  have hPE : (P {ω | Ev n b L h ω x}).toReal = ∫ r in (0 : ℝ)..(b + L), P04_dens a n b r := by
    rw [hEv, hprob b L hb hbL, ENNReal.toReal_ofReal]
    exact intervalIntegral.integral_nonneg hbL.le fun r hr => hdens0 b r hb.le hr.1
  have hbD : b ≤ D := by rw [hD]; linarith
  have hD0 : 0 < D := by rw [hD]; linarith
  -- upper bound of the density
  have hup : ∀ d r : ℝ, 0 ≤ d → d ≤ D → 0 ≤ r → r ≤ d + L + 1 →
      P04_dens a n d r ≤ Real.exp (2 * (L + 1)) * (s2 * D * M) * G := by
    intro d r hd hdD hr hrd
    have he : a * (r - d) ≤ 2 * (L + 1) := by
      have h5 : a * (r - d) ≤ a * (L + 1) := mul_le_mul_of_nonneg_left (by linarith) ha0
      exact h5.trans (mul_le_mul_of_nonneg_right ha2 (by linarith))
    have hrM : r ≤ M := by rw [hM]; linarith
    have hk : killedDensity n d r ≤ s2 * D * M * n ^ (-(3 : ℝ) / 2) := by
      refine (hkb d r hd hr).2.trans ?_
      have : s2 * d * r ≤ s2 * D * M := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hdD hs20) hrM hr ?_
        positivity
      exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hn0.le _)
    unfold P04_dens
    have hsplit : Real.exp (a * (r - d) - a ^ 2 * n / 2)
        = Real.exp (a * (r - d)) * Real.exp (-a ^ 2 * n / 2) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hsplit, hG]
    calc Real.exp (a * (r - d)) * Real.exp (-a ^ 2 * n / 2) * killedDensity n d r
        ≤ Real.exp (2 * (L + 1)) * Real.exp (-a ^ 2 * n / 2)
            * (s2 * D * M * n ^ (-(3 : ℝ) / 2)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he)
            (Real.exp_nonneg _)) hk (hkb d r hd hr).1 (by positivity)
      _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩
  · -- lower bound
    rw [hPE]
    have hlow : Real.exp (-b) * cl * G * (b / 2) ≤ ∫ r in (0 : ℝ)..(b + L), P04_dens a n b r := by
      have hsub : ∫ r in (b / 2)..b, P04_dens a n b r ≤ ∫ r in (0 : ℝ)..(b + L), P04_dens a n b r :=
          by
        refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
          ?_ (hII b 0 (b + L))
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        exact hdens0 b r hb.le hr.1.le
      have hge : ∫ _r in (b / 2)..b, Real.exp (-b) * cl * G
          ≤ ∫ r in (b / 2)..b, P04_dens a n b r := by
        refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (hII _ _ _) fun r hr => ?_
        have hk := P04_lower (n := n) (b := b) (r := r) hn1 hb hr.1 hr.2
        rw [← hcl] at hk
        have he : -b ≤ a * (r - b) := by
          have h5 : -(b / 2) ≤ r - b := by linarith [hr.1]
          have h6 : a * -(b / 2) ≤ a * (r - b) := mul_le_mul_of_nonneg_left h5 ha0
          have h7 : -b ≤ a * -(b / 2) := by
            have := mul_le_mul_of_nonneg_right ha2 (show 0 ≤ b / 2 by positivity)
            linarith
          linarith
        have hsplit : Real.exp (a * (r - b) - a ^ 2 * n / 2)
            = Real.exp (a * (r - b)) * Real.exp (-a ^ 2 * n / 2) := by
          rw [← Real.exp_add]
          ring_nf
        unfold P04_dens
        rw [hsplit, hG]
        calc Real.exp (-b) * cl * (Real.exp (-a ^ 2 * n / 2) * n ^ (-(3 : ℝ) / 2))
            = Real.exp (-b) * Real.exp (-a ^ 2 * n / 2) * (cl * n ^ (-(3 : ℝ) / 2)) := by ring
          _ ≤ Real.exp (a * (r - b)) * Real.exp (-a ^ 2 * n / 2) * killedDensity n b r := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he)
                (Real.exp_nonneg _)) hk ?_ (by positivity)
              exact mul_nonneg hcl0.le (Real.rpow_nonneg hn0.le _)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hge
      refine le_trans (le_of_eq ?_) (hge.trans hsub)
      ring
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow (sq_nonneg N))
    have : N ^ 2 * (Real.exp (-b) * cl * G * (b / 2))
        = Real.exp (-b) * cl * (b / 2) * F N := by rw [hFG]; ring
    rw [this, hc]
    exact mul_le_mul_of_nonneg_left hFN.1.le (by positivity)
  · -- upper bound
    rw [hPE]
    refine le_trans ?_ (le_max_left _ _)
    have hbound : ∫ r in (0 : ℝ)..(b + L), P04_dens a n b r
        ≤ ∫ _r in (0 : ℝ)..(b + L), Real.exp (2 * (L + 1)) * (s2 * D * M) * G :=
      intervalIntegral.integral_mono_on hbL.le (hII _ _ _) intervalIntegrable_const fun r hr =>
        hup b r hb.le hbD hr.1 (by linarith [hr.2])
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hbound
    have hbLM : b + L ≤ M := by rw [hM]; linarith
    have hbound2 : ∫ r in (0 : ℝ)..(b + L), P04_dens a n b r
        ≤ Real.exp (2 * (L + 1)) * (s2 * D * M ^ 2) * G := by
      refine hbound.trans ?_
      have h0 : 0 ≤ Real.exp (2 * (L + 1)) * (s2 * D * M) * G := by
        have : 0 ≤ M := by linarith
        positivity
      refine (mul_le_mul_of_nonneg_right hbLM h0).trans (le_of_eq ?_)
      ring
    refine (mul_le_mul_of_nonneg_left hbound2 (sq_nonneg N)).trans ?_
    have : N ^ 2 * (Real.exp (2 * (L + 1)) * (s2 * D * M ^ 2) * G)
        = Real.exp (2 * (L + 1)) * (s2 * D * M ^ 2) * F N := by rw [hFG]; ring
    rw [this, hC1]
    have hM0 : 0 ≤ M := by linarith
    exact mul_le_mul_of_nonneg_left hFN.2.le (by positivity)
  · -- the strip
    intro ε hε hεm
    have hε1 : ε < 1 := hεm.trans_le (min_le_left _ _)
    have hεb : ε < b / 2 := hεm.trans_le (min_le_right _ _)
    have htot := P04_strip (s2 := s2) hn1 ha.symm ha0 ha2 hb hL hε hε1 hεb hs20 P h x
      (fun ω => hin.continuous x ω) (fun s => hin.measurable_h s x) hmn hkb hprob
    rw [← hG, ← hD] at htot
    rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right htot (sq_nonneg N)).trans ?_
    have h17 : Real.exp (2 * (L + 1)) *
          (5 * (2 * D + L + 1) * (b + L + 1) + (5 / 2) * (s2 * D * (2 * b))) * G * ε * N ^ 2
        = Real.exp (2 * (L + 1)) *
          (5 * (2 * D + L + 1) * (b + L + 1) + (5 / 2) * (s2 * D * (2 * b))) * F N * ε := by
      rw [hFG]; ring
    rw [h17]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) hε.le
    rw [hC2]
    have h11 : 0 ≤ 2 * D + L + 1 := by linarith
    refine mul_le_mul_of_nonneg_left hFN.2.le (mul_nonneg (Real.exp_nonneg _) (add_nonneg ?_ ?_))
    · exact mul_nonneg (mul_nonneg (by norm_num) h11) (by linarith)
    · exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hs20 hD0.le) (by linarith))

end D4
