-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
E09, step 6 (l.1166-1176): the data of prop:evolution on the new space.

Given copies on a second space, with the same laws, and limits `X'`, `F'`, `f'` of the copies
with the law of `(X, F, f)`, the data of `EvData` hold along a subsequence with the one triple
`(X', F', f')`.  The laws move by equality of laws; the limit field is a measurable function of
the paths, read off the Riemann sums of `X`; the uniform convergences are countably many
inequalities, whose probability is the same for the copy.
-/
import D4.Pieces.Evolution
import D4.Pieces.Scales

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### Laws -/

section Laws

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {P' : Measure Ω'}

/-- A process with the law of a Gaussian process is Gaussian. -/
private theorem E09_transfer_gaussian {T : Type*} (X : T → Ω → ℝ) (Y : T → Ω' → ℝ)
    (h : IdentDistrib (fun ω t => X t ω) (fun ω t => Y t ω) P P')
    (hX : IsGaussianProcess X P) : IsGaussianProcess Y P' := by
  refine ⟨fun I => ?_⟩
  have hI : IdentDistrib (fun ω => I.restrict (X · ω)) (fun ω => I.restrict (Y · ω)) P P' :=
    h.comp (u := fun q : T → ℝ => I.restrict q) (Finset.measurable_restrict I)
  refine ⟨hI.aemeasurable_snd, ?_⟩
  have := (hX.hasGaussianLaw I).isGaussian_map
  rwa [hI.map_eq] at this

private theorem E09_transfer_indep {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [IsFiniteMeasure P] [IsFiniteMeasure P'] {f : Ω → α} {g : Ω → β} {f' : Ω' → α} {g' : Ω' → β}
    (h : IdentDistrib (fun ω => (f ω, g ω)) (fun ω => (f' ω, g' ω)) P P')
    (mf : Measurable f) (mg : Measurable g) (mf' : Measurable f') (mg' : Measurable g')
    (hi : IndepFun f g P) : IndepFun f' g' P' := by
  rw [indepFun_iff_map_prod_eq_prod_map_map mf'.aemeasurable mg'.aemeasurable]
  rw [indepFun_iff_map_prod_eq_prod_map_map mf.aemeasurable mg.aemeasurable] at hi
  have h1 : P.map f = P'.map f' := (h.comp measurable_fst).map_eq
  have h2 : P.map g = P'.map g' := (h.comp measurable_snd).map_eq
  rw [← h.map_eq, hi, h1, h2]

/-- Convergence in `L²` under a dominating function. -/
private theorem E09_transfer_dct {f : ℕ → Ω → ℝ} {g G : Ω → ℝ} (hG : MemLp G 2 P)
    (hf : ∀ m, AEStronglyMeasurable (f m) P) (hg : AEStronglyMeasurable g P)
    (hb : ∀ m, ∀ᵐ ω ∂P, |f m ω - g ω| ≤ G ω)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun m => f m ω) atTop (𝓝 (g ω))) :
    Tendsto (fun m => eLpNorm (fun ω => f m ω - g ω) 2 P) atTop (𝓝 0) := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have e : ∀ u : Ω → ℝ, AEStronglyMeasurable u P →
      eLpNorm u 2 P = (∫⁻ ω, ‖u ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) := by
    intro u hu
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hu, h2]
  have hfin : ∫⁻ ω, ‖G ω‖ₑ ^ (2 : ℝ) ∂P ≠ ∞ := by
    intro htop
    have h1 := hG.eLpNorm_lt_top
    rw [e G hG.aestronglyMeasurable, htop, ENNReal.top_rpow_of_pos (by norm_num)] at h1
    exact lt_irrefl _ h1
  have h1 : Tendsto (fun m => ∫⁻ ω, ‖f m ω - g ω‖ₑ ^ (2 : ℝ) ∂P) atTop
      (𝓝 (∫⁻ _, 0 ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun ω => ‖G ω‖ₑ ^ (2 : ℝ))
      (fun m => ((hf m).sub hg).enorm.pow_const _) (fun m => ?_) hfin ?_
    · filter_upwards [hb m] with ω hω
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (hω.trans (le_abs_self _))
    · filter_upwards [hlim] with ω hω
      have h3 : Tendsto (fun m => f m ω - g ω) atTop (𝓝 0) := by
        simpa using hω.sub_const (g ω)
      have h4 := (ENNReal.continuous_rpow_const (y := 2)).tendsto _ |>.comp h3.enorm
      simpa [Function.comp_def] using h4
  rw [lintegral_zero] at h1
  have h5 := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto _ |>.comp h1
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h5
  refine h5.congr fun m => ?_
  exact (e _ ((hf m).sub hg)).symm

end Laws

/-! ### The paths as variables -/

private noncomputable def E09_transfer_pt (n : ℕ) (x : E4) : E4 :=
  ((n : ℝ) + 1)⁻¹ • toE (cell ((n : ℝ) + 1) x)

private theorem E09_transfer_cell_measurable (N : ℝ) : Measurable (cell N) := by
  refine Measurable.of_eval fun i => ?_
  unfold cell
  exact Int.measurable_floor.comp (by fun_prop)

private theorem E09_transfer_pt_dist (n : ℕ) (x : E4) :
    ‖E09_transfer_pt n x - x‖ ≤ 2 * ((n : ℝ) + 1)⁻¹ := by
  set c : ℝ := (n : ℝ) + 1 with hc
  have hc0 : 0 < c := by positivity
  have h1 : ∀ i, ‖(E09_transfer_pt n x - x) i‖ ^ 2 ≤ (c⁻¹) ^ 2 := by
    intro i
    have e : (E09_transfer_pt n x - x) i = c⁻¹ * ((⌊c * x i⌋ : ℝ) - c * x i) := by
      have e1 : (E09_transfer_pt n x - x) i = c⁻¹ * (⌊c * x i⌋ : ℝ) - x i := rfl
      rw [e1]
      field_simp
    have h2 : |(⌊c * x i⌋ : ℝ) - c * x i| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [Int.floor_le (c * x i), Int.lt_floor_add_one (c * x i)]
    rw [e, Real.norm_eq_abs, sq_abs, mul_pow]
    have h3 : ((⌊c * x i⌋ : ℝ) - c * x i) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) h2
    exact (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans_eq (mul_one _)
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
  refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- The `n`-th Riemann sum of the pairing of the path at scale `l` with `φ`. -/
private noncomputable def E09_transfer_J (φ : E4 → ℝ) (l : ℝ≥0) (n : ℕ) (q : ℝ≥0 × E4 → ℝ) :
    ℝ := ∫ x, q (l, E09_transfer_pt n x) * φ x

/-- The pairing as a measurable function of the whole path. -/
private noncomputable def E09_transfer_Phi (φ : E4 → ℝ) (l : ℝ≥0) (q : ℝ≥0 × E4 → ℝ) : ℝ :=
  limsup (fun n => E09_transfer_J φ l n q) atTop

private theorem E09_transfer_Phi_measurable {φ : E4 → ℝ} (hφ : Measurable φ) (l : ℝ≥0) :
    Measurable (E09_transfer_Phi φ l) := by
  refine Measurable.limsup fun n => ?_
  have h1 : Measurable fun r : (ℝ≥0 × E4 → ℝ) × Z4 => r.1 (l, ((n : ℝ) + 1)⁻¹ • toE r.2) :=
    measurable_from_prod_countable_left fun z =>
      measurable_pi_apply (l, ((n : ℝ) + 1)⁻¹ • toE z)
  have h2 : Measurable fun p : (ℝ≥0 × E4 → ℝ) × E4 => p.1 (l, E09_transfer_pt n p.2) :=
    h1.comp (measurable_fst.prodMk ((E09_transfer_cell_measurable _).comp measurable_snd))
  have h3 : Measurable (Function.uncurry fun (q : ℝ≥0 × E4 → ℝ) (x : E4) =>
      q (l, E09_transfer_pt n x) * φ x) := h2.mul (hφ.comp measurable_snd)
  exact (h3.stronglyMeasurable.integral_prod_right (ν := volume)).measurable

private theorem E09_transfer_Phi_eq {φ : E4 → ℝ} (hφ : Continuous φ) (hφs : HasCompactSupport φ)
    (l : ℝ≥0) (q : ℝ≥0 × E4 → ℝ) (hq : Continuous fun x => q (l, x)) :
    E09_transfer_Phi φ l q = ∫ x, q (l, x) * φ x := by
  refine Tendsto.limsup_eq ?_
  obtain ⟨R, hR⟩ := hφs.isCompact.isBounded.subset_closedBall (0 : E4)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E4) (R + 2)).exists_bound_of_continuousOn
    hq.continuousOn
  have hpt : ∀ x, Tendsto (fun n => E09_transfer_pt n x) atTop (𝓝 x) := by
    intro x
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => E09_transfer_pt_dist n x) ?_
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    simpa [one_div] using this
  have hptm : ∀ n, Measurable fun x => E09_transfer_pt n x := fun n => by
    have h1 : Measurable fun z : Z4 => ((n : ℝ) + 1)⁻¹ • toE z := measurable_of_countable _
    exact h1.comp (E09_transfer_cell_measurable _)
  refine tendsto_integral_of_dominated_convergence (fun x => C * ‖φ x‖)
    (fun n => ?_) ?_ (fun n => ?_) ?_
  · exact ((hq.measurable.comp (hptm n)).mul hφ.measurable).aestronglyMeasurable
  · exact ((hφ.integrable_of_hasCompactSupport hφs).norm).const_mul C
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : φ x = 0
    · simp [hx]
    have hxR : ‖x‖ ≤ R := by
      have := hR (subset_tsupport φ hx)
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right (hC _ ?_) (norm_nonneg _)
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := E09_transfer_pt_dist n x
    have h2 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
    have h3 := norm_le_norm_add_norm_sub' (E09_transfer_pt n x) x
    linarith
  · exact Eventually.of_forall fun x => ((hq.tendsto x).comp (hpt x)).mul_const _

/-- The pairing of a lattice field at time `V` with `φ`, as a function of the whole field. -/
private theorem E09_transfer_pair_measurable {φ : E4 → ℝ} (hφ : Measurable φ) (N V : ℝ) :
    Measurable fun q : ℝ × Z4 → ℝ => latticePairing N (fun x => q (V, x)) φ := by
  have h1 : Measurable fun r : (ℝ × Z4 → ℝ) × Z4 => r.1 (V, r.2) :=
    measurable_from_prod_countable_left fun z => measurable_pi_apply (V, z)
  have h2 : Measurable fun p : (ℝ × Z4 → ℝ) × E4 => p.1 (V, cell N p.2) :=
    h1.comp (measurable_fst.prodMk ((E09_transfer_cell_measurable _).comp measurable_snd))
  have h3 : Measurable (Function.uncurry fun (q : ℝ × Z4 → ℝ) (z : E4) =>
      q (V, cell N z) * φ z) := h2.mul (hφ.comp measurable_snd)
  exact (h3.stronglyMeasurable.integral_prod_right (ν := volume)).measurable

/-! ### The limit field and the fine convergence -/

section Fine

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {P' : Measure Ω'}

/-- The limit of the tests of `X` is a measurable function of the path. -/
private theorem E09_transfer_Psi (X : ℝ≥0 → E4 → Ω → ℝ) (Xlim : (E4 → ℝ) → Ω → ℝ)
    (mX : ∀ l x, Measurable (X l x)) (cX : ∀ ω, Continuous fun p : ℝ≥0 × E4 => X p.1 p.2 ω)
    (hs : IsScaleLimit P X Xlim) (φ : E4 → ℝ) (hφ : IsTestFn Set.univ φ) :
    ∃ Ψ : (ℝ≥0 × E4 → ℝ) → ℝ, Measurable Ψ ∧
      (fun ω => Ψ fun p => X p.1 p.2 ω) =ᵐ[P] Xlim φ := by
  have hφc : Continuous φ := hφ.1.continuous
  have hφs : HasCompactSupport φ := hφ.2.1
  have hXm : Measurable fun ω (p : ℝ≥0 × E4) => X p.1 p.2 ω :=
    Measurable.of_eval fun p => mX _ _
  have hI : ∀ (l : ℝ≥0) ω, E09_transfer_Phi φ l (fun p => X p.1 p.2 ω) = ∫ x, X l x ω * φ x :=
    fun l ω => E09_transfer_Phi_eq hφc hφs l _ ((cX ω).comp (by fun_prop : Continuous
      fun x : E4 => (l, x)))
  have hm : ∀ n : ℕ, AEStronglyMeasurable
      (fun ω => E09_transfer_Phi φ n fun p => X p.1 p.2 ω) P := fun n =>
    ((E09_transfer_Phi_measurable hφc.measurable _).comp hXm).aestronglyMeasurable
  have hlim : Tendsto (fun n : ℕ => eLpNorm
      ((fun ω => E09_transfer_Phi φ n fun p => X p.1 p.2 ω) - Xlim φ) 2 P) atTop (𝓝 0) := by
    refine ((hs φ hφ).2.comp tendsto_natCast_atTop_atTop).congr fun n => ?_
    refine congrArg (fun u => eLpNorm u 2 P) (funext fun ω => ?_)
    simp [hI]
  obtain ⟨ns, _, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hlim).exists_seq_tendsto_ae
  refine ⟨fun q => limsup (fun i => E09_transfer_Phi φ (ns i) q) atTop,
    Measurable.limsup fun i => E09_transfer_Phi_measurable hφc.measurable _, ?_⟩
  filter_upwards [hae] with ω hω
  exact hω.limsup_eq

/-- The limit field on the new space, and the two convergences to it. -/
private theorem E09_transfer_limit [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (X : ℝ≥0 → E4 → Ω → ℝ) (Xlim : (E4 → ℝ) → Ω → ℝ)
    (mX : ∀ l x, Measurable (X l x)) (cX : ∀ ω, Continuous fun p : ℝ≥0 × E4 => X p.1 p.2 ω)
    (hs : IsScaleLimit P X Xlim)
    (Xc : ℕ → ℝ≥0 → E4 → Ω' → ℝ) (X' : ℝ≥0 → E4 → Ω' → ℝ)
    (mXc : ∀ k l x, Measurable (Xc k l x))
    (cXc : ∀ k ω, Continuous fun p : ℝ≥0 × E4 => Xc k p.1 p.2 ω)
    (cX' : ∀ ω, Continuous fun p : ℝ≥0 × E4 => X' p.1 p.2 ω)
    (mX' : ∀ l x, Measurable (X' l x))
    (law : ∀ k, IdentDistrib (fun ω (p : ℝ≥0 × E4) => X p.1 p.2 ω)
      (fun ω (p : ℝ≥0 × E4) => Xc k p.1 p.2 ω) P P')
    (lawlim : IdentDistrib (fun ω (p : ℝ≥0 × E4) => X p.1 p.2 ω)
      (fun ω (p : ℝ≥0 × E4) => X' p.1 p.2 ω) P P')
    (conv : ∀ᵐ ω ∂P', ∀ (S : ℝ≥0) (R : ℝ), TendstoUniformlyOn
      (fun k (p : ℝ≥0 × E4) => Xc k p.1 p.2 ω) (fun p => X' p.1 p.2 ω) atTop
      (Set.Icc 0 S ×ˢ Metric.closedBall 0 R))
    (φ : E4 → ℝ) (hφ : IsTestFn Set.univ φ) :
    ∃ Ψ : (ℝ≥0 × E4 → ℝ) → ℝ, Measurable Ψ ∧
      ((fun ω => Ψ fun p => X p.1 p.2 ω) =ᵐ[P] Xlim φ) ∧
      MemLp (fun ω => Ψ fun p => X' p.1 p.2 ω) 2 P' ∧
      Tendsto (fun l : ℝ≥0 => eLpNorm
        (fun ω => (∫ x, X' l x ω * φ x) - Ψ fun p => X' p.1 p.2 ω) 2 P') atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm
        (fun ω => (Ψ fun p => Xc k p.1 p.2 ω) - Ψ fun p => X' p.1 p.2 ω) 2 P') atTop (𝓝 0) := by
  obtain ⟨Ψ, mΨ, hΨ⟩ := E09_transfer_Psi X Xlim mX cX hs φ hφ
  have hφc : Continuous φ := hφ.1.continuous
  have hφs : HasCompactSupport φ := hφ.2.1
  have hXm : Measurable fun ω (p : ℝ≥0 × E4) => X p.1 p.2 ω :=
    Measurable.of_eval fun p => mX _ _
  have hsec : ∀ l : ℝ≥0, Continuous fun x : E4 => (l, x) := fun l => by fun_prop
  have hI : ∀ (l : ℝ≥0) ω, E09_transfer_Phi φ l (fun p => X p.1 p.2 ω) = ∫ x, X l x ω * φ x :=
    fun l ω => E09_transfer_Phi_eq hφc hφs l _ ((cX ω).comp (hsec l))
  have hI' : ∀ (l : ℝ≥0) ω, E09_transfer_Phi φ l (fun p => X' p.1 p.2 ω)
      = ∫ x, X' l x ω * φ x :=
    fun l ω => E09_transfer_Phi_eq hφc hφs l _ ((cX' ω).comp (hsec l))
  have hIc : ∀ k (l : ℝ≥0) ω, E09_transfer_Phi φ l (fun p => Xc k p.1 p.2 ω)
      = ∫ x, Xc k l x ω * φ x :=
    fun k l ω => E09_transfer_Phi_eq hφc hφs l _ ((cXc k ω).comp (hsec l))
  have hΨP : MemLp (fun ω => Ψ fun p => X p.1 p.2 ω) 2 P := (hs φ hφ).1.ae_eq hΨ.symm
  have hdiff : ∀ l : ℝ≥0, Measurable fun q => E09_transfer_Phi φ l q - Ψ q := fun l =>
    (E09_transfer_Phi_measurable hφc.measurable l).sub mΨ
  -- the distance of the pairing at scale `l` to the limit
  have hA : Tendsto (fun l : ℝ≥0 => eLpNorm
      (fun ω => E09_transfer_Phi φ l (fun p => X p.1 p.2 ω) - Ψ fun p => X p.1 p.2 ω) 2 P)
      atTop (𝓝 0) := by
    refine (hs φ hφ).2.congr fun l => eLpNorm_congr_ae ?_
    filter_upwards [hΨ] with ω hω
    rw [hI, hω]
  refine ⟨Ψ, mΨ, hΨ, (lawlim.comp mΨ).memLp_iff.1 hΨP, ?_, ?_⟩
  · refine hA.congr fun l => ?_
    refine ((lawlim.comp (hdiff l)).eLpNorm_eq 2).trans ?_
    exact congrArg (fun u => eLpNorm u 2 P') (funext fun ω => by
      simp only [Function.comp_apply, hI'])
  · rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have hε5 : 0 < ε / 5 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
    set cl : ℝ → ℝ → ℝ := fun M y => max (-M) (min y M) with hcl
    have clm : ∀ M, Measurable (cl M) := fun M => by
      simp only [hcl]; fun_prop
    have clc : ∀ M, Continuous (cl M) := fun M => by
      simp only [hcl]; fun_prop
    have clb : ∀ M : ℝ, 0 ≤ M → ∀ y, |cl M y| ≤ M := by
      intro M hM y
      simp only [hcl, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
    have clL : ∀ M y z, |cl M y - cl M z| ≤ |y - z| := by
      intro M y z
      simp only [hcl]
      rw [max_comm (-M), max_comm (-M)]
      exact (abs_max_sub_max_le_abs _ _ _).trans (abs_min_sub_min_le_max y M z M |>.trans
        (by rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]))
    have cls : ∀ M : ℝ, 0 ≤ M → ∀ y, |cl M y - y| ≤ |y| := by
      intro M hM y
      simp only [hcl]
      rcases le_total y M with h1 | h1 <;> rcases le_total (-M) y with h2 | h2
      · rw [min_eq_left h1, max_eq_right h2, sub_self, abs_zero]
        exact abs_nonneg _
      · rw [min_eq_left h1, max_eq_left h2, abs_of_nonneg (by linarith),
          abs_of_nonpos (by linarith)]
        linarith
      · rw [min_eq_right h1, max_eq_right (by linarith), abs_of_nonpos (by linarith),
          abs_of_nonneg (by linarith)]
        linarith
      · have : M = 0 := by linarith
        subst this
        rw [min_eq_right h1, neg_zero, max_self, zero_sub, abs_neg]
    -- the limit is close to its truncation
    have hB : Tendsto (fun M : ℕ => eLpNorm (fun ω => cl M (Ψ fun p => X p.1 p.2 ω)
        - Ψ fun p => X p.1 p.2 ω) 2 P) atTop (𝓝 0) := by
      refine E09_transfer_dct (f := fun (M : ℕ) ω => cl M (Ψ fun p => X p.1 p.2 ω))
        (g := fun ω => Ψ fun p => X p.1 p.2 ω) hΨP.norm
        (fun M => ((clm M).comp (mΨ.comp hXm)).aestronglyMeasurable)
        (mΨ.comp hXm).aestronglyMeasurable (fun M => Eventually.of_forall fun ω => ?_)
        (Eventually.of_forall fun ω => ?_)
      · rw [Real.norm_eq_abs]
        exact cls _ (Nat.cast_nonneg _) _
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
          |Ψ fun p => X p.1 p.2 ω|] with M hM
        obtain ⟨h1, h2⟩ := abs_le.1 hM
        simp only [hcl]
        rw [min_eq_left h2, max_eq_right h1]
    obtain ⟨M, hM⟩ := (hB.eventually (eventually_le_nhds hε5)).exists
    obtain ⟨l, hl⟩ := (hA.eventually (eventually_le_nhds hε5)).exists
    set g : (ℝ≥0 × E4 → ℝ) → ℝ := fun q => cl M (E09_transfer_Phi φ l q) with hg
    have mg : Measurable g := (clm _).comp (E09_transfer_Phi_measurable hφc.measurable l)
    have hgP : eLpNorm (fun ω => (g fun p => X p.1 p.2 ω) - Ψ fun p => X p.1 p.2 ω) 2 P
        ≤ ε / 5 + ε / 5 := by
      have e : (fun ω => (g fun p => X p.1 p.2 ω) - Ψ fun p => X p.1 p.2 ω)
          = (fun ω => (g fun p => X p.1 p.2 ω) - cl M (Ψ fun p => X p.1 p.2 ω))
            + fun ω => cl M (Ψ fun p => X p.1 p.2 ω) - Ψ fun p => X p.1 p.2 ω := by
        funext ω; simp only [Pi.add_apply]; ring
      rw [e]
      refine (eLpNorm_add_le one_le_two).trans (add_le_add (le_trans ?_ hl) hM)
      refine eLpNorm_mono ((mg.comp hXm).sub ((clm _).comp (mΨ.comp hXm))).aestronglyMeasurable
        fun ω => ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact clL _ _ _
    have hmid : Tendsto (fun k => eLpNorm
        (fun ω => (g fun p => Xc k p.1 p.2 ω) - g fun p => X' p.1 p.2 ω) 2 P') atTop (𝓝 0) := by
      have hXcm : ∀ k, Measurable fun ω (p : ℝ≥0 × E4) => Xc k p.1 p.2 ω := fun k =>
        Measurable.of_eval fun p => mXc _ _ _
      have hX'm : Measurable fun ω (p : ℝ≥0 × E4) => X' p.1 p.2 ω :=
        Measurable.of_eval fun p => mX' _ _
      refine E09_transfer_dct (f := fun k ω => g fun p => Xc k p.1 p.2 ω)
        (g := fun ω => g fun p => X' p.1 p.2 ω) (memLp_const (2 * (M : ℝ)))
        (fun k => (mg.comp (hXcm k)).aestronglyMeasurable) (mg.comp hX'm).aestronglyMeasurable
        (fun k => Eventually.of_forall fun ω => ?_) ?_
      · have h1 := clb M (Nat.cast_nonneg _) (E09_transfer_Phi φ l fun p => Xc k p.1 p.2 ω)
        have h2 := clb M (Nat.cast_nonneg _) (E09_transfer_Phi φ l fun p => X' p.1 p.2 ω)
        have h3 := abs_sub (g fun p => Xc k p.1 p.2 ω) (g fun p => X' p.1 p.2 ω)
        simp only [hg] at h3 ⊢
        linarith
      · filter_upwards [conv] with ω hω
        refine ((clc _).tendsto _).comp ?_
        simp only [hIc, hI']
        obtain ⟨R, hR⟩ := hφs.isCompact.isBounded.subset_closedBall (0 : E4)
        have hu : TendstoUniformlyOn (fun k x => Xc k l x ω) (fun x => X' l x ω) atTop
            (Metric.closedBall 0 R) := by
          refine ((hω l R).comp fun x : E4 => (l, x)).mono fun x hx => ?_
          exact Set.mk_mem_prod ⟨zero_le, le_rfl⟩ hx
        have hcont : ∀ k, Continuous fun x => Xc k l x ω := fun k => (cXc k ω).comp (hsec l)
        have hcont' : Continuous fun x => X' l x ω := (cX' ω).comp (hsec l)
        obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E4) R).exists_bound_of_continuousOn
          hcont'.continuousOn
        refine tendsto_integral_filter_of_dominated_convergence (fun x => (C + 1) * ‖φ x‖)
          (Eventually.of_forall fun k =>
            ((hcont k).mul hφc).aestronglyMeasurable) ?_
          ((hφc.integrable_of_hasCompactSupport hφs).norm.const_mul (C + 1)) ?_
        · filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu 1 one_pos] with k hk
          refine Eventually.of_forall fun x => ?_
          by_cases hx : φ x = 0
          · simp [hx]
          have hxR := hR (subset_tsupport φ hx)
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have h1 := hk x hxR
          rw [dist_comm, dist_eq_norm] at h1
          have h2 := norm_le_norm_add_norm_sub' (Xc k l x ω) (X' l x ω)
          have h3 := hC x hxR
          linarith
        · refine Eventually.of_forall fun x => ?_
          by_cases hx : φ x = 0
          · simp [hx]
          exact (hu.tendsto_at (hR (subset_tsupport φ hx))).mul_const _
    filter_upwards [hmid.eventually (eventually_le_nhds hε5)] with k hk
    have hXcm : Measurable fun ω (p : ℝ≥0 × E4) => Xc k p.1 p.2 ω :=
      Measurable.of_eval fun p => mXc _ _ _
    have hX'm : Measurable fun ω (p : ℝ≥0 × E4) => X' p.1 p.2 ω :=
      Measurable.of_eval fun p => mX' _ _
    have mdiff : Measurable fun q => g q - Ψ q := mg.sub mΨ
    have h1 : eLpNorm (fun ω => (g fun p => Xc k p.1 p.2 ω) - Ψ fun p => Xc k p.1 p.2 ω) 2 P'
        ≤ ε / 5 + ε / 5 :=
      (((law k).comp mdiff).eLpNorm_eq 2).symm.le.trans hgP
    have h2 : eLpNorm (fun ω => (g fun p => X' p.1 p.2 ω) - Ψ fun p => X' p.1 p.2 ω) 2 P'
        ≤ ε / 5 + ε / 5 :=
      ((lawlim.comp mdiff).eLpNorm_eq 2).symm.le.trans hgP
    have e : (fun ω => (Ψ fun p => Xc k p.1 p.2 ω) - Ψ fun p => X' p.1 p.2 ω)
        = (((fun ω => (g fun p => Xc k p.1 p.2 ω) - g fun p => X' p.1 p.2 ω)
          - fun ω => (g fun p => Xc k p.1 p.2 ω) - Ψ fun p => Xc k p.1 p.2 ω)
          + fun ω => (g fun p => X' p.1 p.2 ω) - Ψ fun p => X' p.1 p.2 ω) := by
      funext ω; simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [e]
    refine (eLpNorm_add_le one_le_two).trans ?_
    refine (add_le_add ((eLpNorm_sub_le one_le_two).trans (add_le_add hk h1)) h2).trans ?_
    refine le_of_eq ?_
    have h5 : (5 : ℝ≥0∞) * (ε / 5) = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
    conv_rhs => rw [← h5]
    ring

end Fine

/-! ### The uniform convergences as events -/

/-- The fields with `N = Nk k`, together with `(X, F, f)`. -/
private abbrev E09_transfer_Q : Type :=
  (ℝ × Z4 → ℝ) × (Z4 → ℝ) × (Z4 → ℝ) × (ℝ≥0 × E4 → ℝ) × (E4 → ℝ) × (E4 → ℝ)

private noncomputable def E09_transfer_rat (v : Fin 4 → ℚ) : E4 :=
  WithLp.toLp 2 fun i => (v i : ℝ)

/-- The three approximations, with error `1 / (j + 1)`, on countably many points. -/
private def E09_transfer_good (N : ℝ) (j : ℕ) : Set E09_transfer_Q :=
  {q | (∀ s : ℚ, ∀ v : Fin 4 → ℚ, 0 ≤ (s : ℝ) → (s : ℝ) ≤ j + 1 →
      (∀ i, |(v i : ℝ)| < j + 1) →
      |q.1 ((s : ℝ), cell N (E09_transfer_rat v))
        - q.2.2.2.1 ((s : ℝ).toNNReal, E09_transfer_rat v)| ≤ 1 / ((j : ℝ) + 1)) ∧
    (∀ v : Fin 4 → ℚ, (∀ i, |(v i : ℝ)| < j + 1) →
      |q.2.1 (cell N (E09_transfer_rat v)) - q.2.2.2.2.1 (E09_transfer_rat v)|
        ≤ 1 / ((j : ℝ) + 1)) ∧
    ∀ x : Z4, ‖N⁻¹ • toE x‖ ≤ j →
      |q.2.2.1 x - q.2.2.2.2.2 (N⁻¹ • toE x)| ≤ 1 / ((j : ℝ) + 1)}

private theorem E09_transfer_good_measurable (N : ℝ) (j : ℕ) :
    MeasurableSet (E09_transfer_good N j) := by
  have m : ∀ (u v : E09_transfer_Q → ℝ) (c : ℝ), Measurable u → Measurable v →
      MeasurableSet {q | |u q - v q| ≤ c} := fun u v c hu hv =>
    measurableSet_le (continuous_abs.measurable.comp (hu.sub hv)) measurable_const
  simp only [E09_transfer_good, Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · refine MeasurableSet.iInter fun s => MeasurableSet.iInter fun v =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => m _ _ _ ?_ ?_
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact (measurable_pi_apply _).comp
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  · refine MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ => m _ _ _ ?_ ?_
    · exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
    · exact (measurable_pi_apply _).comp (measurable_fst.comp
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  · refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ => m _ _ _ ?_ ?_
    · exact (measurable_pi_apply _).comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd))
    · exact (measurable_pi_apply _).comp (measurable_snd.comp
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))

/-- On the box, the good event holds at every point and not only at the rational ones. -/
private theorem E09_transfer_good_extend (N : ℝ) (hN : 0 ≤ N) (k : ℕ) (q : E09_transfer_Q)
    (hq : q ∈ E09_transfer_good N k) (ch : ∀ z, Continuous fun s => q.1 (s, z))
    (cX : Continuous q.2.2.2.1) (cF : Continuous q.2.2.2.2.1) :
    (∀ s : ℝ, 0 ≤ s → s < k + 1 → ∀ p : E4, (∀ i, |p i| < k + 1) →
      |q.1 (s, cell N p) - q.2.2.2.1 (s.toNNReal, p)| ≤ 1 / ((k : ℝ) + 1)) ∧
    ∀ p : E4, (∀ i, |p i| < k + 1) →
      |q.2.1 (cell N p) - q.2.2.2.2.1 p| ≤ 1 / ((k : ℝ) + 1) := by
  have rats : ∀ s : ℝ, ∃ r : ℕ → ℚ, (∀ n, s < r n) ∧
      Tendsto (fun n => (r n : ℝ)) atTop (𝓝 s) := by
    intro s
    have h : ∀ n : ℕ, ∃ r : ℚ, s < r ∧ (r : ℝ) < s + 1 / ((n : ℝ) + 1) := fun n =>
      exists_rat_btwn (lt_add_of_pos_right _ (by positivity))
    choose r h1 h2 using h
    refine ⟨r, h1, ?_⟩
    have h3 : Tendsto (fun n : ℕ => s + 1 / ((n : ℝ) + 1)) atTop (𝓝 s) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add s
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
      (fun n => (h1 n).le) (fun n => (h2 n).le)
  have pts : ∀ p : E4, (∀ i, |p i| < k + 1) → ∃ v : ℕ → Fin 4 → ℚ,
      Tendsto (fun n => E09_transfer_rat (v n)) atTop (𝓝 p) ∧
      ∀ᶠ n in atTop, (∀ i, |(v n i : ℝ)| < k + 1) ∧
        cell N (E09_transfer_rat (v n)) = cell N p := by
    intro p hp
    choose r hr1 hr2 using fun i => rats (p i)
    refine ⟨fun n i => r i n, ?_, ?_⟩
    · have h1 : Tendsto (fun n i => (r i n : ℝ)) atTop (𝓝 (WithLp.ofLp p)) :=
        tendsto_pi_nhds.2 hr2
      exact ((PiLp.continuous_toLp 2 fun _ : Fin 4 => ℝ).tendsto _).comp h1
    · refine Eventually.and (eventually_all.2 fun i => ?_) ?_
      · exact ((continuous_abs.tendsto _).comp (hr2 i)).eventually_lt_const (hp i)
      have h2 : ∀ᶠ n in atTop, ∀ i, N * (r i n : ℝ) < ⌊N * p i⌋ + 1 :=
        eventually_all.2 fun i =>
          ((hr2 i).const_mul N).eventually_lt_const (Int.lt_floor_add_one _)
      filter_upwards [h2] with n hn
      funext i
      change ⌊N * (r i n : ℝ)⌋ = ⌊N * p i⌋
      rw [Int.floor_eq_iff]
      exact ⟨(Int.floor_le _).trans (mul_le_mul_of_nonneg_left (hr1 i n).le hN), hn i⟩
  refine ⟨fun s hs0 hsk p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨r, hr1, hr2⟩ := rats s
    obtain ⟨v, hv, hve⟩ := pts p hp
    have h1 : Tendsto (fun n => |q.1 ((r n : ℝ), cell N p)
        - q.2.2.2.1 ((r n : ℝ).toNNReal, E09_transfer_rat (v n))|) atTop
        (𝓝 |q.1 (s, cell N p) - q.2.2.2.1 (s.toNNReal, p)|) := by
      refine (continuous_abs.tendsto _).comp (Tendsto.sub ?_ ?_)
      · exact ((ch _).tendsto s).comp hr2
      · exact (cX.tendsto _).comp
          (((continuous_real_toNNReal.tendsto s).comp hr2).prodMk_nhds hv)
    refine le_of_tendsto h1 ?_
    filter_upwards [hve, hr2.eventually_lt_const hsk] with n hn hnk
    have h2 := hq.1 (r n) (v n) (hs0.trans (hr1 n).le) hnk.le hn.1
    rwa [hn.2] at h2
  · obtain ⟨v, hv, hve⟩ := pts p hp
    have h1 : Tendsto (fun n => |q.2.1 (cell N p) - q.2.2.2.2.1 (E09_transfer_rat (v n))|)
        atTop (𝓝 |q.2.1 (cell N p) - q.2.2.2.2.1 p|) :=
      (continuous_abs.tendsto _).comp (tendsto_const_nhds.sub ((cF.tendsto p).comp hv))
    refine le_of_tendsto h1 ?_
    filter_upwards [hve] with n hn
    have h2 := hq.2.1 (v n) hn.1
    rwa [hn.2] at h2

/-! ### The data on the new space -/

theorem E09_represent_transfer (h03 : M03_limit) (h04 : M04_properties)
    (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Nk : ℕ → ℝ) (h : ℕ → ℝ → Z4 → Ω → ℝ) (Fl : ℕ → Z4 → Ω → ℝ) (X : ℝ≥0 → E4 → Ω → ℝ)
    (F : E4 → Ω → ℝ) (Xlim : (E4 → ℝ) → Ω → ℝ) (b : ℕ) (D : Ω → Measure E4) (Cf : ℝ)
    (fN : ℕ → Ω → Z4 → ℝ) (f : Ω → E4 → ℝ)
    (hE : EvData χ Nk P h Fl X F Xlim b D Cf fN f)
    (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    -- the copies
    (hc : ℕ → ℝ → Z4 → Ω' → ℝ) (Flc : ℕ → Z4 → Ω' → ℝ) (fNc : ℕ → Ω' → Z4 → ℝ)
    (Xc : ℕ → ℝ≥0 → E4 → Ω' → ℝ) (Fc : ℕ → E4 → Ω' → ℝ) (fc : ℕ → Ω' → E4 → ℝ)
    -- the limits
    (X' : ℝ≥0 → E4 → Ω' → ℝ) (F' : E4 → Ω' → ℝ) (f' : Ω' → E4 → ℝ)
    -- measurability
    (mhc : ∀ k s x, Measurable (hc k s x)) (mFlc : ∀ k x, Measurable (Flc k x))
    (mfNc : ∀ k x, Measurable fun ω => fNc k ω x)
    (mXc : ∀ k l x, Measurable (Xc k l x)) (_mFc : ∀ k x, Measurable (Fc k x))
    (_mfc : ∀ k, Measurable (Function.uncurry (fc k)))
    (mX' : ∀ l x, Measurable (X' l x)) (mF' : ∀ x, Measurable (F' x))
    (mf' : Measurable (Function.uncurry f'))
    -- every realisation
    (chc : ∀ k x ω, Continuous fun s => hc k s x ω)
    (clamp : ∀ k s x ω, hc k s x ω = hc k (max 0 (min s (Vsc χ (Nk k)))) x ω)
    (zFlc : ∀ k ω, Flc k 0 ω = 0)
    (cXc : ∀ k ω, Continuous fun p : ℝ≥0 × E4 => Xc k p.1 p.2 ω)
    (cFc : ∀ k ω, Continuous fun x => Fc k x ω) (_cfc : ∀ k ω, Continuous (fc k ω))
    (cX' : ∀ ω, Continuous fun p : ℝ≥0 × E4 => X' p.1 p.2 ω)
    (cF' : ∀ ω, Continuous fun x => F' x ω) (cf' : ∀ ω, Continuous (f' ω))
    (zF' : ∀ ω, F' 0 ω = 0)
    (bfNc : ∀ k ω x, |fNc k ω x| ≤ Cf) (bf' : ∀ ω y, |f' ω y| ≤ Cf)
    -- the laws
    (law : ∀ k, IdentDistrib
      (fun ω => ((fun p : ℝ × Z4 => h k p.1 p.2 ω), (fun x => Fl k x ω), fN k ω,
        (fun p : ℝ≥0 × E4 => X p.1 p.2 ω), (fun x => F x ω), f ω))
      (fun ω => ((fun p : ℝ × Z4 => hc k p.1 p.2 ω), (fun x => Flc k x ω), fNc k ω,
        (fun p : ℝ≥0 × E4 => Xc k p.1 p.2 ω), (fun x => Fc k x ω), fc k ω)) P P')
    (lawlim : IdentDistrib
      (fun ω => ((fun p : ℝ≥0 × E4 => X p.1 p.2 ω), (fun x => F x ω), f ω))
      (fun ω => ((fun p : ℝ≥0 × E4 => X' p.1 p.2 ω), (fun x => F' x ω), f' ω)) P P')
    -- the copies converge to the limits
    (conv : ∀ᵐ ω ∂P',
      (∀ (S : ℝ≥0) (R : ℝ), TendstoUniformlyOn (fun k (p : ℝ≥0 × E4) => Xc k p.1 p.2 ω)
        (fun p => X' p.1 p.2 ω) atTop (Set.Icc 0 S ×ˢ Metric.closedBall 0 R)) ∧
      (∀ R : ℝ, TendstoUniformlyOn (fun k x => Fc k x ω) (fun x => F' x ω) atTop
        (Metric.closedBall 0 R)) ∧
      (∀ R : ℝ, TendstoUniformlyOn (fun k y => fc k ω y) (f' ω) atTop
        (Metric.closedBall 0 R))) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ (Xlim' : (E4 → ℝ) → Ω' → ℝ) (D' : Ω' → Measure E4),
      EvData χ (fun k => Nk (τ k)) P' (fun k => hc (τ k)) (fun k => Flc (τ k)) X' F' Xlim' b D'
        Cf (fun k => fNc (τ k)) f' := by
  have hX := hE.coupling.input.scale
  have hF := hE.coupling.input.pinned
  set T : ℕ → Ω → E09_transfer_Q := fun k ω =>
    ((fun p : ℝ × Z4 => h k p.1 p.2 ω), (fun x => Fl k x ω), fN k ω,
      (fun p : ℝ≥0 × E4 => X p.1 p.2 ω), (fun x => F x ω), f ω) with hT
  set T' : ℕ → Ω' → E09_transfer_Q := fun k ω =>
    ((fun p : ℝ × Z4 => hc k p.1 p.2 ω), (fun x => Flc k x ω), fNc k ω,
      (fun p : ℝ≥0 × E4 => Xc k p.1 p.2 ω), (fun x => Fc k x ω), fc k ω) with hT'
  have lawT : ∀ k, IdentDistrib (T k) (T' k) P P' := law
  have mT : ∀ k, Measurable (T k) := by
    intro k
    have hl := hE.coupling.lattice k
    refine (Measurable.of_eval fun p => hl.measurable_h _ _).prodMk
      ((Measurable.of_eval fun x => hl.measurable_F _).prodMk
      ((Measurable.of_eval fun x => hE.measurable_fN k x).prodMk
      ((Measurable.of_eval fun p => hX.measurable _ _).prodMk
      ((Measurable.of_eval fun x => hF.measurable _).prodMk
      (Measurable.of_eval fun y => ?_)))))
    exact hE.measurable_f.comp (measurable_id.prodMk measurable_const)
  -- the original fields are good from some index on
  have horig : ∀ᵐ ω ∂P, ∀ j : ℕ, ∀ᶠ k in atTop, T k ω ∈ E09_transfer_good (Nk k) j := by
    filter_upwards [hE.coupling.coarse, hE.coupling.pinned, hE.tendsto_f] with ω h1 h2 h3 j
    have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    have box : ∀ v : Fin 4 → ℚ, (∀ i, |(v i : ℝ)| < j + 1) →
        E09_transfer_rat v ∈ Metric.closedBall (0 : E4) (2 * ((j : ℝ) + 1)) := by
      intro v hv
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
        Real.sqrt_le_left (by positivity)]
      have : ∀ i, ‖(E09_transfer_rat v) i‖ ^ 2 ≤ ((j : ℝ) + 1) ^ 2 := by
        intro i
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        rw [Real.norm_eq_abs]
        exact (hv i).le
      refine (Finset.sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ring
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (h1 (j + 1) (2 * ((j : ℝ) + 1))) _ hj,
      Metric.tendstoUniformlyOn_iff.1 (h2 (2 * ((j : ℝ) + 1))) _ hj,
      h3 (Metric.closedBall 0 j) (isCompact_closedBall _ _) _ hj] with k ha hb hcc
    refine ⟨fun s v hs0 hsj hv => ?_, fun v hv => ?_, fun x hx => ?_⟩
    · have := ha ((s : ℝ), E09_transfer_rat v) ⟨⟨hs0, hsj⟩, box v hv⟩
      rw [dist_comm, Real.dist_eq] at this
      exact this.le
    · have := hb (E09_transfer_rat v) (box v hv)
      rw [dist_comm, Real.dist_eq] at this
      exact this.le
    · exact hcc x (by rwa [Metric.mem_closedBall, dist_zero_right])
  -- the subsequence
  have hbad : ∀ j : ℕ, Tendsto (fun k => P' (T' k ⁻¹' (E09_transfer_good (Nk k) j)ᶜ)) atTop
      (𝓝 0) := by
    intro j
    have h1 : Tendsto (fun k => P (T k ⁻¹' (E09_transfer_good (Nk k) j)ᶜ)) atTop
        (𝓝 (P ∅)) := by
      refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
        MeasurableSet.empty
        (fun k => mT k (E09_transfer_good_measurable _ _).compl) ?_
      filter_upwards [horig] with ω hω
      filter_upwards [hω j] with k hk
      simp [hk]
    rw [measure_empty] at h1
    exact h1.congr fun k => (lawT k).measure_mem_eq (E09_transfer_good_measurable _ _).compl
  have hsmall : ∀ j : ℕ, ∀ᶠ k in atTop,
      P' (T' k ⁻¹' (E09_transfer_good (Nk k) j)ᶜ) ≤ (2⁻¹ : ℝ≥0∞) ^ j := fun j =>
    (hbad j).eventually (eventually_le_nhds (ENNReal.pow_pos (by norm_num) _))
  obtain ⟨τ, hτ, hτb⟩ := extraction_forall_of_eventually hsmall
  have hBC : ∀ᵐ ω ∂P', ∀ᶠ j in atTop, T' (τ j) ω ∈ E09_transfer_good (Nk (τ j)) j := by
    have hsum : ∑' j, P' (T' (τ j) ⁻¹' (E09_transfer_good (Nk (τ j)) j)ᶜ) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hτb)
      rw [ENNReal.tsum_geometric, ENNReal.inv_ne_top]
      exact fun h0 => (ENNReal.inv_lt_one.2 ENNReal.one_lt_two).not_ge (tsub_eq_zero_iff_le.1 h0)
    filter_upwards [ae_eventually_notMem hsum] with ω hω
    filter_upwards [hω] with j hj
    simpa using hj
  -- the limit fields
  have lawX : ∀ k, IdentDistrib (fun ω (p : ℝ≥0 × E4) => X p.1 p.2 ω)
      (fun ω (p : ℝ≥0 × E4) => Xc k p.1 p.2 ω) P P' := fun k =>
    (law k).comp (u := fun q : E09_transfer_Q => q.2.2.2.1)
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have lawX' : IdentDistrib (fun ω (p : ℝ≥0 × E4) => X p.1 p.2 ω)
      (fun ω (p : ℝ≥0 × E4) => X' p.1 p.2 ω) P P' := lawlim.comp measurable_fst
  have lawF' : IdentDistrib (fun ω x => F x ω) (fun ω x => F' x ω) P P' :=
    lawlim.comp (measurable_fst.comp measurable_snd)
  have inp : IsInput χ P' X' F' := by
    refine ⟨⟨mX', cX', ?_, fun l x => ?_, fun l x k y => ?_⟩,
      ⟨mF', cF', ?_, fun x => ?_, zF', fun x y => ?_⟩, ?_⟩
    · exact E09_transfer_gaussian (fun p : ℝ≥0 × E4 => X p.1 p.2)
        (fun p : ℝ≥0 × E4 => X' p.1 p.2) lawX' hX.gaussian
    · exact ((lawX'.comp (measurable_pi_apply (l, x))).integral_eq).symm.trans
        (hX.centred l x)
    · exact ((lawX'.comp ((measurable_pi_apply (l, x)).mul
        (measurable_pi_apply (k, y)))).integral_eq).symm.trans (hX.covariance l x k y)
    · exact E09_transfer_gaussian F F' lawF' hF.gaussian
    · exact ((lawF'.comp (measurable_pi_apply x)).integral_eq).symm.trans (hF.centred x)
    · exact ((lawF'.comp ((measurable_pi_apply x).mul
        (measurable_pi_apply y))).integral_eq).symm.trans (hF.covariance x y)
    · exact E09_transfer_indep (P := P) (P' := P')
        (lawlim.comp (u := fun q => (q.1, q.2.1))
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
        (Measurable.of_eval fun p => hX.measurable _ _)
        (Measurable.of_eval fun x => hF.measurable _)
        (Measurable.of_eval fun p => mX' _ _)
        (Measurable.of_eval fun x => mF' _) hE.coupling.input.indep
  have hlim := E09_transfer_limit (P := P) (P' := P') X Xlim hX.measurable hX.continuous
    hE.coupling.scaleLimit Xc X' mXc cXc cX' mX' lawX lawX' (conv.mono fun ω hω => hω.1)
  choose Ψ mΨ hΨae hΨm hΨl hΨc using hlim
  classical
  set Xlim' : (E4 → ℝ) → Ω' → ℝ := fun φ ω =>
    if hφ : IsTestFn Set.univ φ then Ψ φ hφ (fun p => X' p.1 p.2 ω) else 0 with hXlim'
  have hXl : ∀ φ (hφ : IsTestFn Set.univ φ),
      Xlim' φ = fun ω => Ψ φ hφ (fun p => X' p.1 p.2 ω) := fun φ hφ =>
    funext fun ω => dite_eq_left hφ
  have hD : ∀ b' : ℕ, 1 ≤ b' → ∃ D' : Ω' → Measure E4, IsBarrierMeasure P' X' b' D' :=
    fun b' hb' => h03 χ hχ Ω' P' X' F' inp b' hb'
  choose Db hDb using hD
  set Dall : ℕ → Ω' → Measure E4 := fun b' =>
    if hb' : 1 ≤ b' then Db b' hb' else fun _ => 0 with hDall
  have hDa : ∀ b', 1 ≤ b' → IsBarrierMeasure P' X' b' (Dall b') := by
    intro b' hb'
    have e : Dall b' = Db b' hb' := dite_eq_left hb'
    rw [e]
    exact hDb b' hb'
  have hgood := (h04 χ hχ Ω' P' X' F' inp Dall hDa).1 b hE.one_le_b
  have hτt : Tendsto τ atTop atTop := hτ.tendsto_atTop
  have hN0 : ∀ k, 0 ≤ Nk k := fun k => zero_le_one.trans (hE.coupling.one_le k)
  have small : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < ε := fun ε hε =>
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε
  have large : ∀ R : ℝ, ∀ᶠ k : ℕ in atTop, R < k := fun R =>
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop R
  have coord : ∀ (p : E4) (R : ℝ) (k : ℕ), p ∈ Metric.closedBall (0 : E4) R → R < k →
      ∀ i, |p i| < k + 1 := by
    intro p R k hp hk i
    rw [Metric.mem_closedBall, dist_zero_right] at hp
    have := PiLp.norm_apply_le p i
    rw [Real.norm_eq_abs] at this
    linarith
  have ext := fun (ω : Ω') (k : ℕ) (hk : T' (τ k) ω ∈ E09_transfer_good (Nk (τ k)) k) =>
    E09_transfer_good_extend (Nk (τ k)) (hN0 _) k (T' (τ k) ω) hk (fun z => chc (τ k) z ω)
      (cXc (τ k) ω) (cFc (τ k) ω)
  refine ⟨τ, hτ, Xlim', Dall b,
    { coupling := ⟨hE.coupling.large.comp hτt, fun k => hE.coupling.one_le (τ k), fun k => ?_,
        inp, fun φ hφ => ?_, ?_, ?_, fun φ hφ => ?_⟩
      one_le_b := hE.one_le_b
      barrier := hDa b hE.one_le_b
      good := hgood
      measurable_fN := fun k x => mfNc _ x
      measurable_f := mf'
      continuous_f := cf'
      bound_fN := fun k => bfNc _
      bound_f := bf'
      tendsto_f := ?_ }⟩
  · -- the lattice fields
    have hl := hE.coupling.lattice (τ k)
    have lawh : IdentDistrib (fun ω (p : ℝ × Z4) => h (τ k) p.1 p.2 ω)
        (fun ω (p : ℝ × Z4) => hc (τ k) p.1 p.2 ω) P P' := (law (τ k)).comp measurable_fst
    have lawFl : IdentDistrib (fun ω x => Fl (τ k) x ω) (fun ω x => Flc (τ k) x ω) P P' :=
      (law (τ k)).comp (measurable_fst.comp measurable_snd)
    have mu : Measurable fun q : E09_transfer_Q => fun t : (ℝ × Z4) ⊕ Z4 =>
        Sum.elim q.1 q.2.1 t := by
      refine Measurable.of_eval fun t => ?_
      rcases t with p | x
      · exact (measurable_pi_apply p).comp measurable_fst
      · exact (measurable_pi_apply x).comp (measurable_fst.comp measurable_snd)
    have lawS : IdentDistrib
        (fun ω t => Sum.elim (fun p : ℝ × Z4 => h (τ k) p.1 p.2) (Fl (τ k)) t ω)
        (fun ω t => Sum.elim (fun p : ℝ × Z4 => hc (τ k) p.1 p.2) (Flc (τ k)) t ω) P P' := by
      have e1 : (fun ω t => Sum.elim (fun p : ℝ × Z4 => h (τ k) p.1 p.2) (Fl (τ k)) t ω)
          = (fun q : E09_transfer_Q => fun t => Sum.elim q.1 q.2.1 t) ∘ T (τ k) := by
        funext ω t; cases t <;> rfl
      have e2 : (fun ω t => Sum.elim (fun p : ℝ × Z4 => hc (τ k) p.1 p.2) (Flc (τ k)) t ω)
          = (fun q : E09_transfer_Q => fun t => Sum.elim q.1 q.2.1 t) ∘ T' (τ k) := by
        funext ω t; cases t <;> rfl
      rw [e1, e2]
      exact (lawT (τ k)).comp mu
    refine
      { measurable_h := mhc _
        measurable_F := mFlc _
        continuous := chc _
        clamp := clamp _
        gaussian := E09_transfer_gaussian _ _ lawS hl.gaussian
        centred_h := fun s x => ?_
        centred_F := fun x => ?_
        cov_h := fun s hs s' hs' x y => ?_
        cov_F := fun x y => ?_
        cov_hF := fun s x y => ?_
        F_zero := zFlc _ }
    · exact ((lawh.comp (measurable_pi_apply (s, x))).integral_eq).symm.trans
        (hl.centred_h s x)
    · exact ((lawFl.comp (measurable_pi_apply x)).integral_eq).symm.trans (hl.centred_F x)
    · exact ((lawh.comp ((measurable_pi_apply (s, x)).mul
        (measurable_pi_apply (s', y)))).integral_eq).symm.trans (hl.cov_h s hs s' hs' x y)
    · exact ((lawFl.comp ((measurable_pi_apply x).mul
        (measurable_pi_apply y))).integral_eq).symm.trans (hl.cov_F x y)
    · exact (((lawT (τ k)).comp (u := fun q : E09_transfer_Q => q.1 (s, x) * q.2.1 y)
        (((measurable_pi_apply (s, x)).comp measurable_fst).mul
          ((measurable_pi_apply y).comp
            (measurable_fst.comp measurable_snd)))).integral_eq).symm.trans (hl.cov_hF s x y)
  · rw [hXl φ hφ]
    exact ⟨hΨm φ hφ, hΨl φ hφ⟩
  · -- the coarse paths
    filter_upwards [conv, hBC] with ω hcv hg S R
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hg,
      hτt.eventually (Metric.tendstoUniformlyOn_iff.1 (hcv.1 S.toNNReal R) _ (half_pos hε)),
      large S, large R, small _ (half_pos hε)] with k hk hu hS hR he p hp
    obtain ⟨⟨hp0, hpS⟩, hpR⟩ := hp
    have e1 := (ext ω k hk).1 p.1 hp0 (by linarith) p.2 (coord p.2 R k hpR hR)
    have e2 := hu (p.1.toNNReal, p.2) ⟨⟨zero_le, Real.toNNReal_le_toNNReal hpS⟩, hpR⟩
    rw [Real.dist_eq] at e2 ⊢
    rw [abs_sub_comm] at e1
    have := abs_sub_le (X' p.1.toNNReal p.2 ω) (Xc (τ k) p.1.toNNReal p.2 ω)
      (hc (τ k) p.1 (cell (Nk (τ k)) p.2) ω)
    change |Xc (τ k) p.1.toNNReal p.2 ω - hc (τ k) p.1 (cell (Nk (τ k)) p.2) ω|
      ≤ 1 / ((k : ℝ) + 1) at e1
    linarith
  · -- the pinned field
    filter_upwards [conv, hBC] with ω hcv hg R
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hg,
      hτt.eventually (Metric.tendstoUniformlyOn_iff.1 (hcv.2.1 R) _ (half_pos hε)),
      large R, small _ (half_pos hε)] with k hk hu hR he x hx
    have e1 := (ext ω k hk).2 x (coord x R k hx hR)
    have e2 := hu x hx
    rw [Real.dist_eq] at e2 ⊢
    rw [abs_sub_comm] at e1
    have := abs_sub_le (F' x ω) (Fc (τ k) x ω) (Flc (τ k) (cell (Nk (τ k)) x) ω)
    change |Fc (τ k) x ω - Flc (τ k) (cell (Nk (τ k)) x) ω| ≤ 1 / ((k : ℝ) + 1) at e1
    linarith
  · -- the fine pairings
    rw [hXl φ hφ]
    have hφm : Measurable φ := hφ.1.continuous.measurable
    set u : ℕ → E09_transfer_Q → ℝ := fun m q =>
      latticePairing (Nk m) (fun x => q.1 (Vsc χ (Nk m), x)) φ - Ψ φ hφ q.2.2.2.1 with hu
    have mu : ∀ m, Measurable (u m) := fun m =>
      ((E09_transfer_pair_measurable hφm _ _).comp measurable_fst).sub
        ((mΨ φ hφ).comp (measurable_fst.comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    have h1 : Tendsto (fun k => eLpNorm (fun ω => u (τ k) (T' (τ k) ω)) 2 P') atTop (𝓝 0) := by
      refine ((hE.coupling.fine φ hφ).comp hτt).congr fun k => ?_
      refine (eLpNorm_congr_ae ?_).trans (((lawT (τ k)).comp (mu (τ k))).eLpNorm_eq 2)
      filter_upwards [hΨae φ hφ] with ω hω
      simp only [Function.comp_apply, hu, hT, hω]
    have h2 := (hΨc φ hφ).comp hτt
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun k => zero_le)
      fun k => ?_
    refine le_trans (le_of_eq ?_) (eLpNorm_add_le one_le_two)
    refine congrArg (fun w => eLpNorm w 2 P') (funext fun ω => ?_)
    simp only [Pi.add_apply, hu, hT']
    ring
  · -- the default
    filter_upwards [conv, hBC] with ω hcv hg K hK ε hε
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E4)
    filter_upwards [hg,
      hτt.eventually (Metric.tendstoUniformlyOn_iff.1 (hcv.2.2 R) _ (half_pos hε)),
      large R, small _ (half_pos hε)] with k hk hu hRk he x hx
    have hxR := hR hx
    have e1 := hk.2.2 x (by
      rw [Metric.mem_closedBall, dist_zero_right] at hxR
      exact hxR.trans hRk.le)
    have e2 := hu _ hxR
    rw [Real.dist_eq] at e2
    rw [abs_sub_comm] at e2
    have := abs_sub_le (fNc (τ k) ω x) (fc (τ k) ω ((Nk (τ k))⁻¹ • toE x))
      (f' ω ((Nk (τ k))⁻¹ • toE x))
    change |fNc (τ k) ω x - fc (τ k) ω ((Nk (τ k))⁻¹ • toE x)| ≤ 1 / ((k : ℝ) + 1) at e1
    linarith

end D4
