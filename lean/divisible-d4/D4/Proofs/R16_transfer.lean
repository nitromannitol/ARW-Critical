-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
R16 (l.887-891, l.1531): the law of the paired solutions, of the pinned field on tests and of
the scale field on tests is the same on every space carrying the fields.

Both pairs of fields are carried to the space of pairs of continuous functions, where they have
one law.  The measures `D_b` and the solutions are taken once on that space and pulled back.
-/
import D4.Pieces.Removal
import D4.Pieces.Heat
import D4.Pieces.Scales
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import D4.Proofs.Shared.PathSpace

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### Laws of centred Gaussian families -/

section Gauss

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

private lemma R16_transfer_mean {Ξ I : Type*} [MeasurableSpace Ξ] [Fintype I] (ν : Measure Ξ)
    [IsProbabilityMeasure ν] (L : StrongDual ℝ (I → ℝ)) (c : I → ℝ)
    (hL : ∀ v : I → ℝ, L v = ∑ i, c i * v i) (Z : I → Ξ → ℝ) (hZ : ∀ i, MemLp (Z i) 2 ν)
    (hZ0 : ∀ i, ∫ ω, Z i ω ∂ν = 0) : ∫ v, L v ∂(ν.map (fun ω i => Z i ω)) = 0 := by
  have hm : AEMeasurable (fun ω i => Z i ω) ν :=
    AEMeasurable.of_eval fun i => (hZ i).aestronglyMeasurable.aemeasurable
  rw [integral_map hm L.continuous.aestronglyMeasurable]
  simp only [hL]
  rw [integral_finsetSum _ fun i _ => ((hZ i).integrable (by norm_num)).const_mul _]
  exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, hZ0 i, mul_zero]

private lemma R16_transfer_var {Ξ I : Type*} [MeasurableSpace Ξ] [Fintype I] (ν : Measure Ξ)
    [IsProbabilityMeasure ν] (L : StrongDual ℝ (I → ℝ)) (c : I → ℝ)
    (hL : ∀ v : I → ℝ, L v = ∑ i, c i * v i) (Z : I → Ξ → ℝ) (hZ : ∀ i, MemLp (Z i) 2 ν) :
    Var[L; ν.map (fun ω i => Z i ω)] = ∑ i, ∑ j, c i * (c j * cov[Z i, Z j; ν]) := by
  have hm : AEMeasurable (fun ω i => Z i ω) ν :=
    AEMeasurable.of_eval fun i => (hZ i).aestronglyMeasurable.aemeasurable
  rw [variance_map L.continuous.aemeasurable hm]
  have : (L ∘ fun ω i => Z i ω) = fun ω => ∑ i, c i * Z i ω := by
    funext ω; simp [hL]
  rw [this, variance_fun_sum fun i => (hZ i).const_mul (c i)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]

private lemma R16_transfer_fin {I : Type*} [Fintype I] (X : I → Ω → ℝ) (Y : I → Ω' → ℝ)
    (hX : HasGaussianLaw (fun ω i => X i ω) P) (hY : HasGaussianLaw (fun ω i => Y i ω) Q)
    (hX2 : ∀ i, MemLp (X i) 2 P) (hY2 : ∀ i, MemLp (Y i) 2 Q)
    (hX0 : ∀ i, ∫ ω, X i ω ∂P = 0) (hY0 : ∀ i, ∫ ω, Y i ω ∂Q = 0)
    (hc : ∀ i j, cov[X i, X j; P] = cov[Y i, Y j; Q]) :
    P.map (fun ω i => X i ω) = Q.map (fun ω i => Y i ω) := by
  classical
  have := hX.isGaussian_map
  have := hY.isGaussian_map
  apply Measure.ext_of_charFunDual
  ext L
  set c : I → ℝ := fun i => L (fun j => if i = j then 1 else 0) with hcdef
  have hL : ∀ v : I → ℝ, L v = ∑ i, c i * v i := by
    intro v
    have h1 := LinearMap.pi_apply_eq_sum_univ (L : (I → ℝ) →ₗ[ℝ] ℝ) v
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq, integral_complex_ofReal,
    integral_complex_ofReal, R16_transfer_mean P L c hL X hX2 hX0,
    R16_transfer_mean Q L c hL Y hY2 hY0,
    R16_transfer_var P L c hL X hX2, R16_transfer_var Q L c hL Y hY2]
  simp only [hc]

/-- Two centred Gaussian processes with the same second moments have one law. -/
private lemma R16_transfer_process {T : Type*} (X : T → Ω → ℝ) (Y : T → Ω' → ℝ)
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y Q)
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (hX0 : ∀ t, ∫ ω, X t ω ∂P = 0) (hY0 : ∀ t, ∫ ω, Y t ω ∂Q = 0)
    (hc : ∀ s t, ∫ ω, X s ω * X t ω ∂P = ∫ ω, Y s ω * Y t ω ∂Q) :
    P.map (fun ω t => X t ω) = Q.map (fun ω t => Y t ω) := by
  have hX2 : ∀ t, MemLp (X t) 2 P := fun t => (hX.hasGaussianLaw_eval t).memLp_two
  have hY2 : ∀ t, MemLp (Y t) 2 Q := fun t => (hY.hasGaussianLaw_eval t).memLp_two
  have hcov : ∀ s t, cov[X s, X t; P] = cov[Y s, Y t; Q] := by
    intro s t
    simp only [covariance_eq_sub (hX2 s) (hX2 t), covariance_eq_sub (hY2 s) (hY2 t), hX0, hY0,
      mul_zero, sub_zero, Pi.mul_apply]
    exact hc s t
  have h1 := isProjectiveLimit_map (P := P) (X := X)
    (Measurable.of_eval hXm).aemeasurable
  have h2 := isProjectiveLimit_map (P := Q) (X := Y)
    (Measurable.of_eval hYm).aemeasurable
  have h3 : (fun I : Finset T => P.map (fun ω => I.restrict (X · ω))) =
      fun I : Finset T => Q.map (fun ω => I.restrict (Y · ω)) := by
    funext I
    exact R16_transfer_fin (fun i : I => X i) (fun i : I => Y i) (hX.hasGaussianLaw I)
      (hY.hasGaussianLaw I) (fun i => hX2 _) (fun i => hY2 _) (fun i => hX0 _) (fun i => hY0 _)
      (fun i j => hcov _ _)
  rw [h3] at h1
  exact h1.unique h2

end Gauss

/-! ### The space of pairs of continuous paths -/

section Carry

variable {χ : ℝ → ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → E4 → Ω → ℝ} {F : E4 → Ω → ℝ}

/-- The law of the pair of paths is the same on two spaces. -/
private theorem R16_transfer_law (hI : IsInput χ P X F) {Ω' : Type} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X' : ℝ≥0 → E4 → Ω' → ℝ} {F' : E4 → Ω' → ℝ}
    (hI' : IsInput χ P' X' F') :
    P.map (PathSpace_Phi hI) = P'.map (PathSpace_Phi hI') := by
  set ι : PathSpace_E → (ℝ≥0 × E4 → ℝ) × (E4 → ℝ) := fun q => (⇑q.1, ⇑q.2) with hι
  have hle : (inferInstance : MeasurableSpace PathSpace_E) ≤
      MeasurableSpace.comap ι inferInstance := by
    change MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace C(ℝ≥0 × E4, ℝ)) ⊔
      MeasurableSpace.comap Prod.snd (inferInstance : MeasurableSpace C(E4, ℝ)) ≤ _
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval,
      ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    refine sup_le (iSup_le fun p => ?_) (iSup_le fun x => ?_)
    · have e : ((fun f : C(ℝ≥0 × E4, ℝ) => f p) ∘ (Prod.fst : PathSpace_E → _))
          = (fun t : (ℝ≥0 × E4 → ℝ) × (E4 → ℝ) => t.1 p) ∘ ι := rfl
      rw [e, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (Measurable.comap_le ((measurable_pi_apply p).comp measurable_fst))
    · have e : ((fun f : C(E4, ℝ) => f x) ∘ (Prod.snd : PathSpace_E → _))
          = (fun t : (ℝ≥0 × E4 → ℝ) × (E4 → ℝ) => t.2 x) ∘ ι := rfl
      rw [e, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (Measurable.comap_le ((measurable_pi_apply x).comp measurable_snd))
  have mX : Measurable fun ω (p : ℝ≥0 × E4) => X p.1 p.2 ω :=
    Measurable.of_eval fun p => hI.scale.measurable _ _
  have mF : Measurable fun ω x => F x ω := Measurable.of_eval fun x => hI.pinned.measurable x
  have mX' : Measurable fun ω (p : ℝ≥0 × E4) => X' p.1 p.2 ω :=
    Measurable.of_eval fun p => hI'.scale.measurable _ _
  have mF' : Measurable fun ω x => F' x ω := Measurable.of_eval fun x => hI'.pinned.measurable x
  have lX : P.map (fun ω (p : ℝ≥0 × E4) => X p.1 p.2 ω)
      = P'.map (fun ω (p : ℝ≥0 × E4) => X' p.1 p.2 ω) :=
    R16_transfer_process (fun p : ℝ≥0 × E4 => X p.1 p.2) (fun p : ℝ≥0 × E4 => X' p.1 p.2)
      hI.scale.gaussian hI'.scale.gaussian (fun p => hI.scale.measurable _ _)
      (fun p => hI'.scale.measurable _ _) (fun p => hI.scale.centred _ _)
      (fun p => hI'.scale.centred _ _)
      (fun s t => (hI.scale.covariance _ _ _ _).trans (hI'.scale.covariance _ _ _ _).symm)
  have lF : P.map (fun ω x => F x ω) = P'.map (fun ω x => F' x ω) :=
    R16_transfer_process F F' hI.pinned.gaussian hI'.pinned.gaussian hI.pinned.measurable
      hI'.pinned.measurable hI.pinned.centred hI'.pinned.centred
      (fun s t => (hI.pinned.covariance _ _).trans (hI'.pinned.covariance _ _).symm)
  have lj : P.map (fun ω => ((fun p : ℝ≥0 × E4 => X p.1 p.2 ω), (fun x => F x ω)))
      = P'.map (fun ω => ((fun p : ℝ≥0 × E4 => X' p.1 p.2 ω), (fun x => F' x ω))) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map mX.aemeasurable mF.aemeasurable).1 hI.indep,
      (indepFun_iff_map_prod_eq_prod_map_map mX'.aemeasurable mF'.aemeasurable).1 hI'.indep,
      lX, lF]
  refine Measure.ext fun s hs => ?_
  obtain ⟨t, ht, rfl⟩ := hle s hs
  rw [Measure.map_apply (PathSpace_Phi_measurable hI) hs,
    Measure.map_apply (PathSpace_Phi_measurable hI') hs]
  have h1 := congrArg (fun μ : Measure ((ℝ≥0 × E4 → ℝ) × (E4 → ℝ)) => μ t) lj
  simp only [Measure.map_apply (mX.prodMk mF) ht, Measure.map_apply (mX'.prodMk mF') ht] at h1
  exact h1

omit [IsProbabilityMeasure P] in
/-- The measure `D_b` on the given space is the one of the space of paths. -/
private theorem R16_transfer_measure (hI : IsInput χ P X F) {b : ℕ} {D : Ω → Measure E4}
    (hD : IsBarrierMeasure P X b D) {D0 : PathSpace_E → Measure E4}
    (hD0 : IsBarrierMeasure (P.map (PathSpace_Phi hI)) PathSpace_X0 b D0) :
    ∀ᵐ ω ∂P, D ω = D0 (PathSpace_Phi hI ω) := by
  have mΦ := (PathSpace_Phi_measurable hI).aemeasurable (μ := P)
  filter_upwards [hD.locallyFinite, hD.vague, ae_of_ae_map mΦ hD0.locallyFinite,
    ae_of_ae_map mΦ hD0.vague] with ω h1 h2 h3 h4
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  exact tendsto_nhds_unique (h2 f f.toContinuousMap.continuous f.hasCompactSupport)
    (h4 f f.toContinuousMap.continuous f.hasCompactSupport)

/-- One measurable function of the paths gives the scale field on a test on both spaces. -/
private theorem R16_transfer_limit (hI : IsInput χ P X F) {Ω' : Type} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X' : ℝ≥0 → E4 → Ω' → ℝ} {F' : E4 → Ω' → ℝ}
    (hI' : IsInput χ P' X' F') {Xlim : (E4 → ℝ) → Ω → ℝ} {Xlim' : (E4 → ℝ) → Ω' → ℝ}
    (hs : IsScaleLimit P X Xlim) (hs' : IsScaleLimit P' X' Xlim') (ψ : E4 → ℝ)
    (hψ : IsTestFn Set.univ ψ) :
    ∃ Ψ : PathSpace_E → ℝ, Measurable Ψ ∧
      (∀ᵐ ω ∂P, Xlim ψ ω = Ψ (PathSpace_Phi hI ω)) ∧
      ∀ᵐ ω ∂P', Xlim' ψ ω = Ψ (PathSpace_Phi hI' ω) := by
  have hψc : Continuous ψ := hψ.1.continuous
  have mΦ := PathSpace_Phi_measurable hI
  have mΦ' := PathSpace_Phi_measurable hI'
  set G : ℕ → PathSpace_E → ℝ := fun n q => ∫ x, q.1 ((n : ℝ≥0), x) * ψ x with hG
  have mG : ∀ n, Measurable (G n) := by
    intro n
    have h1 : Continuous fun p : PathSpace_E × E4 => p.1.1 ((n : ℝ≥0), p.2) * ψ p.2 := by
      fun_prop
    exact (h1.stronglyMeasurable.integral_prod_right (ν := volume)).measurable
  have hcast : Tendsto (fun n : ℕ => (n : ℝ≥0)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n => eLpNorm (fun ω => G n (PathSpace_Phi hI ω) - Xlim ψ ω) 2 P)
      atTop (𝓝 0) := (hs ψ hψ).2.comp hcast
  have h1' : Tendsto (fun n => eLpNorm (fun ω => G n (PathSpace_Phi hI' ω) - Xlim' ψ ω) 2 P')
      atTop (𝓝 0) := (hs' ψ hψ).2.comp hcast
  have hm := tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (μ := P)
    (f := fun n ω => G n (PathSpace_Phi hI ω)) (g := Xlim ψ) (l := atTop) two_ne_zero h1
  obtain ⟨ns, hns, hae⟩ := hm.exists_seq_tendsto_ae
  set Ψ : PathSpace_E → ℝ := fun q => limsup (fun i => G (ns i) q) atTop with hΨ
  have mΨ : Measurable Ψ := Measurable.limsup fun i => mG _
  refine ⟨Ψ, mΨ, ?_, ?_⟩
  · filter_upwards [hae] with ω hω
    exact hω.limsup_eq.symm
  set S : Set PathSpace_E := {q | ∃ c, Tendsto (fun i => G (ns i) q) atTop (𝓝 c)} with hS
  have mS : MeasurableSet S := measurableSet_exists_tendsto fun i => mG _
  have hS1 : ∀ᵐ q ∂P.map (PathSpace_Phi hI), q ∈ S := by
    refine (ae_map_iff mΦ.aemeasurable mS).2 ?_
    filter_upwards [hae] with ω hω
    exact ⟨_, hω⟩
  rw [R16_transfer_law hI hI'] at hS1
  have hS2 := ae_of_ae_map mΦ'.aemeasurable hS1
  have hm' := tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (μ := P')
    (f := fun i ω => G (ns i) (PathSpace_Phi hI' ω)) (g := Xlim' ψ) (l := atTop) two_ne_zero
    (h1'.comp hns.tendsto_atTop)
  obtain ⟨ms, hms, hae'⟩ := hm'.exists_seq_tendsto_ae
  filter_upwards [hS2, hae'] with ω ⟨c, hc⟩ hω
  have e1 : Ψ (PathSpace_Phi hI' ω) = c := hc.limsup_eq
  rw [e1]
  exact tendsto_nhds_unique hω (hc.comp hms.tendsto_atTop)

end Carry

/-- The source of (eq:lawpde) is allowed in lemma `lem:heat` if the field grows at most
logarithmically. -/
private theorem R16_transfer_source (A : ℝ) (f : E4 → ℝ) (hf : Continuous f)
    (hg : ∃ C : ℝ, ∀ x : E4, |f x| ≤ C * Real.log (2 + ‖x‖)) : IsSource (lawSource A f) := by
  obtain ⟨C, hC⟩ := hg
  have hc : Continuous fun p : E4 × ℝ => lawSource A f p.1 p.2 := by
    unfold lawSource
    fun_prop
  refine ⟨hc.measurable, fun y => ?_, fun y => ?_, fun y v _ => (Real.exp_pos _).le, ?_⟩
  · exact (hc.comp (Continuous.prodMk_right y)).continuousOn
  · intro u _ w _ huw
    exact Real.exp_le_exp.2 (by linarith)
  have hC0 : 0 ≤ C := by
    have h1 := (abs_nonneg _).trans (hC 0)
    rw [norm_zero, add_zero] at h1
    exact nonneg_of_mul_nonneg_left h1 (Real.log_pos one_lt_two)
  set k : ℕ := ⌈2 * C⌉₊ with hk
  refine ⟨Real.exp (2 * A) * 2 ^ k, k, fun y v hv => ?_⟩
  have hy : 0 ≤ ‖y‖ := norm_nonneg y
  have hlog : 0 ≤ Real.log (2 + ‖y‖) := Real.log_nonneg (by linarith)
  have h1 : 2 * f y ≤ (k : ℝ) * Real.log (2 + ‖y‖) := by
    have h2 := (le_abs_self _).trans (hC y)
    have h3 : 2 * C ≤ k := Nat.le_ceil _
    have h4 := mul_le_mul_of_nonneg_right h3 hlog
    linarith
  calc lawSource A f y v = Real.exp (2 * (A + f y - v)) := rfl
    _ ≤ Real.exp (2 * A + (k : ℝ) * Real.log (2 + ‖y‖)) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (2 * A) * (2 + ‖y‖) ^ k := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by linarith)]
    _ ≤ Real.exp (2 * A) * (2 * (1 + ‖y‖)) ^ k := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact pow_le_pow_left₀ (by linarith) (by linarith) k
    _ = Real.exp (2 * A) * 2 ^ k * (1 + ‖y‖) ^ k := by rw [mul_pow, mul_assoc]

theorem R16_transfer_holds (h04 : H04_unique) (h07 : H07_measurable) (hM3 : M03_limit)
    (hM4 : M04_properties) (hS13 : S13_pinnedGrowth) : R16_transfer := by
  intro χ hχ Ω _ P _ X F hI Xlim D hsl hbar Ω' _ P' _ X' F' hI' Xlim' D' hsl' hbar'
    m b a T φ hb hφ _ m' ψ hψ v v' hv hv'
  have mΦ := PathSpace_Phi_measurable hI
  have mΦ' := PathSpace_Phi_measurable hI'
  have hlaw := R16_transfer_law hI hI'
  set ν := P.map (PathSpace_Phi hI) with hν
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff mΦ.aemeasurable).2
      inferInstance
  have inp : IsInput χ ν PathSpace_X0 PathSpace_F0 := PathSpace_input hI
  classical
  have hD : ∀ c : ℕ, 1 ≤ c → ∃ D0 : PathSpace_E → Measure E4,
      IsBarrierMeasure ν PathSpace_X0 c D0 :=
    fun c hc => hM3 χ hχ PathSpace_E ν PathSpace_X0 PathSpace_F0 inp c hc
  choose Db hDb using hD
  set D0 : ℕ → PathSpace_E → Measure E4 := fun c =>
    if hc : 1 ≤ c then Db c hc else fun _ => 0 with hD0def
  have hD0 : ∀ c, 1 ≤ c → IsBarrierMeasure ν PathSpace_X0 c (D0 c) := by
    intro c hc
    have e : D0 c = Db c hc := dite_eq_left hc
    rw [e]
    exact hDb c hc
  have hgood := (hM4 χ hχ PathSpace_E ν PathSpace_X0 PathSpace_F0 inp D0 hD0).1
  have hgrow := hS13 χ hχ PathSpace_E ν PathSpace_X0 PathSpace_F0 inp
  -- the solutions on the space of paths
  have hsrc : ∀ i, ∀ᵐ q ∂ν, IsSource (lawSource (a i) fun x => PathSpace_F0 x q) := by
    intro i
    filter_upwards [hgrow] with q hq
    exact R16_transfer_source _ _ (q.2.continuous.sub continuous_const) hq
  have hsol : ∀ i, ∃ w : PathSpace_E → ℝ → E4 → ℝ≥0∞,
      Measurable (fun p : PathSpace_E × ℝ × E4 => w p.1 p.2.1 p.2.2) ∧
      ∀ᵐ q ∂ν, Solves (D0 (b i) q) (lawSource (a i) fun x => PathSpace_F0 x q) (w q) := by
    intro i
    refine h07 PathSpace_E ν (D0 (b i))
      (fun q => lawSource (a i) fun x => PathSpace_F0 x q) (hD0 _ (hb i)).measurable ?_ ?_
    · refine Continuous.measurable ?_
      unfold lawSource PathSpace_F0
      fun_prop
    · filter_upwards [hgood (b i) (hb i), hsrc i] with q h1 h2
      exact ⟨h1, h2⟩
  choose w mw hw using hsol
  have hΨ := fun j => R16_transfer_limit hI hI' hsl hsl' (ψ j) (hψ j)
  choose Ψ mΨ hΨ1 hΨ2 using hΨ
  set Θ : PathSpace_E → (Fin m → ℝ≥0∞) × (Fin m' → ℝ) × (Fin m' → ℝ) := fun q =>
    ((fun i => ∫⁻ x, ENNReal.ofReal (φ i x) * w i q (T i) x),
      (fun j => ∫ x, PathSpace_F0 x q * ψ j x), (fun j => Ψ j q)) with hΘ
  have mΘ : Measurable Θ := by
    refine (Measurable.of_eval fun i => ?_).prodMk
      ((Measurable.of_eval fun j => ?_).prodMk (Measurable.of_eval mΨ))
    · have h1 : Measurable fun p : PathSpace_E × E4 =>
          ENNReal.ofReal (φ i p.2) * w i p.1 (T i) p.2 :=
        (ENNReal.measurable_ofReal.comp ((hφ i).1.measurable.comp measurable_snd)).mul
          ((mw i).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
      exact h1.lintegral_prod_right'
    · have hψc : Continuous (ψ j) := (hψ j).1.continuous
      have h1 : Continuous fun p : PathSpace_E × E4 =>
          PathSpace_F0 p.2 p.1 * ψ j p.2 := by
        unfold PathSpace_F0
        fun_prop
      exact (h1.stronglyMeasurable.integral_prod_right (ν := volume)).measurable
  -- the given solutions are those of the space of paths
  have e1 : (fun ω => ((fun i => ∫⁻ x, ENNReal.ofReal (φ i x) * v i ω (T i) x),
      (fun j => ∫ x, F x ω * ψ j x), (fun j => Xlim (ψ j) ω)))
      =ᵐ[P] Θ ∘ PathSpace_Phi hI := by
    have hvw : ∀ᵐ ω ∂P, ∀ i, v i ω = w i (PathSpace_Phi hI ω) := by
      refine eventually_all.2 fun i => ?_
      filter_upwards [(hv i).2, ae_of_ae_map mΦ.aemeasurable (hw i),
        R16_transfer_measure hI (hbar _ (hb i)) (hD0 _ (hb i)),
        ae_of_ae_map mΦ.aemeasurable (hgood (b i) (hb i)),
        ae_of_ae_map mΦ.aemeasurable (hsrc i)] with ω h1 h2 h3 h4 h5
      have eF : (fun x => PathSpace_F0 x (PathSpace_Phi hI ω)) = fun x => F x ω :=
        funext fun x => PathSpace_F0_Phi hI ω x
      rw [eF] at h2 h5
      rw [← h3] at h2 h4
      exact h04 _ h4 _ h5 _ _ h1 h2
    filter_upwards [hvw, eventually_all.2 hΨ1] with ω h1 h2
    simp only [Function.comp_apply, hΘ, h1, h2, PathSpace_F0_Phi]
  have e2 : (fun ω => ((fun i => ∫⁻ x, ENNReal.ofReal (φ i x) * v' i ω (T i) x),
      (fun j => ∫ x, F' x ω * ψ j x), (fun j => Xlim' (ψ j) ω)))
      =ᵐ[P'] Θ ∘ PathSpace_Phi hI' := by
    have hvw : ∀ᵐ ω ∂P', ∀ i, v' i ω = w i (PathSpace_Phi hI' ω) := by
      refine eventually_all.2 fun i => ?_
      have hw' := hw i
      have hg' := hgood (b i) (hb i)
      have hs' := hsrc i
      rw [hlaw] at hw' hg' hs'
      have hD0' := hD0 (b i) (hb i)
      rw [hlaw] at hD0'
      filter_upwards [(hv' i).2, ae_of_ae_map mΦ'.aemeasurable hw',
        R16_transfer_measure hI' (hbar' _ (hb i)) hD0',
        ae_of_ae_map mΦ'.aemeasurable hg',
        ae_of_ae_map mΦ'.aemeasurable hs'] with ω h1 h2 h3 h4 h5
      have eF : (fun x => PathSpace_F0 x (PathSpace_Phi hI' ω)) = fun x => F' x ω :=
        funext fun x => PathSpace_F0_Phi hI' ω x
      rw [eF] at h2 h5
      rw [← h3] at h2 h4
      exact h04 _ h4 _ h5 _ _ h1 h2
    filter_upwards [hvw, eventually_all.2 hΨ2] with ω h1 h2
    simp only [Function.comp_apply, hΘ, h1, h2, PathSpace_F0_Phi]
  refine ⟨(mΘ.comp mΦ).aemeasurable.congr e1.symm, (mΘ.comp mΦ').aemeasurable.congr e2.symm, ?_⟩
  rw [Measure.map_congr e1, Measure.map_congr e2, ← Measure.map_map mΘ mΦ,
    ← Measure.map_map mΘ mΦ', ← hν, hlaw]

end D4
