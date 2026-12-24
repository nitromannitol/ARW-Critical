/-
The density of the endpoint of Brownian motion staying below the curve: the
survival bound on the first third and on the reversed last third, and the free
Gaussian density in the middle third.
-/
import D4.Pieces.Walk
import LatticeProb.Prob.BrownianExitEstimates.BrownianExit

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- The curve moves by at most `4 log (1 + |a - b|)` between two times. -/
private lemma W03_curveDensity_lip {n B a b δ : ℝ} (ha : 0 ≤ a) (han : a ≤ n)
    (hb : 0 ≤ b) (hbn : b ≤ n) (hab : |a - b| ≤ δ) :
    curve n B a - curve n B b ≤ 4 * Real.log (1 + δ) := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hab
  have hma : 0 ≤ min a (n - a) := le_min ha (by linarith)
  have hmb : 0 ≤ min b (n - b) := le_min hb (by linarith)
  have hab' := abs_le.1 hab
  have hm : min a (n - a) ≤ min b (n - b) + δ := by
    rw [← min_add_add_right]
    exact min_le_min (by linarith [hab'.2]) (by linarith [hab'.1])
  have hmul : 1 + min a (n - a) ≤ (1 + δ) * (1 + min b (n - b)) := by
    nlinarith [mul_nonneg hδ hmb]
  have h1 : Real.log (1 + min a (n - a)) ≤
      Real.log (1 + δ) + Real.log (1 + min b (n - b)) := by
    rw [← Real.log_mul (by positivity) (by linarith)]
    exact Real.log_le_log (by linarith) hmul
  unfold curve
  linarith

/-- The reversal of a Brownian motion at time `T`, continued after `T`, is a Brownian
motion. -/
private lemma W03_curveDensity_reverse {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V : ℝ≥0 → Ω → ℝ} (hV : IsPreBrownianReal V P) (T : ℝ≥0) :
    IsPreBrownianReal (fun v ω => V (T - v) ω - V T ω + (V (max v T) ω - V T ω)) P := by
  have mem : ∀ t, MemLp (V t) 2 P := fun t =>
    (hV.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have int : ∀ t, Integrable (V t) P := fun t => hV.integrable_eval t
  refine IsGaussianProcess.isPreBrownianReal_of_covariance ?_ (fun v => ?_)
    (fun v w hvw => ?_)
  · apply hV.isGaussianProcess.of_isGaussianProcess
    intro v
    exact ⟨{T - v, max v T, T},
      { toFun x := x ⟨T - v, by simp⟩ - x ⟨T, by simp⟩ +
          (x ⟨max v T, by simp⟩ - x ⟨T, by simp⟩)
        map_add' x y := by simp; ring
        map_smul' c x := by simp; ring }, fun ω => by simp⟩
  · have e1 : Integrable (fun ω => V (T - v) ω - V T ω) P := (int _).sub (int _)
    have e2 : Integrable (fun ω => V (max v T) ω - V T ω) P := (int _).sub (int _)
    rw [integral_add e1 e2, integral_sub (int _) (int _), integral_sub (int _) (int _),
      hV.integral_eval, hV.integral_eval, hV.integral_eval]
    ring
  · -- covariance of two increments ending at `T`
    have k : ∀ i j : ℝ≥0, cov[V i - V T, V j - V T; P] =
        ((min i j : ℝ≥0) : ℝ) - ((min i T : ℝ≥0) : ℝ) - ((min T j : ℝ≥0) : ℝ)
          + (T : ℝ) := by
      intro i j
      rw [covariance_sub_left (mem _) (mem _) ((mem _).sub (mem _)),
        covariance_sub_right (mem _) (mem _) (mem _),
        covariance_sub_right (mem _) (mem _) (mem _),
        hV.covariance_eval, hV.covariance_eval, hV.covariance_eval, hV.covariance_eval,
        min_self]
      ring
    have d : ∀ i : ℝ≥0, MemLp (V i - V T) 2 P := fun i => (mem _).sub (mem _)
    have split : ∀ u : ℝ≥0, (fun ω => V (T - u) ω - V T ω + (V (max u T) ω - V T ω)) =
        (V (T - u) - V T) + (V (max u T) - V T) := fun u => rfl
    rw [split v, split w, covariance_add_left (d _) (d _) ((d _).add (d _)),
      covariance_add_right (d _) (d _) (d _), covariance_add_right (d _) (d _) (d _),
      k, k, k, k]
    have hsub : T - w ≤ T - v := tsub_le_tsub_left hvw T
    have hv1 : T - v ≤ T := tsub_le_self
    have hw1 : T - w ≤ T := tsub_le_self
    rcases le_total w T with hwT | hwT
    · have hvT : v ≤ T := hvw.trans hwT
      rw [max_eq_right hvT, max_eq_right hwT]
      simp only [min_self, min_eq_right hsub, min_eq_left hv1, min_eq_right hw1,
        NNReal.coe_sub hvT, NNReal.coe_sub hwT]
      ring
    · rcases le_total v T with hvT | hvT
      · rw [max_eq_right hvT, max_eq_left hwT, tsub_eq_zero_of_le hwT]
        simp only [min_self, min_eq_left hv1, min_eq_left hwT, min_eq_left (hv1.trans hwT),
          min_eq_right (zero_le : (0 : ℝ≥0) ≤ T),
          min_eq_right (zero_le : (0 : ℝ≥0) ≤ T - v), NNReal.coe_sub hvT,
          NNReal.coe_zero]
        ring
      · rw [max_eq_left hvT, max_eq_left hwT, tsub_eq_zero_of_le hvT,
          tsub_eq_zero_of_le hwT]
        simp only [min_self, min_eq_left hvw, min_eq_right hvT,
          min_eq_left hwT, min_eq_left (zero_le : (0 : ℝ≥0) ≤ T),
          min_eq_right (zero_le : (0 : ℝ≥0) ≤ T),
          min_eq_left (zero_le : (0 : ℝ≥0) ≤ w),
          min_eq_right (zero_le : (0 : ℝ≥0) ≤ v), NNReal.coe_zero]
        ring

/-- The law of a pre-Brownian motion, as a process, is that of any other. -/
private lemma W03_curveDensity_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V Y : ℝ≥0 → Ω → ℝ} (hV : IsPreBrownianReal V P)
    (hY : IsPreBrownianReal Y P) (mV : ∀ t, Measurable (V t)) (mY : ∀ t, Measurable (Y t)) :
    P.map (fun ω t => Y t ω) = P.map (fun ω t => V t ω) := by
  refine (map_eq_iff_forall_finset_map_restrict_eq
    (Measurable.of_eval mY).aemeasurable (Measurable.of_eval mV).aemeasurable).2 fun I => ?_
  exact (hY.hasLaw I).map_eq.trans (hV.hasLaw I).map_eq.symm

/-- A free Gaussian step spreads a function of the endpoint by at most the height of
the Gaussian density. -/
private lemma W03_curveDensity_gauss {τ : ℝ≥0} (hτ : τ ≠ 0) (h : ℝ → ℝ≥0∞)
    (hh : Measurable h) (K : ℝ) :
    ∫⁻ m, h (K - m) ∂(gaussianReal 0 τ) ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.pi * τ))⁻¹ * ∫⁻ r, h r := by
  have hsub : Measurable fun m => h (K - m) := hh.comp (measurable_const.sub measurable_id)
  rw [gaussianReal_of_var_ne_zero 0 hτ,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 τ) hsub]
  calc ∫⁻ m, (gaussianPDF 0 τ * fun m => h (K - m)) m
      ≤ ∫⁻ m, ENNReal.ofReal (Real.sqrt (2 * Real.pi * τ))⁻¹ * h (K - m) := by
        refine lintegral_mono fun m => mul_le_mul_left ?_ _
        refine ENNReal.ofReal_le_ofReal ?_
        rw [gaussianPDFReal]
        refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
    _ = ENNReal.ofReal (Real.sqrt (2 * Real.pi * τ))⁻¹ * ∫⁻ r, h r := by
        rw [lintegral_const_mul _ hsub, lintegral_sub_left_eq_self h K]

theorem W03_curveDensity_holds (h1 : W02_curveSurvivalSharp) : W03_curveDensity := by
  intro Ω _ P _ W hW
  obtain ⟨V, hVm, hV, hWV⟩ := LatticeProb.exists_measurable_indistinguishable hW
  obtain ⟨C0, hC0⟩ := h1 Ω P V hV
  set C1 : ℝ := max C0 0 with hC1
  have hC10 : 0 ≤ C1 := le_max_right _ _
  refine ⟨3 * C1 ^ 2, fun n B d s t hst htn hd g hg => ?_⟩
  -- the three thirds
  have hsts : s ≤ t := by
    have : (s : ℝ) ≤ t := by linarith
    exact_mod_cast this
  set T : ℝ≥0 := t - s with hT
  have hTr : (T : ℝ) = (t : ℝ) - s := by rw [hT, NNReal.coe_sub hsts]
  have hT1 : (1 : ℝ) ≤ T := by rw [hTr]; linarith
  set τ : ℝ≥0 := T / 3 with hτ
  have hτr : (τ : ℝ) = T / 3 := by rw [hτ]; push_cast; ring
  have hτ0 : τ ≠ 0 := by
    intro h
    have : (τ : ℝ) = 0 := by rw [h]; rfl
    linarith
  have h3 : T = τ + τ + τ := by
    apply NNReal.eq
    push_cast
    linarith
  have hτT : τ ≤ T := by
    have : (τ : ℝ) ≤ T := by linarith
    exact_mod_cast this
  -- dense times in the first third
  have : Nonempty (Set.Iic τ) := ⟨⟨0, Set.mem_Iic.2 zero_le⟩⟩
  set q : ℕ → ℝ≥0 := fun k => Nat.casesOn k τ fun j => (TopologicalSpace.denseSeq (Set.Iic τ) j).1
    with hq
  have hq0 : q 0 = τ := rfl
  have hqτ : ∀ k, q k ≤ τ := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ j => exact (TopologicalSpace.denseSeq (Set.Iic τ) j).2
  have dense : ∀ (φ ψ : ℝ≥0 → ℝ), Continuous φ → Continuous ψ → (∀ k, φ (q k) ≤ ψ (q k)) →
      ∀ u ≤ τ, φ u ≤ ψ u := by
    intro φ ψ hφ hψ h u hu
    have hcl : IsClosed {x : Set.Iic τ | φ x.1 ≤ ψ x.1} :=
      isClosed_le (hφ.comp continuous_subtype_val) (hψ.comp continuous_subtype_val)
    have hsub : Set.range (TopologicalSpace.denseSeq (Set.Iic τ)) ⊆
        {x : Set.Iic τ | φ x.1 ≤ ψ x.1} := by
      rintro _ ⟨j, rfl⟩
      exact h (j + 1)
    have huniv := (hcl.closure_subset_iff.2 hsub)
      ((TopologicalSpace.denseRange_denseSeq (Set.Iic τ)) ⟨u, hu⟩)
    exact huniv
  -- the paths of the thirds
  set A : Ω → ℕ → ℝ := fun ω k => V (q k) ω with hA
  set M : Ω → ℝ := fun ω => V (τ + τ) ω - V τ ω with hM
  set R : Ω → ℕ → ℝ := fun ω k => V (T - q k) ω - V T ω with hR
  have mA : Measurable A := Measurable.of_eval fun k => hVm _
  have mM : Measurable M := (hVm _).sub (hVm _)
  have mR : Measurable R := Measurable.of_eval fun k => (hVm _).sub (hVm _)
  -- independence of the thirds
  have ind1 : IndepFun (fun ω => (M ω, R ω)) A P := by
    have h := hV.toIsPreBrownianReal.indepFun_shift τ
    let φ : (ℝ≥0 → ℝ) → ℝ × (ℕ → ℝ) := fun f =>
      (f τ, fun k => f (τ + (τ - q k)) - f (τ + τ))
    let ψ : (Set.Iic τ → ℝ) → ℕ → ℝ := fun p k => p ⟨q k, hqτ k⟩
    have mφ : Measurable φ :=
      (measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) τ).prodMk
        (Measurable.of_eval fun k =>
          (measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) _).sub
            (measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) _))
    have mψ : Measurable ψ :=
      Measurable.of_eval fun k => measurable_pi_apply (X := fun _ : Set.Iic τ => ℝ) _
    have e : (fun ω => (M ω, R ω)) = φ ∘ fun ω u => V (τ + u) ω - V τ ω := by
      funext ω
      refine Prod.ext rfl (funext fun k => ?_)
      have e1 : τ + (τ + (τ - q k)) = T - q k := by
        symm
        refine tsub_eq_of_eq_add ?_
        have hsum : τ - q k + q k = τ := tsub_add_cancel_of_le (hqτ k)
        calc T = τ + τ + τ := h3
          _ = τ + τ + (τ - q k + q k) := by rw [hsum]
          _ = τ + (τ + (τ - q k)) + q k := by simp only [add_assoc]
      have e2 : τ + (τ + τ) = T := by rw [h3]; simp only [add_assoc]
      change V (T - q k) ω - V T ω
        = (V (τ + (τ + (τ - q k))) ω - V τ ω) - (V (τ + (τ + τ)) ω - V τ ω)
      rw [e1, e2]
      ring
    have e' : A = ψ ∘ fun ω (u : Set.Iic τ) => V u ω := rfl
    rw [e, e']
    exact h.comp mφ mψ
  have ind2 : IndepFun R M P := by
    have h := hV.toIsPreBrownianReal.indepFun_shift (τ + τ)
    let φ : (ℝ≥0 → ℝ) → ℕ → ℝ := fun f k => f (τ - q k) - f τ
    have hτ2 : τ ∈ Set.Iic (τ + τ) := Set.mem_Iic.2 le_self_add
    let ψ : (Set.Iic (τ + τ) → ℝ) → ℝ := fun p => p ⟨τ + τ, Set.mem_Iic.2 le_rfl⟩ - p ⟨τ, hτ2⟩
    have mφ : Measurable φ :=
      Measurable.of_eval fun k =>
        (measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) _).sub
          (measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) _)
    have mψ : Measurable ψ :=
      (measurable_pi_apply (X := fun _ : Set.Iic (τ + τ) => ℝ) _).sub
        (measurable_pi_apply (X := fun _ : Set.Iic (τ + τ) => ℝ) _)
    have e : R = φ ∘ fun ω u => V (τ + τ + u) ω - V (τ + τ) ω := by
      funext ω k
      have e1 : τ + τ + (τ - q k) = T - q k := by
        symm
        refine tsub_eq_of_eq_add ?_
        have hsum : τ - q k + q k = τ := tsub_add_cancel_of_le (hqτ k)
        calc T = τ + τ + τ := h3
          _ = τ + τ + (τ - q k + q k) := by rw [hsum]
          _ = τ + τ + (τ - q k) + q k := by simp only [add_assoc]
      have e2 : τ + τ + τ = T := h3.symm
      simp only [R, φ, Function.comp, e1, e2]
      ring
    have e' : M = ψ ∘ fun ω (u : Set.Iic (τ + τ)) => V u ω := rfl
    rw [e, e']
    exact h.comp mφ mψ
  set μA : Measure (ℕ → ℝ) := P.map A with hμA
  set μM : Measure ℝ := P.map M with hμM
  set μR : Measure (ℕ → ℝ) := P.map R with hμR
  have joint : P.map (fun ω => (A ω, (M ω, R ω))) = μA.prod (μM.prod μR) := by
    have j1 : P.map (fun ω => (M ω, R ω)) = μM.prod μR :=
      (indepFun_iff_map_prod_eq_prod_map_map mM.aemeasurable mR.aemeasurable).1 ind2.symm
    rw [← j1]
    exact (indepFun_iff_map_prod_eq_prod_map_map mA.aemeasurable
      (mM.prodMk mR).aemeasurable).1 ind1.symm
  have lawM : μM = gaussianReal 0 τ := by
    have h : P.map (V (τ + τ) - V τ)
        = gaussianReal 0 (nndist ((τ + τ : ℝ≥0) : ℝ) (τ : ℝ)) :=
      (hV.toIsPreBrownianReal.hasLaw_sub (τ + τ) τ).map_eq
    have e : nndist ((τ + τ : ℝ≥0) : ℝ) (τ : ℝ) = τ := by
      apply NNReal.eq
      rw [coe_nndist, Real.dist_eq, NNReal.coe_add, add_sub_cancel_right,
        abs_of_nonneg τ.coe_nonneg]
    rw [e] at h
    exact h
  -- the reversed last third has the law of the first third
  have lawR : μR = μA := by
    set Y : ℝ≥0 → Ω → ℝ := fun v ω => V (T - v) ω - V T ω + (V (max v T) ω - V T ω) with hY
    have hYb := W03_curveDensity_reverse hV.toIsPreBrownianReal T
    have hlaw := W03_curveDensity_law hV.toIsPreBrownianReal hYb hVm
      fun v => ((hVm _).sub (hVm _)).add ((hVm _).sub (hVm _))
    have mq : Measurable fun f : ℝ≥0 → ℝ => fun k => f (q k) :=
      Measurable.of_eval fun k => measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) _
    have mY : Measurable fun ω v => Y v ω :=
      Measurable.of_eval fun v => ((hVm _).sub (hVm _)).add ((hVm _).sub (hVm _))
    have mV : Measurable fun ω v => V v ω := Measurable.of_eval fun v => hVm v
    have eR : R = (fun f : ℝ≥0 → ℝ => fun k => f (q k)) ∘ fun ω v => Y v ω := by
      funext ω k
      have hk : q k ≤ T := (hqτ k).trans hτT
      simp only [R, Y, Function.comp, max_eq_right hk]
      ring
    have eA : A = (fun f : ℝ≥0 → ℝ => fun k => f (q k)) ∘ fun ω v => V v ω := rfl
    rw [hμR, hμA, eR, eA, ← Measure.map_map mq mY, ← Measure.map_map mq mV]
    exact congrArg _ hlaw
  -- survival on the first third
  set SA : ℝ → Set (ℕ → ℝ) := fun r => {a | ∀ k, a k ≤ r + 4 * Real.log (1 + q k)} with hSA
  have mSA : MeasurableSet {p : ℝ × (ℕ → ℝ) | p.2 ∈ SA p.1} := by
    have e : {p : ℝ × (ℕ → ℝ) | p.2 ∈ SA p.1} =
        ⋂ k, {p : ℝ × (ℕ → ℝ) | p.2 k ≤ p.1 + 4 * Real.log (1 + q k)} := by
      ext p
      simp [SA]
    rw [e]
    exact MeasurableSet.iInter fun k => measurableSet_le
      ((measurable_pi_apply (X := fun _ : ℕ => ℝ) k).comp measurable_snd)
      (measurable_fst.add_const _)
  have mSA1 : ∀ r, MeasurableSet (SA r) := fun r => measurable_prodMk_left (x := r) mSA
  have surv : ∀ r : ℝ, 0 ≤ r →
      μA (SA r) ≤ ENNReal.ofReal (C1 * (1 + r) * (1 + (τ : ℝ)) ^ (-(1 : ℝ) / 2)) := by
    intro r hr
    rw [hμA, Measure.map_apply mA (mSA1 r)]
    have hle : P (A ⁻¹' SA r) ≤ P {ω | ∀ u ≤ τ, V u ω ≤ r + 4 * Real.log (1 + u)} := by
      refine measure_mono_ae ?_
      filter_upwards [hV.cont] with ω hc hω
      intro u hu
      refine dense (fun u => V u ω) (fun u : ℝ≥0 => r + 4 * Real.log (1 + u)) hc ?_ hω u hu
      refine continuous_const.add (continuous_const.mul (Continuous.log
        (continuous_const.add NNReal.continuous_coe) fun x => ?_))
      have := x.coe_nonneg
      positivity
    refine hle.trans ((hC0 r τ hr).trans (ENNReal.ofReal_le_ofReal ?_))
    have : 0 ≤ (1 + (τ : ℝ)) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) this
  -- the event below the curve
  set G : ℝ := curve n B t - curve n B s + d with hG
  set g' : ℝ → ℝ≥0∞ := (Set.Ici (0 : ℝ)).indicator g with hg'
  have mg' : Measurable g' := hg.indicator measurableSet_Ici
  set gap : (ℕ → ℝ) × ℝ × (ℕ → ℝ) → ℝ := fun p => G - p.1 0 - p.2.1 + p.2.2 0 with hgap
  have mgap : Measurable gap :=
    ((measurable_const.sub ((measurable_pi_apply (X := fun _ : ℕ => ℝ) 0).comp
      measurable_fst)).sub (measurable_fst.comp measurable_snd)).add
      ((measurable_pi_apply (X := fun _ : ℕ => ℝ) 0).comp (measurable_snd.comp measurable_snd))
  set F : (ℕ → ℝ) × ℝ × (ℕ → ℝ) → ℝ≥0∞ := fun p =>
    (SA d).indicator (fun _ => 1) p.1 * ((SA (gap p)).indicator (fun _ => 1) p.2.2 * g' (gap p))
    with hF
  have mF : Measurable F := by
    refine ((measurable_const.indicator (mSA1 d)).comp measurable_fst).mul
      (Measurable.mul ?_ (mg'.comp mgap))
    have e : (fun p : (ℕ → ℝ) × ℝ × (ℕ → ℝ) => (SA (gap p)).indicator (fun _ => (1 : ℝ≥0∞)) p.2.2)
        = ((fun p => (gap p, p.2.2)) ⁻¹' {p : ℝ × (ℕ → ℝ) | p.2 ∈ SA p.1}).indicator
          (fun _ => 1) := rfl
    rw [e]
    exact measurable_const.indicator
      ((mgap.prodMk (measurable_snd.comp measurable_snd)) mSA)
  have step1 : ∫⁻ ω in {ω | ∀ u ≤ t - s, curve n B s - d + W u ω ≤ curve n B (s + u)},
        g (curve n B t - (curve n B s - d + W (t - s) ω)) ∂P ≤
      ∫⁻ ω, F (A ω, (M ω, R ω)) ∂P := by
    refine (setLIntegral_mono_ae (g := fun ω => F (A ω, (M ω, R ω)))
      (mF.comp (mA.prodMk (mM.prodMk mR))).aemeasurable ?_).trans (setLIntegral_le_lintegral _ _)
    filter_upwards [hWV, hV.cont] with ω he hc hω
    have hev : ∀ u ≤ T, curve n B s - d + V u ω ≤ curve n B ((s : ℝ) + u) := by
      intro u hu
      rw [← he u]
      exact hω u hu
    have hsT : (s : ℝ) + T = t := by rw [hTr]; ring
    have hs0 : (0 : ℝ) ≤ s := s.coe_nonneg
    have hsn : (s : ℝ) ≤ n := by linarith
    have hn0 : (0 : ℝ) ≤ n := hs0.trans hsn
    have hVT : V T ω = A ω 0 + M ω - R ω 0 := by
      have e : T - τ = τ + τ := tsub_eq_of_eq_add h3
      simp only [A, M, R, hq0, e]
      ring
    have hgapω : gap (A ω, (M ω, R ω)) = G - V T ω := by
      simp only [gap, hVT]
      ring
    have hend := hev T le_rfl
    rw [hsT] at hend
    have hpos : 0 ≤ G - V T ω := by rw [hG]; linarith
    have hAmem : A ω ∈ SA d := by
      intro k
      have hk : q k ≤ T := (hqτ k).trans hτT
      have hk' : (q k : ℝ) ≤ T := by exact_mod_cast hk
      have hk0 : (0 : ℝ) ≤ q k := (q k).coe_nonneg
      have hl := W03_curveDensity_lip (n := n) (B := B) (a := (s : ℝ) + q k) (b := s)
        (δ := q k) (by linarith) (by linarith) hs0 hsn
        (by rw [add_sub_cancel_left, abs_of_nonneg hk0])
      have := hev (q k) hk
      change V (q k) ω ≤ d + 4 * Real.log (1 + q k)
      linarith
    have hRmem : R ω ∈ SA (G - V T ω) := by
      intro k
      have hk : q k ≤ T := (hqτ k).trans hτT
      have hk' : (q k : ℝ) ≤ T := by exact_mod_cast hk
      have hk0 : (0 : ℝ) ≤ q k := (q k).coe_nonneg
      have hl := W03_curveDensity_lip (n := n) (B := B) (a := (t : ℝ) - q k) (b := t)
        (δ := q k) (by linarith) (by linarith) (by linarith) htn
        (by rw [abs_sub_comm, sub_sub_cancel, abs_of_nonneg hk0])
      have h := hev (T - q k) tsub_le_self
      have e : (s : ℝ) + ((T - q k : ℝ≥0) : ℝ) = (t : ℝ) - q k := by
        rw [NNReal.coe_sub hk, ← hsT]
        ring
      rw [e] at h
      change V (T - q k) ω - V T ω ≤ G - V T ω + 4 * Real.log (1 + q k)
      rw [hG]
      linarith
    have hgoal : curve n B t - (curve n B s - d + W (t - s) ω) = G - V T ω := by
      rw [← hT, he T, hG]
      ring
    rw [hgoal]
    have eF : F (A ω, (M ω, R ω)) = g (G - V T ω) := by
      have hpos' : G - V T ω ∈ Set.Ici (0 : ℝ) := hpos
      simp only [F, hgapω]
      rw [Set.indicator_of_mem hAmem, Set.indicator_of_mem hRmem, hg',
        Set.indicator_of_mem hpos', one_mul, one_mul]
    rw [eF]
  -- integrate the middle third first
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (2 * Real.pi * τ))⁻¹ with hc
  set H : (ℕ → ℝ) → ℝ → ℝ≥0∞ := fun b r => (SA r).indicator (fun _ => 1) b * g' r with hH
  have mH : Measurable fun p : (ℕ → ℝ) × ℝ => H p.1 p.2 := by
    have e : (fun p : (ℕ → ℝ) × ℝ => (SA p.2).indicator (fun _ => (1 : ℝ≥0∞)) p.1)
        = (Prod.swap ⁻¹' {p : ℝ × (ℕ → ℝ) | p.2 ∈ SA p.1}).indicator (fun _ => 1) := rfl
    refine Measurable.mul ?_ (mg'.comp measurable_snd)
    rw [e]
    exact measurable_const.indicator (measurable_swap mSA)
  have step2 : ∫⁻ ω, F (A ω, (M ω, R ω)) ∂P ≤
      c * (μA (SA d) * ∫⁻ r, g' r * μR (SA r)) := by
    rw [← lintegral_map mF (mA.prodMk (mM.prodMk mR)), joint, lintegral_prod _ mF.aemeasurable]
    have inner : ∀ a, ∫⁻ p, F (a, p) ∂(μM.prod μR) ≤
        (SA d).indicator (fun _ => 1) a * (c * ∫⁻ r, g' r * μR (SA r)) := by
      intro a
      have mFa : Measurable fun p => F (a, p) := mF.comp measurable_prodMk_left
      rw [lintegral_prod_symm _ mFa.aemeasurable]
      have hb : ∀ b, ∫⁻ m, F (a, (m, b)) ∂μM ≤
          (SA d).indicator (fun _ => 1) a * (c * ∫⁻ r, H b r) := by
        intro b
        have mHb : Measurable fun r => H b r := mH.comp measurable_prodMk_left
        have e : ∀ m, F (a, (m, b)) =
            (SA d).indicator (fun _ => 1) a * H b (G - a 0 + b 0 - m) := by
          intro m
          have : gap (a, (m, b)) = G - a 0 + b 0 - m := by simp only [gap]; ring
          simp only [F, H, this]
        simp_rw [e]
        have mHb' : Measurable fun m => H b (G - a 0 + b 0 - m) :=
          mHb.comp (measurable_const.sub measurable_id)
        rw [lintegral_const_mul _ mHb', lawM]
        exact mul_le_mul_right (W03_curveDensity_gauss hτ0 _ mHb _) _
      refine (lintegral_mono hb).trans (le_of_eq ?_)
      have mI : Measurable fun b => ∫⁻ r, H b r := mH.lintegral_prod_right'
      rw [lintegral_const_mul _ (mI.const_mul c), lintegral_const_mul _ mI,
        lintegral_lintegral_swap mH.aemeasurable]
      congr 2
      refine lintegral_congr fun r => ?_
      simp only [H]
      rw [lintegral_mul_const _ (measurable_const.indicator (mSA1 r)),
        lintegral_indicator_const (mSA1 r), one_mul, mul_comm]
    refine (lintegral_mono inner).trans (le_of_eq ?_)
    rw [lintegral_mul_const _ (measurable_const.indicator (mSA1 d)),
      lintegral_indicator_const (mSA1 d), one_mul]
    ring
  -- collect the three bounds
  set w : ℝ := (1 + (τ : ℝ)) ^ (-(1 : ℝ) / 2) with hw
  have hw0 : 0 ≤ w := Real.rpow_nonneg (by positivity) _
  have step3 : ∫⁻ r, g' r * μR (SA r) ≤
      ∫⁻ r in Set.Ioi 0, ENNReal.ofReal (C1 * (1 + r) * w) * g r := by
    rw [setLIntegral_congr (Ioi_ae_eq_Ici (a := (0 : ℝ))),
      ← lintegral_indicator measurableSet_Ici]
    refine lintegral_mono fun r => ?_
    by_cases hr : r ∈ Set.Ici (0 : ℝ)
    · simp only [hg', Set.indicator_of_mem hr]
      rw [mul_comm, lawR]
      exact mul_le_mul_left (surv r hr) _
    · simp only [hg', Set.indicator_of_notMem hr, zero_mul, le_refl]
  refine step1.trans (step2.trans ?_)
  refine (mul_le_mul_right (mul_le_mul' (surv d hd) step3) c).trans ?_
  have mlin : Measurable fun r : ℝ => ENNReal.ofReal (C1 * (1 + r) * w) * g r :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul hg
  rw [← lintegral_const_mul _ mlin, ← lintegral_const_mul _ (mlin.const_mul _)]
  refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
  have hr0 : (0 : ℝ) ≤ r := le_of_lt hr
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  have h1r : 0 ≤ 1 + r := by linarith
  have h1d : 0 ≤ 1 + d := by linarith
  have hx : 0 ≤ C1 * (1 + d) * w := mul_nonneg (mul_nonneg hC10 h1d) hw0
  rw [hc, ← ENNReal.ofReal_mul (inv_nonneg.2 (Real.sqrt_nonneg _)),
    ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) hx)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← hTr]
  have hT0 : (0 : ℝ) < 1 + T := by linarith
  have hρ : (Real.sqrt (2 * Real.pi * τ))⁻¹ ≤ (1 + (T : ℝ)) ^ (-(1 : ℝ) / 2) := by
    have e : (1 + (T : ℝ)) ^ (-(1 : ℝ) / 2) = (Real.sqrt (1 + T))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hT0.le]
      norm_num
    rw [e]
    refine inv_anti₀ (Real.sqrt_pos.2 hT0) (Real.sqrt_le_sqrt ?_)
    rw [hτr]
    have hpi := Real.pi_gt_three
    nlinarith
  have hww : w * w ≤ 3 * (1 + (T : ℝ)) ^ (-(1 : ℝ)) := by
    have hτ1 : (0 : ℝ) < 1 + τ := by positivity
    have e : w * w = (1 + (τ : ℝ))⁻¹ := by
      rw [hw, ← Real.rpow_add hτ1, ← Real.rpow_neg_one]
      norm_num
    rw [e, Real.rpow_neg_one, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ hτ1 hT0, hτr]
    linarith
  have hsplit : (1 + (T : ℝ)) ^ (-(3 : ℝ) / 2) =
      (1 + (T : ℝ)) ^ (-(1 : ℝ) / 2) * (1 + (T : ℝ)) ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_add hT0]
    norm_num
  have hρ0 : 0 ≤ (1 + (T : ℝ)) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hT0.le _
  have hC2 : 0 ≤ C1 ^ 2 * (1 + d) * (1 + r) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) h1d) h1r
  calc (Real.sqrt (2 * Real.pi * τ))⁻¹ * (C1 * (1 + d) * w) * (C1 * (1 + r) * w)
      = C1 ^ 2 * (1 + d) * (1 + r) * ((Real.sqrt (2 * Real.pi * τ))⁻¹ * (w * w)) := by ring
    _ ≤ C1 ^ 2 * (1 + d) * (1 + r) *
          ((1 + (T : ℝ)) ^ (-(1 : ℝ) / 2) * (3 * (1 + (T : ℝ)) ^ (-(1 : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hρ hww (mul_nonneg hw0 hw0) hρ0) hC2
    _ = 3 * C1 ^ 2 * (1 + d) * (1 + r) * (1 + (T : ℝ)) ^ (-(3 : ℝ) / 2) := by
        rw [hsplit]
        ring

end D4
