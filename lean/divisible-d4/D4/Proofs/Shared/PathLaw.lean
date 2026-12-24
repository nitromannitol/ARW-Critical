-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
The path `s ↦ h_s(x)` of a lattice input is a Brownian motion on `[0, V(N)]`
(l.269), and the formulas of l.386-395 for Brownian motion with drift killed at a
barrier, transferred to its increments.
-/
import D4.Pieces.Scales
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Process.FiniteDimensionalLaws
import LatticeProb.Prob.BrownianPathLaws.BrownianMotionExistsHolds

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### Two centred Gaussian processes with the same covariance -/

/-- The law of a linear functional of finitely many values of a centred Gaussian
process. -/
private theorem pathLaw_marginal {T Ω : Type*} [MeasurableSpace Ω] (I : Finset T) [DecidableEq I]
    (L : StrongDual ℝ (I → ℝ)) (hL : ∀ v : I → ℝ, L v = ∑ i : I, L (Pi.single i 1) * v i)
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (Z : T → Ω → ℝ) (hZ : IsGaussianProcess Z ρ)
    (hZ0 : ∀ t, ∫ ω, Z t ω ∂ρ = 0) :
    (ρ.map (fun ω => I.restrict (Z · ω))).map L = gaussianReal 0
      (∑ i : I, ∑ j : I, (L (Pi.single i 1) * L (Pi.single j 1)) *
        cov[Z i, Z j; ρ]).toNNReal := by
  have hg : HasGaussianLaw (fun ω => I.restrict (Z · ω)) ρ := hZ.hasGaussianLaw I
  have hgL : HasGaussianLaw (fun ω => L (I.restrict (Z · ω))) ρ := hg.map L
  have hmem : ∀ i : I, MemLp (fun ω => L (Pi.single i 1) * Z i ω) 2 ρ := fun i =>
    ((hZ.hasGaussianLaw_eval (t := (i : T))).memLp_two).const_mul _
  have hfun : (fun ω => L (I.restrict (Z · ω))) =
      fun ω => ∑ i : I, L (Pi.single i 1) * Z i ω := by
    funext ω
    rw [hL]
    rfl
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.aemeasurable hg.aemeasurable,
    Function.comp_def, hgL.map_eq_gaussianReal, hfun]
  have h0 : ∫ ω, ∑ i : I, L (Pi.single i 1) * Z i ω ∂ρ = 0 := by
    rw [integral_finsetSum _ fun i _ => (hmem i).integrable one_le_two]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, hZ0, mul_zero]
  have hv : Var[fun ω => ∑ i : I, L (Pi.single i 1) * Z i ω; ρ] =
      ∑ i : I, ∑ j : I, (L (Pi.single i 1) * L (Pi.single j 1)) * cov[Z i, Z j; ρ] := by
    rw [← covariance_self, covariance_fun_sum_fun_sum hmem hmem]
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [covariance_const_mul_left, covariance_const_mul_right]
      ring
    · exact (memLp_finsetSum _ fun i _ => hmem i).aemeasurable
  rw [h0, hv]

theorem pathLaw_gauss_eq {T Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : T → Ω → ℝ} {Y : T → Ω' → ℝ} (hX : IsGaussianProcess X P)
    (hY : IsGaussianProcess Y Q) (mX : AEMeasurable (fun ω t => X t ω) P)
    (mY : AEMeasurable (fun ω t => Y t ω) Q) (hX0 : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hY0 : ∀ t, ∫ ω, Y t ω ∂Q = 0) (hc : ∀ s t, cov[X s, X t; P] = cov[Y s, Y t; Q]) :
    P.map (fun ω t => X t ω) = Q.map (fun ω t => Y t ω) := by
  classical
  have key : ∀ I : Finset T,
      P.map (fun ω => I.restrict (X · ω)) = Q.map (fun ω => I.restrict (Y · ω)) := by
    intro I
    apply Measure.ext_of_charFunDual
    funext L
    rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
    congr 1
    have hL : ∀ v : I → ℝ, L v = ∑ i : I, L (Pi.single i 1) * v i := by
      intro v
      conv_lhs => rw [← Finset.univ_sum_single v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (Pi.single i (v i) : I → ℝ) = v i • Pi.single i 1 := by
        rw [← Pi.single_smul]
        simp
      rw [this, map_smul, smul_eq_mul, mul_comm]
    rw [pathLaw_marginal I L hL P X hX hX0, pathLaw_marginal I L hL Q Y hY hY0]
    simp_rw [hc]
  have h1 := isProjectiveLimit_map mX
  have h2 := isProjectiveLimit_map mY
  simp_rw [key] at h1
  have : ∀ I : Finset T, IsFiniteMeasure (Q.map (fun ω => I.restrict (Y · ω))) := fun I =>
    inferInstance
  exact h1.unique h2

/-! ### A countable set of times -/

private noncomputable def pathLaw_rat : ℕ → ℚ := (exists_surjective_nat ℚ).choose

/-- `v` and the rationals, moved into `[0, v]`. -/
noncomputable def pathLaw_time (v : ℝ) : ℕ → ℝ
  | 0 => v
  | n + 1 => max 0 (min v (pathLaw_rat n : ℝ))

theorem pathLaw_time_mem {v : ℝ} (hv : 0 ≤ v) (n : ℕ) : pathLaw_time v n ∈ Set.Icc 0 v := by
  cases n with
  | zero => exact ⟨hv, le_rfl⟩
  | succ n => exact ⟨le_max_left _ _, max_le hv (min_le_left _ _)⟩

theorem pathLaw_forall_iff {v : ℝ} (hv : 0 ≤ v) {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) :
    (∀ n, f (pathLaw_time v n) ≤ c) ↔ ∀ s ∈ Set.Icc 0 v, f s ≤ c := by
  refine ⟨fun h s hs => ?_, fun h n => h _ (pathLaw_time_mem hv n)⟩
  have hg : Continuous fun q : ℝ => f (max 0 (min v q)) :=
    hf.comp (continuous_const.max (continuous_const.min continuous_id))
  have hq : ∀ q : ℚ, f (max 0 (min v (q : ℝ))) ≤ c := by
    intro q
    obtain ⟨n, hn⟩ : ∃ n, pathLaw_rat n = q := (exists_surjective_nat ℚ).choose_spec q
    rw [← hn]
    exact h (n + 1)
  have hall : ∀ q : ℝ, f (max 0 (min v q)) ≤ c := by
    intro q
    exact Rat.denseRange_cast.induction_on (p := fun q : ℝ => f (max 0 (min v q)) ≤ c) q
      (isClosed_le hg continuous_const) hq
  have := hall s
  rwa [min_eq_right hs.2, max_eq_right hs.1] at this

/-! ### The path of a lattice input -/

section Input

variable {Ω : Type} [MeasurableSpace Ω] {χ : 𝓢(ℝ, ℝ)} {N : ℝ} {P : Measure Ω}
  {h : ℝ → Z4 → Ω → ℝ} {Fl : Z4 → Ω → ℝ}

theorem pathLaw_gaussian (H : IsLatticeInput χ N P h Fl) :
    IsGaussianProcess (fun p : ℝ × Z4 => h p.1 p.2) P :=
  H.gaussian.comp_right Sum.inl

theorem pathLaw_memLp (H : IsLatticeInput χ N P h Fl) (s : ℝ) (x : Z4) : MemLp (h s x) 2 P :=
  ((pathLaw_gaussian H).hasGaussianLaw_eval (t := (s, x))).memLp_two

/-- `E h_s(x) h_{s'}(x) = min s s'` (l.269). -/
theorem pathLaw_second_moment (hS : S08_variance) (hχ : Admissible χ) (hN : 0 < N)
    (H : IsLatticeInput χ N P h Fl) (x : Z4) {s s' : ℝ} (hs : s ∈ Set.Icc 0 (Vsc χ N))
    (hs' : s' ∈ Set.Icc 0 (Vsc χ N)) : ∫ ω, h s x ω * h s' x ω ∂P = min s s' := by
  obtain ⟨-, -, -, -, hint, htau, -⟩ := hS χ hχ
  rw [H.cov_h s hs s' hs' x x]
  unfold covH
  rw [sub_self]
  have hm0 : 0 ≤ min s s' := le_min hs.1 hs'.1
  have hmV : min s s' ≤ Vsc χ N := (min_le_left _ _).trans hs.2
  obtain ⟨h0τ, hVτ⟩ := htau (Vsc χ N - min s s') (by linarith)
  have hτN : tau χ (Vsc χ N - min s s') ≤ N :=
    csInf_le ⟨0, fun t ht => ht.1⟩ ⟨hN.le, by linarith⟩
  have hi := hint N hN
  rw [← Set.Ioc_union_Ioc_eq_Ioc h0τ hτN] at hi
  have hsplit : Vsc χ N = Vsc χ (tau χ (Vsc χ N - min s s')) +
      ∫ t in Set.Ioc (tau χ (Vsc χ N - min s s')) N, Klat χ t 0 / t := by
    conv_lhs => unfold Vsc
    rw [← Set.Ioc_union_Ioc_eq_Ioc h0τ hτN,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        hi.left_of_union hi.right_of_union]
    rfl
  linarith

theorem pathLaw_cov (hS : S08_variance) (hχ : Admissible χ) (hN : 0 < N)
    (H : IsLatticeInput χ N P h Fl) (x : Z4) {s s' : ℝ} (hs : s ∈ Set.Icc 0 (Vsc χ N))
    (hs' : s' ∈ Set.Icc 0 (Vsc χ N)) : cov[h s x, h s' x; P] = min s s' := by
  have : IsProbabilityMeasure P := H.gaussian.isProbabilityMeasure
  rw [covariance_eq_sub (pathLaw_memLp H s x) (pathLaw_memLp H s' x), H.centred_h,
    zero_mul, sub_zero]
  exact pathLaw_second_moment hS hχ hN H x hs hs'

theorem pathLaw_zero (hS : S08_variance) (hχ : Admissible χ) (hN : 0 < N)
    (H : IsLatticeInput χ N P h Fl) (x : Z4) (hV : 0 ≤ Vsc χ N) : h 0 x =ᵐ[P] 0 := by
  have h0 : ∫ ω, h 0 x ω * h 0 x ω ∂P = 0 := by
    rw [pathLaw_second_moment hS hχ hN H x ⟨le_rfl, hV⟩ ⟨le_rfl, hV⟩, min_self]
  have hi : Integrable (fun ω => h 0 x ω * h 0 x ω) P :=
    (pathLaw_memLp H 0 x).integrable_mul (pathLaw_memLp H 0 x)
  have := (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg (h 0 x ω)) hi).1 h0
  filter_upwards [this] with ω hω
  exact mul_self_eq_zero.1 hω

/-- The formula for the drift `a` and the barrier `c` (l.393-395), for the increments
of the path after the time `k`. -/
theorem pathLaw_killed (hP3 : P03_killed) (hS : S08_variance) (hχ : Admissible χ)
    (hN : 0 < N) (H : IsLatticeInput χ N P h Fl) (x : Z4) {k v : ℝ} (hk : 0 ≤ k) (hv : 0 < v)
    (hkv : k + v ≤ Vsc χ N) (a c : ℝ) (hc : 0 < c) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ω in {ω | ∀ s ∈ Set.Icc 0 v, h (k + s) x ω - h k x ω - a * s ≤ c},
        g (c + a * v - (h (k + v) x ω - h k x ω)) ∂P =
      ∫⁻ r in Set.Ioi 0,
        ENNReal.ofReal (Real.exp (a * (r - c) - a ^ 2 * v / 2) * killedDensity v c r) * g r := by
  have : IsProbabilityMeasure P := H.gaussian.isProbabilityMeasure
  obtain ⟨Ω', _, Q, B, _, hB⟩ := LatticeProb.brownianMotionExists_holds
  set e : ℕ → ℝ := pathLaw_time v with he
  have hmem : ∀ n, e n ∈ Set.Icc 0 v := pathLaw_time_mem hv.le
  set X : ℕ → Ω → ℝ := fun n ω => h (k + e n) x ω - h k x ω with hX
  set Y : ℕ → Ω' → ℝ := fun n ω => B (e n).toNNReal ω with hY
  have hXm : ∀ n, Measurable (X n) := fun n => (H.measurable_h _ _).sub (H.measurable_h _ _)
  have mX : AEMeasurable (fun ω n => X n ω) P := (Measurable.of_eval hXm).aemeasurable
  have mY : AEMeasurable (fun ω n => Y n ω) Q :=
    AEMeasurable.of_eval fun n => hB.toIsPreBrownianReal.aemeasurable _
  have gX : IsGaussianProcess X P := by
    refine (pathLaw_gaussian H).of_isGaussianProcess fun n => ?_
    classical
    refine ⟨{(k + e n, x), (k, x)},
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) ⟨(k + e n, x), by simp⟩ -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) ⟨(k, x), by simp⟩, fun ω => ?_⟩
    simp [hX]
  have gY : IsGaussianProcess Y Q :=
    hB.toIsPreBrownianReal.isGaussianProcess.comp_right fun n => (e n).toNNReal
  have hk' : k ∈ Set.Icc 0 (Vsc χ N) := ⟨hk, by linarith⟩
  have hke : ∀ n, k + e n ∈ Set.Icc 0 (Vsc χ N) := fun n =>
    ⟨add_nonneg hk (hmem n).1, by linarith [(hmem n).2]⟩
  have X0 : ∀ n, ∫ ω, X n ω ∂P = 0 := by
    intro n
    simp only [hX]
    rw [integral_sub ((pathLaw_memLp H _ _).integrable one_le_two)
      ((pathLaw_memLp H _ _).integrable one_le_two), H.centred_h, H.centred_h, sub_zero]
  have Y0 : ∀ n, ∫ ω, Y n ω ∂Q = 0 := fun n => hB.toIsPreBrownianReal.integral_eval _
  have hcov : ∀ n m, cov[X n, X m; P] = cov[Y n, Y m; Q] := by
    intro n m
    have h1 : cov[Y n, Y m; Q] = min (e n) (e m) := by
      simp only [hY]
      rw [hB.toIsPreBrownianReal.covariance_eval]
      rw [NNReal.coe_min, Real.coe_toNNReal _ (hmem n).1, Real.coe_toNNReal _ (hmem m).1]
    have hXe : ∀ n, X n = h (k + e n) x - h k x := fun n => rfl
    have h2 : cov[X n, X m; P] = min (e n) (e m) := by
      rw [hXe, hXe, covariance_sub_left (pathLaw_memLp H _ _) (pathLaw_memLp H _ _)
          ((pathLaw_memLp H _ _).sub (pathLaw_memLp H _ _)),
        covariance_sub_right (pathLaw_memLp H _ _) (pathLaw_memLp H _ _) (pathLaw_memLp H _ _),
        covariance_sub_right (pathLaw_memLp H _ _) (pathLaw_memLp H _ _) (pathLaw_memLp H _ _),
        pathLaw_cov hS hχ hN H x (hke n) (hke m), pathLaw_cov hS hχ hN H x (hke n) hk',
        pathLaw_cov hS hχ hN H x hk' (hke m), pathLaw_cov hS hχ hN H x hk' hk',
        min_add_add_left, min_self,
        min_eq_right (show k ≤ k + e n by linarith [(hmem n).1]),
        min_eq_left (show k ≤ k + e m by linarith [(hmem m).1])]
      ring
    rw [h1, h2]
  have hlaw := pathLaw_gauss_eq gX gY mX mY X0 Y0 hcov
  set A : Set (ℕ → ℝ) := {w | ∀ n, w n - a * e n ≤ c} with hA
  have hAm : MeasurableSet A := by
    have : A = ⋂ n, {w : ℕ → ℝ | w n - a * e n ≤ c} := by
      ext w
      simp [hA]
    rw [this]
    exact MeasurableSet.iInter fun n =>
      measurableSet_le ((measurable_pi_apply n).sub_const _) measurable_const
  set F : (ℕ → ℝ) → ℝ≥0∞ := A.indicator fun w => g (c + a * v - w 0) with hF
  have hFm : Measurable F :=
    (hg.comp (measurable_const.sub (measurable_pi_apply 0))).indicator hAm
  have he0 : e 0 = v := rfl
  have hXset : {ω | ∀ s ∈ Set.Icc 0 v, h (k + s) x ω - h k x ω - a * s ≤ c} =
      (fun ω n => X n ω) ⁻¹' A := by
    ext ω
    have hcont : Continuous fun s => h (k + s) x ω - h k x ω - a * s :=
      (((H.continuous x ω).comp (continuous_const.add continuous_id)).sub
        continuous_const).sub (continuous_const.mul continuous_id)
    exact (pathLaw_forall_iff hv.le hcont c).symm
  have hXint : ∫⁻ ω in {ω | ∀ s ∈ Set.Icc 0 v, h (k + s) x ω - h k x ω - a * s ≤ c},
      g (c + a * v - (h (k + v) x ω - h k x ω)) ∂P = ∫⁻ ω, F (fun n => X n ω) ∂P := by
    rw [hXset, ← lintegral_indicator ((Measurable.of_eval hXm) hAm)]
    refine lintegral_congr fun ω => ?_
    rfl
  set S : Set Ω' := {ω | ∀ s ≤ v.toNNReal, B s ω - a * s ≤ c} with hS'
  have hSeq : S =ᵐ[Q] ((fun ω n => Y n ω) ⁻¹' A : Set Ω') := by
    filter_upwards [hB.cont] with ω hω
    apply propext
    have hcont : Continuous fun s : ℝ => B s.toNNReal ω - a * s :=
      (hω.comp continuous_real_toNNReal).sub (continuous_const.mul continuous_id)
    refine Iff.trans ?_ (pathLaw_forall_iff hv.le hcont c).symm
    change (∀ s ≤ v.toNNReal, B s ω - a * s ≤ c) ↔ _
    refine ⟨fun hs s hsv => ?_, fun hs s hsv => ?_⟩
    · have := hs s.toNNReal (Real.toNNReal_le_toNNReal hsv.2)
      rwa [Real.coe_toNNReal _ hsv.1] at this
    · have := hs s ⟨s.2, (Real.le_toNNReal_iff_coe_le hv.le).1 hsv⟩
      simpa using this
  have hYint : ∫⁻ ω in S, g (c + a * v - B v.toNNReal ω) ∂Q = ∫⁻ ω, F (fun n => Y n ω) ∂Q := by
    have hnull : NullMeasurableSet ((fun ω n => Y n ω) ⁻¹' A) Q :=
      mY.nullMeasurableSet_preimage hAm
    rw [setLIntegral_congr hSeq, ← lintegral_indicator₀ hnull]
    refine lintegral_congr fun ω => ?_
    rfl
  have h3 := hP3 Ω' Q B hB a c v.toNNReal hc (Real.toNNReal_pos.2 hv) g hg
  rw [Real.coe_toNNReal _ hv.le] at h3
  rw [hXint, ← lintegral_map' hFm.aemeasurable mX, hlaw, lintegral_map' hFm.aemeasurable mY,
    ← hYint, ← h3]

end Input

/-! ### The mass which is not killed, as a function of the barrier -/

/-- `∫_0^∞ e^{a(r-c) - a²v/2} k_v(c, r) dr`. -/
noncomputable def pathLaw_mass (a v c : ℝ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ),
    Real.exp (a * (r - c) - a ^ 2 * v / 2) * killedDensity v c r

theorem pathLaw_density_nonneg {v d r : ℝ} (hv : 0 < v) (hd : 0 ≤ d) (hr : 0 ≤ r) :
    0 ≤ killedDensity v d r := by
  refine mul_nonneg (by positivity) (sub_nonneg.2 (Real.exp_le_exp.2 ?_))
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [mul_nonneg hd hr]

/-- A Gaussian bound, uniform for the barrier in a bounded set. -/
theorem pathLaw_dominate {a v c C r : ℝ} (hv : 0 < v) (hc : 0 ≤ c) (hcC : c ≤ C)
    (hr : 0 ≤ r) :
    ‖Real.exp (a * (r - c) - a ^ 2 * v / 2) * killedDensity v c r‖ ≤
      ((Real.sqrt (2 * Real.pi * v))⁻¹ *
        Real.exp (|a| * C + C ^ 2 / (2 * v) + 4 * v * a ^ 2)) *
      Real.exp (-(1 / (8 * v)) * r ^ 2) := by
  have hk := pathLaw_density_nonneg hv hc hr
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hk)]
  have h1 : killedDensity v c r ≤
      (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(c - r) ^ 2 / (2 * v)) :=
    mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) (by positivity)
  have h2 : a * (r - c) - a ^ 2 * v / 2 + -(c - r) ^ 2 / (2 * v) ≤
      (|a| * C + C ^ 2 / (2 * v) + 4 * v * a ^ 2) + -(1 / (8 * v)) * r ^ 2 := by
    have e1 : a * (r - c) ≤ a * r + |a| * C := by
      have : -(a * c) ≤ |a| * C := by
        calc -(a * c) ≤ |a * c| := neg_le_abs _
          _ = |a| * c := by rw [abs_mul, abs_of_nonneg hc]
          _ ≤ |a| * C := mul_le_mul_of_nonneg_left hcC (abs_nonneg _)
      rw [mul_sub]
      linarith
    have e2 : -(c - r) ^ 2 / (2 * v) ≤ C ^ 2 / (2 * v) - r ^ 2 / (4 * v) := by
      have hcc : c ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ hc hcC 2
      have : -(c - r) ^ 2 ≤ C ^ 2 - r ^ 2 / 2 := by nlinarith [sq_nonneg (r - 2 * c)]
      calc -(c - r) ^ 2 / (2 * v) ≤ (C ^ 2 - r ^ 2 / 2) / (2 * v) :=
            div_le_div_of_nonneg_right this (by positivity)
        _ = C ^ 2 / (2 * v) - r ^ 2 / (4 * v) := by
            field_simp
            ring
    have e3 : a * r ≤ 4 * v * a ^ 2 + r ^ 2 / (8 * v) := by
      have : 0 ≤ (r - 4 * v * a) ^ 2 / (8 * v) := by positivity
      have h' : (r - 4 * v * a) ^ 2 / (8 * v) = r ^ 2 / (8 * v) - a * r + 2 * v * a ^ 2 := by
        field_simp
        ring
      nlinarith [mul_nonneg hv.le (sq_nonneg a)]
    have e4 : -(1 / (8 * v)) * r ^ 2 = r ^ 2 / (8 * v) - r ^ 2 / (4 * v) := by
      field_simp
      ring
    have e5 : 0 ≤ a ^ 2 * v / 2 := by positivity
    linarith
  calc Real.exp (a * (r - c) - a ^ 2 * v / 2) * killedDensity v c r
      ≤ Real.exp (a * (r - c) - a ^ 2 * v / 2) *
          ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(c - r) ^ 2 / (2 * v))) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = (Real.sqrt (2 * Real.pi * v))⁻¹ *
          Real.exp (a * (r - c) - a ^ 2 * v / 2 + -(c - r) ^ 2 / (2 * v)) := by
        rw [Real.exp_add]
        ring
    _ ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ *
          Real.exp ((|a| * C + C ^ 2 / (2 * v) + 4 * v * a ^ 2) + -(1 / (8 * v)) * r ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) (by positivity)
    _ = _ := by
        rw [Real.exp_add]
        ring

theorem pathLaw_density_continuous (v r : ℝ) : Continuous fun c => killedDensity v c r := by
  unfold killedDensity
  fun_prop

theorem pathLaw_mass_integrable {a v c : ℝ} (hv : 0 < v) (hc : 0 ≤ c) :
    IntegrableOn (fun r => Real.exp (a * (r - c) - a ^ 2 * v / 2) * killedDensity v c r)
      (Set.Ioi 0) := by
  have hb : (0 : ℝ) < 1 / (8 * v) := by positivity
  refine Integrable.mono' (((integrable_exp_neg_mul_sq hb).const_mul
    ((Real.sqrt (2 * Real.pi * v))⁻¹ *
      Real.exp (|a| * c + c ^ 2 / (2 * v) + 4 * v * a ^ 2))).integrableOn) ?_ ?_
  · unfold killedDensity
    exact (by fun_prop : Continuous _).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact pathLaw_dominate hv hc le_rfl (le_of_lt hr)

/-- The mass is continuous in the barrier, from the right of zero on. -/
theorem pathLaw_mass_continuousOn {a v C : ℝ} (hv : 0 < v) :
    ContinuousOn (pathLaw_mass a v) (Set.Icc 0 C) := by
  have hb : (0 : ℝ) < 1 / (8 * v) := by positivity
  refine continuousOn_of_dominated (bound := fun r => ((Real.sqrt (2 * Real.pi * v))⁻¹ *
    Real.exp (|a| * C + C ^ 2 / (2 * v) + 4 * v * a ^ 2)) * Real.exp (-(1 / (8 * v)) * r ^ 2))
    ?_ ?_ ?_ ?_
  · intro c _
    unfold killedDensity
    exact (by fun_prop : Continuous _).aestronglyMeasurable
  · intro c hc
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact pathLaw_dominate hv hc.1 hc.2 (le_of_lt hr)
  · exact ((integrable_exp_neg_mul_sq hb).const_mul _).integrableOn
  · refine Eventually.of_forall fun r => Continuous.continuousOn ?_
    exact (by fun_prop : Continuous fun c => Real.exp (a * (r - c) - a ^ 2 * v / 2)).mul
      (pathLaw_density_continuous v r)

theorem pathLaw_mass_zero (a v : ℝ) : pathLaw_mass a v 0 = 0 := by
  unfold pathLaw_mass killedDensity
  simp

section Input2

variable {Ω : Type} [MeasurableSpace Ω] {χ : 𝓢(ℝ, ℝ)} {N : ℝ} {P : Measure Ω}
  {h : ℝ → Z4 → Ω → ℝ} {Fl : Z4 → Ω → ℝ}

theorem pathLaw_measurableSet (H : IsLatticeInput χ N P h Fl) (x : Z4) {k v : ℝ}
    (hv : 0 ≤ v) (a c : ℝ) :
    MeasurableSet {ω | ∀ s ∈ Set.Icc 0 v, h (k + s) x ω - h k x ω - a * s ≤ c} := by
  have : {ω | ∀ s ∈ Set.Icc 0 v, h (k + s) x ω - h k x ω - a * s ≤ c} =
      ⋂ n, {ω | h (k + pathLaw_time v n) x ω - h k x ω - a * pathLaw_time v n ≤ c} := by
    ext ω
    have hcont : Continuous fun s => h (k + s) x ω - h k x ω - a * s :=
      (((H.continuous x ω).comp (continuous_const.add continuous_id)).sub
        continuous_const).sub (continuous_const.mul continuous_id)
    rw [Set.mem_iInter]
    exact (pathLaw_forall_iff hv hcont c).symm
  rw [this]
  exact MeasurableSet.iInter fun n =>
    measurableSet_le (((H.measurable_h _ _).sub (H.measurable_h _ _)).sub_const _)
      measurable_const

/-- The probability of staying below a positive barrier. -/
theorem pathLaw_prob (hP3 : P03_killed) (hS : S08_variance) (hχ : Admissible χ)
    (hN : 0 < N) (H : IsLatticeInput χ N P h Fl) (x : Z4) {k v : ℝ} (hk : 0 ≤ k) (hv : 0 < v)
    (hkv : k + v ≤ Vsc χ N) (a c : ℝ) (hc : 0 < c) :
    P.real {ω | ∀ s ∈ Set.Icc 0 v, h (k + s) x ω - h k x ω - a * s ≤ c} =
      pathLaw_mass a v c := by
  have := pathLaw_killed hP3 hS hχ hN H x hk hv hkv a c hc (fun _ => 1) measurable_const
  simp only [mul_one, setLIntegral_const, one_mul] at this
  rw [Measure.real, this]
  unfold pathLaw_mass
  rw [integral_eq_lintegral_of_nonneg_ae]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (Real.exp_pos _).le (pathLaw_density_nonneg hv hc.le (le_of_lt hr))
  · exact (pathLaw_mass_integrable hv hc.le).aestronglyMeasurable

/-- A path started at zero does not stay below the barrier zero. -/
theorem pathLaw_prob_zero (hP3 : P03_killed) (hS : S08_variance) (hχ : Admissible χ)
    (hN : 0 < N) (H : IsLatticeInput χ N P h Fl) (x : Z4) {k v : ℝ} (hk : 0 ≤ k) (hv : 0 < v)
    (hkv : k + v ≤ Vsc χ N) (a : ℝ) :
    P {ω | ∀ s ∈ Set.Icc 0 v, h (k + s) x ω - h k x ω - a * s ≤ 0} = 0 := by
  have : IsProbabilityMeasure P := H.gaussian.isProbabilityMeasure
  have htend : Tendsto (pathLaw_mass a v) (𝓝[Set.Ioc (0 : ℝ) 1] 0) (𝓝 0) := by
    have := (pathLaw_mass_continuousOn (a := a) (C := 1) hv) 0 ⟨le_rfl, zero_le_one⟩
    rw [ContinuousWithinAt, pathLaw_mass_zero] at this
    exact this.mono_left (nhdsWithin_mono _ Set.Ioc_subset_Icc_self)
  have : (𝓝[Set.Ioc (0 : ℝ) 1] 0).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]
    infer_instance
  have hle : P.real {ω | ∀ s ∈ Set.Icc 0 v, h (k + s) x ω - h k x ω - a * s ≤ 0} ≤ 0 := by
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    rw [← pathLaw_prob hP3 hS hχ hN H x hk hv hkv a c hc.1]
    exact measureReal_mono fun ω hω s hs => (hω s hs).trans hc.1.le
  exact (measureReal_eq_zero_iff).1 (le_antisymm hle measureReal_nonneg)

/-- The maximum of the path with drift has no atom at a positive level. -/
theorem pathLaw_noAtom (hP3 : P03_killed) (hS : S08_variance) (hχ : Admissible χ)
    (hN : 0 < N) (H : IsLatticeInput χ N P h Fl) (x : Z4) {k v : ℝ} (hk : 0 ≤ k) (hv : 0 < v)
    (hkv : k + v ≤ Vsc χ N) (a c : ℝ) (hc : 0 < c) :
    ∀ᵐ ω ∂P, (∀ s ∈ Set.Icc 0 v, h (k + s) x ω - h k x ω - a * s ≤ c) →
      ∀ s ∈ Set.Icc 0 v, h (k + s) x ω - h k x ω - a * s < c := by
  have : IsProbabilityMeasure P := H.gaussian.isProbabilityMeasure
  set E : ℝ → Set Ω := fun c' =>
    {ω | ∀ s ∈ Set.Icc 0 v, h (k + s) x ω - h k x ω - a * s ≤ c'} with hE
  set bad : Set Ω := {ω | (∀ s ∈ Set.Icc 0 v, h (k + s) x ω - h k x ω - a * s ≤ c) ∧
    ∃ s ∈ Set.Icc 0 v, c ≤ h (k + s) x ω - h k x ω - a * s} with hbad
  have htend : Tendsto (fun c' => pathLaw_mass a v c - pathLaw_mass a v c')
      (𝓝[Set.Ioo (c / 2) c] c) (𝓝 0) := by
    have h1 := (pathLaw_mass_continuousOn (a := a) (C := c) hv) c ⟨hc.le, le_rfl⟩
    have h2 : Tendsto (pathLaw_mass a v) (𝓝[Set.Ioo (c / 2) c] c)
        (𝓝 (pathLaw_mass a v c)) :=
      h1.mono_left (nhdsWithin_mono _ fun y hy => ⟨by linarith [hy.1], hy.2.le⟩)
    have h3 := (tendsto_const_nhds (x := pathLaw_mass a v c)
      (f := 𝓝[Set.Ioo (c / 2) c] c)).sub h2
    rwa [sub_self] at h3
  have : (𝓝[Set.Ioo (c / 2) c] c).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsLT (by linarith : c / 2 < c)]
    infer_instance
  have hle : P.real bad ≤ 0 := by
    refine ge_of_tendsto htend ?_
    have hev : ∀ᶠ c' in 𝓝[Set.Ioo (c / 2) c] c, c' ∈ Set.Ioo (c / 2) c := self_mem_nhdsWithin
    filter_upwards [hev] with c' hc'
    have hsub : E c' ⊆ E c := fun ω hω s hs => (hω s hs).trans hc'.2.le
    have hm : MeasurableSet (E c') := pathLaw_measurableSet H x hv.le a c'
    rw [← pathLaw_prob hP3 hS hχ hN H x hk hv hkv a c hc,
      ← pathLaw_prob hP3 hS hχ hN H x hk hv hkv a c' (by linarith [hc'.1]),
      ← measureReal_sdiff hsub hm]
    refine measureReal_mono (fun ω hω => ⟨hω.1, fun hmem => ?_⟩)
    obtain ⟨s, hs, hsc⟩ := hω.2
    exact absurd ((hsc.trans (hmem s hs)).trans_lt hc'.2) (lt_irrefl _)
  have h0 : P bad = 0 := (measureReal_eq_zero_iff).1 (le_antisymm hle measureReal_nonneg)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω hb s hs
  exact lt_of_not_ge fun hge => hω ⟨hb, s, hs, hge⟩

end Input2

end D4
