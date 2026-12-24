-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
The scenery law and the odometer identity behind eq:stopping (l.257-287), under public
names so that they can be used at several times: `(P - I) Y_N` is an independent
Gaussian field of variance `ν_*²` at every site, and `S_j Y - Y` is the odometer of
that field.
-/
import D4.Proofs.Shared.SvalRec
import D4.Proofs.S02_range
import D4.Pieces.Walk
import Sandpile.Support.SceneryBridge
import Sandpile.External.BPSHProved

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### The optimal stopping value with a payoff at the stopping time -/

private lemma S15Scenery_scale (ζ : Z4 → ℝ) (c : ℝ) (hc : 0 ≤ c) (j : ℕ) :
    Sandpile.odometerOf (fun z => c * ζ z) j = fun x => c * Sandpile.odometerOf ζ j x := by
  induction j with
  | zero => funext x; simp [Sandpile.odometerOf]
  | succ n ih =>
      funext x
      have e : Sandpile.avg (fun y => c * Sandpile.odometerOf ζ n y) x
          = c * Sandpile.avg (Sandpile.odometerOf ζ n) x := by
        unfold Sandpile.avg LatticeProb.walkOp LatticeProb.nbrSum
        rw [← mul_div_assoc, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      show max 0 (c * ζ x + Sandpile.avg (Sandpile.odometerOf (fun z => c * ζ z) n) x)
        = c * max 0 (ζ x + Sandpile.avg (Sandpile.odometerOf ζ n) x)
      rw [ih, e, ← mul_add, mul_max_of_nonneg _ _ hc, mul_zero]

private lemma S15Scenery_meas (j : ℕ) :
    Measurable fun (ζ : Z4 → ℝ) (x : Z4) => Sandpile.odometerOf ζ j x := by
  refine measurable_pi_iff.mpr ?_
  induction j with
  | zero => intro x; exact measurable_const
  | succ n ih =>
      intro x
      show Measurable fun ζ : Z4 → ℝ =>
        max 0 (ζ x + Sandpile.avg (Sandpile.odometerOf ζ n) x)
      unfold Sandpile.avg LatticeProb.walkOp LatticeProb.nbrSum
      exact measurable_const.max ((measurable_pi_apply x).add
        ((Finset.measurable_sum _ fun i _ => (ih _).add (ih _)).div_const _))

/-! ### The coefficients of `P - I` -/

private def S15Scenery_step : Option (Fin 4 × Bool) → Z4
  | none => 0
  | some (i, true) => LatticeProb.unit i
  | some (i, false) => -LatticeProb.unit i

private noncomputable def S15Scenery_coef : Option (Fin 4 × Bool) → ℝ
  | none => -1
  | some _ => 1 / 8

private lemma S15Scenery_apply (u : Z4 → ℝ) (x : Z4) :
    ∑ k, S15Scenery_coef k * u (x + S15Scenery_step k)
      = LatticeProb.walkOp u x - u x := by
  unfold LatticeProb.walkOp LatticeProb.nbrSum
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, S15Scenery_coef, S15Scenery_step, add_zero,
    ← sub_eq_add_neg, ← Finset.mul_sum]
  push_cast
  ring

private lemma S15Scenery_sum_coef : ∑ k, S15Scenery_coef k = 0 := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp [S15Scenery_coef]
  norm_num

/-- The symbol of `(P - I)` applied on both sides is `(1 - λ)²`. -/
private lemma S15Scenery_symbol (d : Z4) (ξ : E4) :
    ∑ k, ∑ l, S15Scenery_coef k * S15Scenery_coef l
        * Real.cos (inner ℝ (toE (d + S15Scenery_step k - S15Scenery_step l)) ξ)
      = Real.cos (inner ℝ (toE d) ξ) * (1 - lam ξ) ^ 2 := by
  set e : Option (Fin 4 × Bool) → ℂ := fun k =>
    Complex.exp ((inner ℝ (toE (S15Scenery_step k)) ξ : ℝ) * Complex.I) with he
  set e' : Option (Fin 4 × Bool) → ℂ := fun k =>
    Complex.exp (-(inner ℝ (toE (S15Scenery_step k)) ξ : ℝ) * Complex.I) with he'
  have hsplit : ∀ k l,
      Real.cos (inner ℝ (toE (d + S15Scenery_step k - S15Scenery_step l)) ξ)
        = (Complex.exp ((inner ℝ (toE d) ξ : ℝ) * Complex.I) * e k * e' l).re := by
    intro k l
    have h1 : inner ℝ (toE (d + S15Scenery_step k - S15Scenery_step l)) ξ
        = inner ℝ (toE d) ξ + inner ℝ (toE (S15Scenery_step k)) ξ
          - inner ℝ (toE (S15Scenery_step l)) ξ := by
      have h2 : toE (d + S15Scenery_step k - S15Scenery_step l)
          = toE d + toE (S15Scenery_step k) - toE (S15Scenery_step l) := by
        ext i
        simp [toE]
      rw [h2, inner_sub_left, inner_add_left]
    simp only [he, he']
    rw [h1, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_ofReal_mul_I_re]
    congr 2
    push_cast
    ring
  have hstep : ∀ (i : Fin 4),
      inner ℝ (toE (LatticeProb.unit i)) ξ = ξ i ∧
      inner ℝ (toE (-LatticeProb.unit i)) ξ = -ξ i := by
    intro i
    have h1 : toE (LatticeProb.unit i) = EuclideanSpace.single i (1 : ℝ) := by
      ext j
      rcases eq_or_ne j i with rfl | hj
      · simp [toE, LatticeProb.unit]
      · simp [toE, LatticeProb.unit, hj]
    have h2 : toE (-LatticeProb.unit i) = -toE (LatticeProb.unit i) := by
      ext j
      simp [toE]
    refine ⟨?_, ?_⟩
    · rw [h1, EuclideanSpace.inner_single_left]
      simp
    · rw [h2, inner_neg_left, h1, EuclideanSpace.inner_single_left]
      simp
  have h0 : inner ℝ (toE (0 : Z4)) ξ = 0 := by
    have : toE (0 : Z4) = 0 := by ext j; simp [toE]
    rw [this, inner_zero_left]
  have htot : ∀ s : ℂ, (s = 1 ∨ s = -1) →
      ∑ k, (S15Scenery_coef k : ℂ)
        * Complex.exp (s * (inner ℝ (toE (S15Scenery_step k)) ξ : ℝ) * Complex.I)
      = (lam ξ : ℂ) - 1 := by
    intro s hs
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    have h3 : ∀ i : Fin 4, ∑ b : Bool, (S15Scenery_coef (some (i, b)) : ℂ)
          * Complex.exp (s * (inner ℝ (toE (S15Scenery_step (some (i, b)))) ξ : ℝ)
              * Complex.I)
        = (Real.cos (ξ i) : ℂ) / 4 := by
      intro i
      simp only [Fintype.sum_bool, S15Scenery_coef, S15Scenery_step]
      rw [(hstep i).1, (hstep i).2, Complex.ofReal_cos, Complex.cos]
      rcases hs with rfl | rfl
      · push_cast
        ring_nf
      · push_cast
        ring_nf
    rw [Finset.sum_congr rfl fun i _ => h3 i]
    simp only [S15Scenery_coef, S15Scenery_step, h0]
    unfold lam
    push_cast
    rw [← Finset.sum_div]
    simp
    ring
  have h1 : ∑ k, (S15Scenery_coef k : ℂ) * e k = (lam ξ : ℂ) - 1 := by
    have := htot 1 (Or.inl rfl)
    simpa only [one_mul, he] using this
  have h2 : ∑ l, (S15Scenery_coef l : ℂ) * e' l = (lam ξ : ℂ) - 1 := by
    have := htot (-1) (Or.inr rfl)
    simpa only [neg_one_mul, he'] using this
  have hmain : ∑ k, ∑ l, ((S15Scenery_coef k * S15Scenery_coef l : ℝ) : ℂ)
        * (Complex.exp ((inner ℝ (toE d) ξ : ℝ) * Complex.I) * e k * e' l)
      = Complex.exp ((inner ℝ (toE d) ξ : ℝ) * Complex.I) * (((1 - lam ξ) ^ 2 : ℝ) : ℂ) := by
    have h3 : (((1 - lam ξ) ^ 2 : ℝ) : ℂ)
        = (∑ k, (S15Scenery_coef k : ℂ) * e k)
          * (∑ l, (S15Scenery_coef l : ℂ) * e' l) := by
      rw [h1, h2]
      push_cast
      ring
    rw [h3, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    push_cast
    ring
  have h4 := congrArg Complex.re hmain
  rw [Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, Complex.re_sum] at h4
  rw [← h4]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.re_ofReal_mul, hsplit]

/-! ### The covariance of `(P - I) Y_N` -/

private lemma S15Scenery_Khat_meas (χ : 𝓢(ℝ, ℝ)) :
    Measurable fun p : ℝ × E4 => Khat χ p.1 p.2 := by
  have hth : Measurable theta := by
    unfold theta
    exact Real.continuous_arccos.measurable.comp S02_range_lam_cont.measurable
  have hχ : Measurable χ := χ.continuous.measurable
  unfold Khat
  refine Measurable.mul (by fun_prop) (Measurable.tsum fun j => ?_)
  exact hχ.comp (measurable_fst.mul ((hth.comp measurable_snd).add_const _))

private lemma S15Scenery_Khat_nonneg {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ) (t : ℝ) (ξ : E4) :
    0 ≤ Khat χ t ξ := by
  have hm : ∀ k, 0 ≤ moment χ k := fun k =>
    setIntegral_nonneg measurableSet_Ioi fun s (hs : 0 < s) =>
      mul_nonneg (pow_nonneg hs.le _) (hχ.nonneg s)
  unfold Khat
  refine mul_nonneg (mul_nonneg (by positivity) (add_nonneg ?_ ?_))
    (tsum_nonneg fun j => hχ.nonneg _)
  · exact div_nonneg (by positivity) (hm 4)
  · exact div_nonneg (sq_nonneg t) (mul_nonneg (by norm_num) (hm 2))

private lemma S15Scenery_Klat_meas (χ : 𝓢(ℝ, ℝ)) (v : Z4) :
    Measurable fun t => Klat χ t v := by
  unfold Klat
  refine Measurable.const_mul ?_ _
  have h : Measurable (Function.uncurry fun (t : ℝ) (ξ : E4) =>
      Real.cos (inner ℝ (toE v) ξ) * Khat χ t ξ) := by
    refine Measurable.mul ?_ (S15Scenery_Khat_meas χ)
    have : Continuous fun ξ : E4 => Real.cos (inner ℝ (toE v) ξ) := by fun_prop
    exact this.measurable.comp measurable_snd
  exact (h.stronglyMeasurable.integral_prod_right
    (ν := volume.restrict torusBox)).measurable

/-- The combination of the kernels with both sides differenced integrates to the white noise. -/
private lemma S15Scenery_white (h5 : S05_decomp) {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ)
    (d : Z4) :
    IntegrableOn (fun t => (∑ k, ∑ l, S15Scenery_coef k * S15Scenery_coef l
        * Klat χ t (d + S15Scenery_step k - S15Scenery_step l)) / t) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi 0, (∑ k, ∑ l, S15Scenery_coef k * S15Scenery_coef l
        * Klat χ t (d + S15Scenery_step k - S15Scenery_step l)) / t
      = if d = 0 then nuStar ^ 2 else 0 := by
  set G : ℝ → ℝ := fun t => ∑ k, ∑ l, S15Scenery_coef k * S15Scenery_coef l
    * Klat χ t (d + S15Scenery_step k - S15Scenery_step l) with hG
  set F : ℝ → E4 → ℝ := fun t ξ =>
    Real.cos (inner ℝ (toE d) ξ) * (1 - lam ξ) ^ 2 * (Khat χ t ξ / t) with hF
  set μ : Measure ℝ := volume.restrict (Set.Ioi 0) with hμ
  set ν : Measure E4 := volume.restrict torusBox with hν
  have hbox : MeasurableSet torusBox := S02_range_compact.measurableSet
  have hcont : ∀ t : ℝ, 0 < t → ContinuousOn (Khat χ t) torusBox := by
    intro t ht
    obtain ⟨B, _, hB⟩ := S02_range_poly hχ
    obtain ⟨p, _, he⟩ := hB t ht
    have : Khat χ t = fun ξ => p.eval (lam ξ) := funext he
    rw [this]
    exact (p.continuous.comp S02_range_lam_cont).continuousOn
  -- the fibre over `t`
  have hGF : ∀ t : ℝ, 0 < t → G t / t = ((2 * Real.pi) ^ 4)⁻¹ * ∫ ξ, F t ξ ∂ν := by
    intro t ht
    have hint : ∀ v : Z4, Integrable (fun ξ => Real.cos (inner ℝ (toE v) ξ) * Khat χ t ξ) ν := by
      intro v
      refine ContinuousOn.integrableOn_compact S02_range_compact (ContinuousOn.mul ?_ (hcont t ht))
      exact Continuous.continuousOn (by fun_prop)
    have h1 : G t = ((2 * Real.pi) ^ 4)⁻¹ * ∫ ξ, ∑ k, ∑ l,
        S15Scenery_coef k * S15Scenery_coef l
          * (Real.cos (inner ℝ (toE (d + S15Scenery_step k
              - S15Scenery_step l)) ξ) * Khat χ t ξ) ∂ν := by
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (hint _).const_mul _,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun l _ => (hint _).const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [integral_const_mul]
      unfold Klat
      ring
    rw [h1, mul_div_assoc, ← integral_div]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    have h2 : ∑ k, ∑ l, S15Scenery_coef k * S15Scenery_coef l
          * (Real.cos (inner ℝ (toE (d + S15Scenery_step k
              - S15Scenery_step l)) ξ) * Khat χ t ξ)
        = Real.cos (inner ℝ (toE d) ξ) * (1 - lam ξ) ^ 2 * Khat χ t ξ := by
      rw [← S15Scenery_symbol d ξ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp only [hF, h2]
    ring
  -- the fibre over `ξ`
  have hne : ∀ᵐ ξ ∂ν, ξ ∈ torusBox ∧ ξ ≠ 0 := by
    have : ∀ᵐ ξ : E4, ξ ≠ 0 := by
      rw [ae_iff]
      simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
      exact measure_singleton 0
    exact (ae_restrict_mem hbox).and (ae_restrict_of_ae this)
  have hlam : ∀ ξ : E4, ξ ∈ torusBox → ξ ≠ 0 → 1 - lam ξ ≠ 0 := by
    intro ξ hξ hξ0 h
    refine hξ0 (PiLp.ext fun i => ?_)
    have hsum : ∑ j : Fin 4, (1 - Real.cos (ξ j)) = 0 := by
      have : lam ξ = 1 := by linarith
      unfold lam at this
      rw [Finset.sum_sub_distrib]
      simp
      linarith
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      fun j _ => sub_nonneg.mpr (Real.cos_le_one (ξ j))).mp hsum i (Finset.mem_univ i)
    have h2 := hξ i
    have h3 : -(2 * Real.pi) < ξ i := by linarith [h2.1, Real.pi_pos]
    have h4 : ξ i < 2 * Real.pi := by linarith [h2.2, Real.pi_pos]
    exact (Real.cos_eq_one_iff_of_lt_of_lt h3 h4).mp (by linarith)
  have hfib : ∀ ξ : E4, ξ ∈ torusBox → ξ ≠ 0 →
      Integrable (fun t => F t ξ) μ ∧
      ∫ t, F t ξ ∂μ = Real.cos (inner ℝ (toE d) ξ) * nuStar ^ 2 ∧
      ∫ t, ‖F t ξ‖ ∂μ ≤ nuStar ^ 2 := by
    intro ξ hξ hξ0
    obtain ⟨hi, he⟩ := h5 χ hχ ξ hξ hξ0
    have h1 := hlam ξ hξ hξ0
    have hval : ∫ t, F t ξ ∂μ = Real.cos (inner ℝ (toE d) ξ) * nuStar ^ 2 := by
      simp only [hF, hμ]
      rw [integral_const_mul, he]
      field_simp
    refine ⟨Integrable.const_mul hi _, hval, ?_⟩
    have h2 : ∫ t, ‖F t ξ‖ ∂μ
        = |Real.cos (inner ℝ (toE d) ξ)| * (1 - lam ξ) ^ 2 * ∫ t, Khat χ t ξ / t ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
      have h3 : 0 ≤ Khat χ t ξ / t :=
        div_nonneg (S15Scenery_Khat_nonneg hχ t ξ) (le_of_lt ht)
      simp only [hF, Real.norm_eq_abs]
      rw [abs_mul, abs_mul, abs_of_nonneg h3, abs_of_nonneg (sq_nonneg (1 - lam ξ))]
    rw [h2, hμ, he, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 h1)]
    exact mul_le_of_le_one_left (sq_nonneg _) (Real.abs_cos_le_one _)
  have hFm : Measurable (Function.uncurry F) := by
    have h1 : Measurable fun p : ℝ × E4 => Real.cos (inner ℝ (toE d) p.2) * (1 - lam p.2) ^ 2 := by
      have : Continuous fun ξ : E4 => Real.cos (inner ℝ (toE d) ξ) * (1 - lam ξ) ^ 2 := by
        have := S02_range_lam_cont
        fun_prop
      exact this.measurable.comp measurable_snd
    exact h1.mul ((S15Scenery_Khat_meas χ).div measurable_fst)
  have : IsFiniteMeasure ν := ⟨by
    rw [hν, Measure.restrict_apply_univ]
    exact S02_range_compact.measure_lt_top⟩
  have hFint : Integrable (Function.uncurry F) (μ.prod ν) := by
    rw [integrable_prod_iff' hFm.aestronglyMeasurable]
    refine ⟨hne.mono fun ξ h => (hfib ξ h.1 h.2).1, ?_⟩
    refine Integrable.mono' (integrable_const (nuStar ^ 2))
      hFm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable (hne.mono fun ξ h => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun t => norm_nonneg _)]
    exact (hfib ξ h.1 h.2).2.2
  have hae : (fun t => G t / t) =ᵐ[μ] fun t => ((2 * Real.pi) ^ 4)⁻¹ * ∫ ξ, F t ξ ∂ν :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hGF t ht
  refine ⟨(hFint.integral_prod_left.const_mul _).congr hae.symm, ?_⟩
  show ∫ t, G t / t ∂μ = _
  rw [integral_congr_ae hae, integral_const_mul, integral_integral_swap hFint]
  have h1 : ∫ ξ, ∫ t, F t ξ ∂μ ∂ν = ∫ ξ, Real.cos (inner ℝ (toE d) ξ) * nuStar ^ 2 ∂ν :=
    integral_congr_ae (hne.mono fun ξ h => (hfib ξ h.1 h.2).2.1)
  rw [h1, integral_mul_const, hν, S02_range_box]
  split_ifs
  · have : (2 * Real.pi) ^ 4 ≠ 0 := pow_ne_zero 4 (by positivity)
    rw [← mul_assoc, inv_mul_cancel₀ this, one_mul]
  · rw [zero_mul, mul_zero]

/-- The field `ν / ν_* (P - I) Y_N` has independent centred Gaussian values of variance
`ν²`. -/
theorem S15Scenery_law (h3 : S03_origin) (h5 : S05_decomp) (h6 : S06_scalebounds)
    (h8 : S08_variance) {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ) {N : ℝ} (hN : 1 ≤ N)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : ℝ → Z4 → Ω → ℝ} {Fl : Z4 → Ω → ℝ} (hin : IsLatticeInput χ N P h Fl)
    {ν : ℝ} (hν : 0 < ν) :
    Measurable (fun ω x => ν / nuStar *
        (LatticeProb.walkOp (YN χ N h Fl ω) x - YN χ N h Fl ω x)) ∧
    P.map (fun ω x => ν / nuStar *
        (LatticeProb.walkOp (YN χ N h Fl ω) x - YN χ N h Fl ω x))
      = LatticeProb.iidLaw 4 (gaussianReal 0 (ν ^ 2).toNNReal) := by
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨_, hmono, hV0, _, hVint, _, _⟩ := h8 χ hχ
  have hn0 : 0 ≤ Vsc χ N := by
    have := hmono.monotoneOn (Set.self_mem_Ici) (Set.mem_Ici.mpr hN0.le) hN0.le
    rwa [hV0] at this
  have htau : tau χ 0 = 0 := by
    refine le_antisymm (csInf_le ⟨0, fun t ht => ht.1⟩ ⟨le_rfl, hV0.ge⟩) ?_
    exact le_csInf ⟨0, le_rfl, hV0.ge⟩ fun t ht => ht.1
  set s : Option (Fin 4 × Bool) → Z4 := S15Scenery_step with hs
  set a : Option (Fin 4 × Bool) → ℝ := S15Scenery_coef with ha
  set Y : Z4 → Ω → ℝ := fun z ω => h (Vsc χ N) z ω + Fl z ω with hY
  set W : Z4 → Ω → ℝ := fun x ω => ∑ k, a k * Y (x + s k) ω with hW
  have hmY : ∀ z, Measurable (Y z) := fun z => (hin.measurable_h _ z).add (hin.measurable_F z)
  have hmW : ∀ x, Measurable (W x) := fun x =>
    Finset.measurable_sum _ fun k _ => (hmY _).const_mul _
  -- moments
  have hLh : ∀ z, MemLp (h (Vsc χ N) z) 2 P := fun z =>
    (hin.gaussian.hasGaussianLaw_eval (Sum.inl (Vsc χ N, z))).memLp_two
  have hLF : ∀ z, MemLp (Fl z) 2 P := fun z =>
    (hin.gaussian.hasGaussianLaw_eval (Sum.inr z)).memLp_two
  have hLY : ∀ z, MemLp (Y z) 2 P := fun z => (hLh z).add (hLF z)
  have hLW : ∀ x, MemLp (W x) 2 P := fun x =>
    memLp_finsetSum _ fun k _ => (hLY _).const_mul _
  have hW0 : ∀ x, ∫ ω, W x ω ∂P = 0 := by
    intro x
    simp only [hW]
    rw [integral_finsetSum _ fun k _ => ((hLY _).integrable one_le_two).const_mul _]
    refine Finset.sum_eq_zero fun k _ => ?_
    have : ∫ ω, Y (x + s k) ω ∂P = 0 := by
      simp only [hY]
      rw [integral_add ((hLh _).integrable one_le_two) ((hLF _).integrable one_le_two),
        hin.centred_h, hin.centred_F, add_zero]
    rw [integral_const_mul, this, mul_zero]
  have hYY : ∀ z w, ∫ ω, Y z ω * Y w ω ∂P
      = (∫ t in Set.Ioc 0 N, Klat χ t (z - w) / t)
        + ∫ t in Set.Ioi N,
            (Klat χ t (z - w) - Klat χ t z - Klat χ t w + Klat χ t 0) / t := by
    intro z w
    have i1 := (hLh z).integrable_mul (hLh w)
    have i2 := (hLh z).integrable_mul (hLF w)
    have i3 := (hLF z).integrable_mul (hLh w)
    have i4 := (hLF z).integrable_mul (hLF w)
    have e : (fun ω => Y z ω * Y w ω) = fun ω =>
        ((h (Vsc χ N) z * h (Vsc χ N) w) ω + (h (Vsc χ N) z * Fl w) ω)
          + ((Fl z * h (Vsc χ N) w) ω + (Fl z * Fl w) ω) := by
      funext ω
      simp only [hY, Pi.mul_apply]
      ring
    rw [e, integral_add (i1.fun_add i2) (i3.fun_add i4), integral_add i1 i2, integral_add i3 i4]
    have hv : Vsc χ N ∈ Set.Icc 0 (Vsc χ N) := ⟨hn0, le_rfl⟩
    have c1 : ∫ ω, (h (Vsc χ N) z * h (Vsc χ N) w) ω ∂P
        = covH χ N (Vsc χ N) (Vsc χ N) z w := hin.cov_h _ hv _ hv z w
    have c2 : ∫ ω, (h (Vsc χ N) z * Fl w) ω ∂P = 0 := hin.cov_hF _ z w
    have c3 : ∫ ω, (Fl z * h (Vsc χ N) w) ω ∂P = 0 := by
      have : (fun ω => (Fl z * h (Vsc χ N) w) ω) = fun ω => h (Vsc χ N) w ω * Fl z ω := by
        funext ω
        exact mul_comm _ _
      rw [this]
      exact hin.cov_hF _ w z
    have c4 : ∫ ω, (Fl z * Fl w) ω ∂P = covF χ N z w := hin.cov_F z w
    have c5 : covH χ N (Vsc χ N) (Vsc χ N) z w = ∫ t in Set.Ioc 0 N, Klat χ t (z - w) / t := by
      unfold covH
      rw [min_self, sub_self, htau]
    rw [c1, c2, c3, c4, c5]
    unfold covF
    ring
  -- integrability near zero and at infinity
  have hI0 : ∀ v : Z4, IntegrableOn (fun t => Klat χ t v / t) (Set.Ioc 0 N) := by
    intro v
    refine Integrable.mono' (hVint N hN0)
      ((S15Scenery_Klat_meas χ v).div measurable_id).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht.1]
    exact div_le_div_of_nonneg_right (((h3 χ hχ).1 t ht.1).2 v) ht.1.le
  have hIinf : ∀ z w : Z4, IntegrableOn (fun t =>
      (Klat χ t (z - w) - Klat χ t z - Klat χ t w + Klat χ t 0) / t) (Set.Ioi N) := by
    intro z w
    obtain ⟨C, hC⟩ := h6 χ hχ
    set D : ℝ := |C| * (‖toE (z - w)‖ ^ 2 + ‖toE z‖ ^ 2 + ‖toE w‖ ^ 2) with hD
    have hi : IntegrableOn (fun t : ℝ => D * t ^ (-3 : ℝ)) (Set.Ioi N) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hN0).const_mul D
    have hm : Measurable fun t =>
        (Klat χ t (z - w) - Klat χ t z - Klat χ t w + Klat χ t 0) / t :=
      ((((S15Scenery_Klat_meas χ _).sub (S15Scenery_Klat_meas χ _)).sub
        (S15Scenery_Klat_meas χ _)).add (S15Scenery_Klat_meas χ _)).div
        measurable_id
    refine Integrable.mono' hi hm.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : N < t) => ?_)
    have ht0 : 0 < t := hN0.trans ht
    have ht1 : 1 ≤ t := hN.trans ht.le
    have hb : ∀ v : Z4, 0 ≤ Klat χ t 0 - Klat χ t v ∧
        Klat χ t 0 - Klat χ t v ≤ |C| * (‖toE v‖ ^ 2 / t ^ 2) := by
      intro v
      have h1 := (hC t ht1).2 v
      refine ⟨h1.1, h1.2.trans ?_⟩
      refine (mul_le_mul_of_nonneg_right (le_abs_self C)
        (le_min zero_le_one (by positivity))).trans ?_
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg C)
    have h1 := hb (z - w)
    have h2 := hb z
    have h4 := hb w
    have h5' : |Klat χ t (z - w) - Klat χ t z - Klat χ t w + Klat χ t 0| ≤ D / t ^ 2 := by
      have e : D / t ^ 2 = |C| * (‖toE (z - w)‖ ^ 2 / t ^ 2) + |C| * (‖toE z‖ ^ 2 / t ^ 2)
          + |C| * (‖toE w‖ ^ 2 / t ^ 2) := by
        rw [hD]
        ring
      rw [e, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h4.1, h4.2]
    have e : t ^ (-3 : ℝ) = (t ^ 3)⁻¹ := by
      rw [Real.rpow_neg ht0.le]
      norm_cast
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0, e]
    refine (div_le_div_of_nonneg_right h5' ht0.le).trans (le_of_eq ?_)
    field_simp
  -- the covariance
  have hcov : ∀ x y : Z4, ∫ ω, W x ω * W y ω ∂P = if x = y then nuStar ^ 2 else 0 := by
    intro x y
    set A : Option (Fin 4 × Bool) → Option (Fin 4 × Bool) → ℝ → ℝ := fun k l t =>
      a k * a l * (Klat χ t (x + s k - (y + s l)) / t) with hA
    set B : Option (Fin 4 × Bool) → Option (Fin 4 × Bool) → ℝ → ℝ := fun k l t =>
      a k * a l * ((Klat χ t (x + s k - (y + s l)) - Klat χ t (x + s k) - Klat χ t (y + s l)
        + Klat χ t 0) / t) with hB
    have hAi : ∀ k l, IntegrableOn (A k l) (Set.Ioc 0 N) := fun k l => (hI0 _).const_mul _
    have hBi : ∀ k l, IntegrableOn (B k l) (Set.Ioi N) := fun k l => (hIinf _ _).const_mul _
    have h1 : ∫ ω, W x ω * W y ω ∂P = ∑ k, ∑ l, a k * a l
        * ∫ ω, Y (x + s k) ω * Y (y + s l) ω ∂P := by
      have hi : ∀ k l, Integrable (fun ω => a k * a l * (Y (x + s k) ω * Y (y + s l) ω)) P :=
        fun k l => ((hLY _).integrable_mul (hLY _)).const_mul _
      have e : (fun ω => W x ω * W y ω) = fun ω => ∑ k, ∑ l,
          a k * a l * (Y (x + s k) ω * Y (y + s l) ω) := by
        funext ω
        simp only [hW]
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      rw [e, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi k l]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun l _ => hi k l]
      exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _
    have h2 : ∫ ω, W x ω * W y ω ∂P
        = (∫ t in Set.Ioc 0 N, ∑ k, ∑ l, A k l t) + ∫ t in Set.Ioi N, ∑ k, ∑ l, B k l t := by
      rw [h1, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hAi k l,
        integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hBi k l,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun l _ => hAi k l, integral_finsetSum _ fun l _ => hBi k l,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hYY, mul_add]
      simp only [hA, hB, integral_const_mul]
    set G : ℝ → ℝ := fun t =>
      (∑ k, ∑ l, a k * a l * Klat χ t (x - y + s k - s l)) / t with hG
    have hshift : ∀ k l, x + s k - (y + s l) = x - y + s k - s l := fun k l => by abel
    have hAG : ∀ t, ∑ k, ∑ l, A k l t = G t := by
      intro t
      simp only [hG, hA, hshift]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun l _ => by ring
    have hBG : ∀ t, ∑ k, ∑ l, B k l t = G t := by
      intro t
      have hz : ∀ f : Option (Fin 4 × Bool) → ℝ, ∑ k, ∑ l, a k * a l * f k = 0 := by
        intro f
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, ha, S15Scenery_sum_coef, mul_zero,
          zero_mul]
      have hz' : ∀ f : Option (Fin 4 × Bool) → ℝ, ∑ k, ∑ l, a k * a l * f l = 0 := by
        intro f
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul, ha, S15Scenery_sum_coef, zero_mul,
          zero_mul]
      have e : ∀ k l, B k l t = A k l t - a k * a l * (Klat χ t (x + s k) / t)
          - a k * a l * (Klat χ t (y + s l) / t) + a k * a l * (Klat χ t 0 / t) := by
        intro k l
        simp only [hA, hB]
        ring
      simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hAG, hz fun k => Klat χ t (x + s k) / t, hz' fun l => Klat χ t (y + s l) / t,
        hz fun _ => Klat χ t 0 / t]
      ring
    obtain ⟨hGi, hGv⟩ := S15Scenery_white h5 hχ (x - y)
    have hGi' : IntegrableOn G (Set.Ioi 0) := hGi
    rw [h2]
    simp_rw [hAG, hBG]
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hGi'.mono_set Set.Ioc_subset_Ioi_self) (hGi'.mono_set (Set.Ioi_subset_Ioi hN0.le)),
      Set.Ioc_union_Ioi_eq_Ioi hN0.le]
    refine hGv.trans ?_
    simp only [sub_eq_zero]
  -- `W` is white noise
  have hWg : IsGaussianProcess W P := by
    refine hin.gaussian.of_isGaussianProcess fun x => ?_
    classical
    set I : Finset (ℝ × Z4 ⊕ Z4) := (Finset.univ.image fun k => Sum.inl (Vsc χ N, x + s k))
      ∪ Finset.univ.image fun k => Sum.inr (x + s k) with hI
    have m1 : ∀ k, (Sum.inl (Vsc χ N, x + s k) : ℝ × Z4 ⊕ Z4) ∈ I := fun k =>
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    have m2 : ∀ k, (Sum.inr (x + s k) : ℝ × Z4 ⊕ Z4) ∈ I := fun k =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    refine ⟨I, ∑ k, a k • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) ⟨_, m1 k⟩
      + ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) ⟨_, m2 k⟩), fun ω => ?_⟩
    simp [hW, hY, Finset.restrict, mul_add]
  have hind : iIndepFun W P := by
    rw [iIndepFun_iff_finset]
    intro S
    refine HasGaussianLaw.iIndepFun_of_covariance_eq_zero (hWg.hasGaussianLaw S) fun i k hik => ?_
    have hne : (i : Z4) ≠ k := fun h => hik (Subtype.ext h)
    show cov[W i, W k; P] = 0
    rw [covariance_eq_sub (hLW _) (hLW _), hW0, zero_mul, sub_zero]
    simp only [Pi.mul_apply]
    rw [hcov, ite_eq_right hne]
  have hlaw : ∀ x, P.map (W x) = gaussianReal 0 (nuStar ^ 2).toNNReal := by
    intro x
    rw [(hWg.hasGaussianLaw_eval x).map_eq_gaussianReal, hW0,
      variance_of_integral_eq_zero (hmW x).aemeasurable (hW0 x)]
    have : ∫ ω, W x ω ^ 2 ∂P = nuStar ^ 2 :=
      (integral_congr_ae (Eventually.of_forall fun ω => sq (W x ω))).trans
        ((hcov x x).trans (ite_eq_left rfl))
    rw [this]
  -- scale
  have hstar : 0 < nuStar := by
    unfold nuStar
    positivity
  set c : ℝ := ν / nuStar with hc
  have hc0 : 0 ≤ c := (div_pos hν hstar).le
  set Z : Ω → Z4 → ℝ := fun ω x => c * W x ω with hZ
  have hmZ : Measurable Z := measurable_pi_iff.mpr fun x => (hmW x).const_mul c
  have hZlaw : P.map Z = LatticeProb.iidLaw 4 (gaussianReal 0 (ν ^ 2).toNNReal) := by
    have h1 : iIndepFun (fun x ω => c * W x ω) P :=
      hind.comp (fun _ y => c * y) fun _ => measurable_const_mul c
    have h2 := (iIndepFun_iff_map_fun_eq_infinitePi_map₀'
      (fun x => ((hmW x).const_mul c).aemeasurable)).1 h1
    refine h2.trans ?_
    unfold LatticeProb.iidLaw
    congr 1
    funext x
    have h3 : P.map (fun ω => c * W x ω) = (P.map (W x)).map (c * ·) :=
      (Measure.map_map (measurable_const_mul c) (hmW x)).symm
    rw [h3, hlaw, gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg ν), Real.coe_toNNReal _ (sq_nonneg nuStar)]
    show c ^ 2 * nuStar ^ 2 = ν ^ 2
    rw [hc]
    field_simp

  have e : (fun ω x => ν / nuStar * (LatticeProb.walkOp (YN χ N h Fl ω) x - YN χ N h Fl ω x))
      = Z := by
    funext ω x
    exact congrArg (c * ·) (S15Scenery_apply (YN χ N h Fl ω) x).symm
  rw [e]
  exact ⟨hmZ, hZlaw⟩

/-- `S_j Y - Y`, times `c`, is the odometer of the field `c (P - I) Y`. -/
theorem S15Scenery_odometerOf (Y : Z4 → ℝ) {c : ℝ} (hc : 0 ≤ c) (j : ℕ) (x : Z4) :
    Sandpile.odometerOf (fun z => c * (LatticeProb.walkOp Y z - Y z)) j x
      = c * (Sval Y j x - Y x) := by
  rw [congrFun (S15Scenery_scale (fun z => LatticeProb.walkOp Y z - Y z) c hc j) x,
    shared_sval_odometer Y j x, add_sub_cancel_left]

/-- The odometer of the masses is a measurable function of the scenery. -/
theorem S15Scenery_odometer_law (j k : ℕ) {ν : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → Z4 → ℝ} (hmZ : Measurable Z)
    (hZlaw : P.map Z = LatticeProb.iidLaw 4 (gaussianReal 0 (ν ^ 2).toNNReal)) :
    IdentDistrib
      (fun σ => ((fun x => Sandpile.odometer σ j x), (fun x => Sandpile.odometer σ k x)))
      (fun ω => (Sandpile.odometerOf (Z ω) j, Sandpile.odometerOf (Z ω) k))
      (massesLaw ν) P := by
  set Gm : (Z4 → ℝ) → (Z4 → ℝ) × (Z4 → ℝ) :=
    fun ζ => (Sandpile.odometerOf ζ j, Sandpile.odometerOf ζ k) with hGm
  have hGmm : Measurable Gm := (S15Scenery_meas j).prodMk (S15Scenery_meas k)
  have hsc : Measurable (Sandpile.scenery 4) := by
    refine measurable_pi_iff.mpr fun x => ?_
    unfold Sandpile.scenery
    exact ((measurable_pi_apply x).sub_const 1).div_const _
  have hL : (fun σ : Z4 → ℝ =>
        ((fun x => Sandpile.odometer σ j x), (fun x => Sandpile.odometer σ k x)))
      = Gm ∘ Sandpile.scenery 4 := by
    funext σ
    exact Prod.ext (Sandpile.odometer_eq_odometerOf σ j) (Sandpile.odometer_eq_odometerOf σ k)
  change IdentDistrib _ (Gm ∘ Z) (massesLaw ν) P
  rw [hL]
  refine ⟨(hGmm.comp hsc).aemeasurable, (hGmm.comp hmZ).aemeasurable, ?_⟩
  rw [← Measure.map_map hGmm hsc, ← Measure.map_map hGmm hmZ, hZlaw]
  unfold massesLaw
  rw [Sandpile.map_scenery_centeredMassLaw 4 _ (by norm_num)]

end D4
