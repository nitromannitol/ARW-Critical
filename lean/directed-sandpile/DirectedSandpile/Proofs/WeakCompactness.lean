/-
Weak-* sequential compactness of uniformly bounded functions. A positive weight of finite integral
turns the measure into a finite one, the functions are vectors of a ball of its square integrable
functions, a subsequence converges weakly there, and the limit obeys the same bound. The
convergence passes to every integrable function by truncation.
-/
import Mathlib

open MeasureTheory Filter Topology

namespace LatticeProb

variable {α : Type*} [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α]

omit [MeasurableSpace.CountablyGenerated α] in
/-- Changing the integrable factor changes the pairing with a bounded function by little. -/
private lemma exists_subseq_tendsto_integral_mul_of_bounded_est (μ : Measure α) (u f f' : α → ℝ)
    (C : ℝ) (hu : AEStronglyMeasurable u μ) (hb : ∀ᵐ x ∂μ, |u x| ≤ C) (hf : Integrable f μ)
    (hf' : Integrable f' μ) :
    |(∫ x, u x * f x ∂μ) - ∫ x, u x * f' x ∂μ| ≤ C * ∫ x, ‖f x - f' x‖ ∂μ := by
  have hb' : ∀ᵐ x ∂μ, ‖u x‖ ≤ C := by simpa only [Real.norm_eq_abs] using hb
  rw [← integral_sub (hf.bdd_mul hu hb') (hf'.bdd_mul hu hb'), ← integral_const_mul,
    ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hf.sub hf').norm.const_mul C) ?_
  filter_upwards [hb'] with x hx
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- Functions bounded by `C` have a subsequence which converges against every integrable function
to a function bounded by `C`. -/
theorem exists_subseq_tendsto_integral_mul_of_bounded (μ : Measure α) [SigmaFinite μ]
    (g : ℕ → α → ℝ) (C : ℝ) (hC : 0 ≤ C) (hm : ∀ n, AEStronglyMeasurable (g n) μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, |g n x| ≤ C) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ h : α → ℝ, Measurable h ∧ (∀ x, |h x| ≤ C) ∧
      ∀ f : α → ℝ, Integrable f μ →
        Tendsto (fun j => ∫ x, g (k j) x * f x ∂μ) atTop (𝓝 (∫ x, h x * f x ∂μ)) := by
  obtain ⟨w, wpos, wmeas, wint⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ (ε := 1) one_ne_zero
  set ν : Measure α := μ.withDensity fun x => (w x : ENNReal) with hν
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity (lt_trans wint ENNReal.one_lt_top).ne
  have hνμ : ν ≪ μ := withDensity_absolutelyContinuous _ _
  have hμν : μ ≪ ν := withDensity_absolutelyContinuous' wmeas.coe_nnreal_ennreal.aemeasurable
    (Eventually.of_forall fun x => by simpa using (wpos x).ne')
  have hν1 : ν Set.univ ≤ 1 := by
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact wint.le
  have hgν : ∀ n, ∀ᵐ x ∂ν, ‖g n x‖ ≤ C := fun n =>
    Eventually.mono (hνμ.ae_le (hb n)) fun x hx => (Real.norm_eq_abs _).le.trans hx
  have hmem : ∀ n, MemLp (g n) 2 ν := fun n => MemLp.of_bound ((hm n).mono_ac hνμ) C (hgν n)
  set G : ℕ → Lp ℝ 2 ν := fun n => (hmem n).toLp (g n) with hGdef
  have h1 : (measureUnivNNReal ν : ℝ) ≤ 1 := by
    have h2 : measureUnivNNReal ν ≤ 1 := by
      rw [← ENNReal.coe_le_coe, coe_measureUnivNNReal]
      simpa using hν1
    exact_mod_cast h2
  have hG : ∀ n, ‖G n‖ ≤ C := by
    intro n
    have h3 : ∀ᵐ x ∂ν, ‖(G n) x‖ ≤ C := by
      filter_upwards [(hmem n).coeFn_toLp, hgν n] with x hx hx'
      rw [hGdef]
      simpa only [hx] using hx'
    exact (Lp.norm_le_of_ae_bound hC h3).trans
      (mul_le_of_le_one_left hC (Real.rpow_le_one (NNReal.coe_nonneg _) h1 (by positivity)))
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have hT : ∀ n, StrongDual.toWeakDual (innerSL ℝ (G n)) ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (Lp ℝ 2 ν)) C := fun n => by
    rw [Set.mem_preimage, mem_closedBall_zero_iff]
    exact (innerSL_apply_norm ℝ (G n)).le.trans (hG n)
  obtain ⟨Ψ, -, k, hk, hlim⟩ := WeakDual.isSeqCompact_closedBall ℝ (Lp ℝ 2 ν) 0 C hT
  set H : Lp ℝ 2 ν := (InnerProductSpace.toDual ℝ (Lp ℝ 2 ν)).symm (WeakDual.toStrongDual Ψ)
    with hH
  have hpair : ∀ (u : α → ℝ) (v : Lp ℝ 2 ν) (φ : α → ℝ) (hφ : MemLp φ 2 ν), v =ᵐ[ν] u →
      inner ℝ v (hφ.toLp φ) = ∫ x, u x * φ x ∂ν := by
    intro u v φ hφ hv
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hv, hφ.coeFn_toLp] with x hx hx'
    rw [hx, hx', RCLike.inner_apply, conj_trivial, mul_comm]
  have hweak : ∀ φ : α → ℝ, MemLp φ 2 ν →
      Tendsto (fun j => ∫ x, g (k j) x * φ x ∂ν) atTop (𝓝 (∫ x, H x * φ x ∂ν)) := by
    intro φ hφ
    have h2 := ((WeakDual.eval_continuous (hφ.toLp φ)).tendsto Ψ).comp hlim
    have h3 : Ψ (hφ.toLp φ) = ∫ x, H x * φ x ∂ν := by
      rw [← hpair H H φ hφ EventuallyEq.rfl, hH, InnerProductSpace.toDual_symm_apply]
      rfl
    rw [h3] at h2
    refine h2.congr fun j => ?_
    exact hpair (g (k j)) (G (k j)) φ hφ (hmem (k j)).coeFn_toLp
  have hint : Integrable (fun x => H x) ν := (Lp.memLp H).integrable one_le_two
  have key : ∀ s, MeasurableSet s → |∫ x in s, H x ∂ν| ≤ C * ν.real s := by
    intro s hs
    have hφ : MemLp (s.indicator fun _ => (1 : ℝ)) 2 ν := (memLp_const (1 : ℝ)).indicator hs
    have h2 : ∀ u : α → ℝ, ∫ x, u x * s.indicator (fun _ => (1 : ℝ)) x ∂ν
        = ∫ x in s, u x ∂ν := by
      intro u
      rw [← integral_indicator hs]
      congr 1
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
    have h3 := (hweak _ hφ).abs
    simp only [h2] at h3
    refine le_of_tendsto' h3 fun j => ?_
    have h4 := norm_integral_le_of_norm_le_const (μ := ν.restrict s)
      (ae_restrict_of_ae (hgν (k j)))
    rwa [Real.norm_eq_abs, measureReal_restrict_apply_univ] at h4
  have hup : (fun x => H x) ≤ᵐ[ν] fun _ => C :=
    ae_le_of_forall_setIntegral_le hint (integrable_const C) fun s hs _ => by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
      exact (le_abs_self _).trans (key s hs)
  have hlo : (fun _ => -C) ≤ᵐ[ν] fun x => H x :=
    ae_le_of_forall_setIntegral_le (integrable_const (-C)) hint fun s hs _ => by
      rw [setIntegral_const, smul_eq_mul, mul_neg, mul_comm]
      exact (abs_le.1 (key s hs)).1
  set h : α → ℝ := fun x => max (-C) (min C (H x)) with hh
  have hhm : Measurable h :=
    measurable_const.max (measurable_const.min (Lp.stronglyMeasurable H).measurable)
  have hhb : ∀ x, |h x| ≤ C := fun x =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hhH : ∀ᵐ x ∂ν, H x = h x := by
    filter_upwards [hup, hlo] with x h2 h3
    simp only [hh, min_eq_right h2, max_eq_right h3]
  have hweak' : ∀ φ : α → ℝ, MemLp φ 2 ν →
      Tendsto (fun j => ∫ x, g (k j) x * φ x ∂ν) atTop (𝓝 (∫ x, h x * φ x ∂ν)) := by
    intro φ hφ
    have h2 : ∫ x, H x * φ x ∂ν = ∫ x, h x * φ x ∂ν :=
      integral_congr_ae (hhH.mono fun x hx => by simp only [hx])
    exact h2 ▸ hweak φ hφ
  have main : ∀ f : α → ℝ, Measurable f → Integrable f μ →
      Tendsto (fun j => ∫ x, g (k j) x * f x ∂μ) atTop (𝓝 (∫ x, h x * f x ∂μ)) := by
    intro f hfm hf
    set A : ℕ → Set α := fun m => {x | |f x| ≤ m * (w x : ℝ)} with hA
    have hAm : ∀ m, MeasurableSet (A m) := fun m =>
      measurableSet_le hfm.abs (measurable_const.mul wmeas.coe_nnreal_real)
    set F : ℕ → α → ℝ := fun m => (A m).indicator f with hF
    have hFm : ∀ m, Measurable (F m) := fun m => hfm.indicator (hAm m)
    have hFi : ∀ m, Integrable (F m) μ := fun m => hf.indicator (hAm m)
    have hL1 : Tendsto (fun m => ∫ x, ‖f x - F m x‖ ∂μ) atTop (𝓝 0) := by
      have h2 : Tendsto (fun m => ∫ x, ‖f x - F m x‖ ∂μ) atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
        refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
          (fun m => (hf.sub (hFi m)).norm.aestronglyMeasurable) hf.norm (fun m => ?_) ?_
        · refine Eventually.of_forall fun x => ?_
          rw [norm_norm]
          by_cases hx : x ∈ A m <;> simp [hF, hx]
        · refine Eventually.of_forall fun x => ?_
          have hw : (0 : ℝ) < w x := by exact_mod_cast wpos x
          obtain ⟨N, hN⟩ := exists_nat_ge (|f x| / (w x : ℝ))
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop N] with m hNm
          have hx : x ∈ A m := by
            have h3 : |f x| / (w x : ℝ) ≤ m := hN.trans (by exact_mod_cast hNm)
            exact (div_le_iff₀ hw).1 h3
          simp [hF, hx]
      simpa only [integral_zero] using h2
    have hmid : ∀ m, Tendsto (fun j => ∫ x, g (k j) x * F m x ∂μ) atTop
        (𝓝 (∫ x, h x * F m x ∂μ)) := by
      intro m
      set φ : α → ℝ := fun x => F m x / (w x : ℝ) with hφdef
      have hφ : MemLp φ 2 ν := by
        refine MemLp.of_bound ((hFm m).div wmeas.coe_nnreal_real).aestronglyMeasurable (m : ℝ)
          (Eventually.of_forall fun x => ?_)
        have hw : (0 : ℝ) < w x := by exact_mod_cast wpos x
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hw, div_le_iff₀ hw]
        by_cases hx : x ∈ A m
        · simp only [hF, Set.indicator_of_mem hx]
          exact hx
        · simp only [hF, Set.indicator_of_notMem hx, abs_zero]
          positivity
      have h2 : ∀ u : α → ℝ, ∫ x, u x * φ x ∂ν = ∫ x, u x * F m x ∂μ := by
        intro u
        rw [hν, integral_withDensity_eq_integral_smul wmeas]
        congr 1
        funext x
        have hw : (w x : ℝ) ≠ 0 := by exact_mod_cast (wpos x).ne'
        simp only [hφdef, NNReal.smul_def, smul_eq_mul]
        field_simp
      have h3 := hweak' φ hφ
      simpa only [h2] using h3
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h2 : Tendsto (fun m => C * ∫ x, ‖f x - F m x‖ ∂μ) atTop (𝓝 0) := by
      simpa only [mul_zero] using hL1.const_mul C
    obtain ⟨m, hm'⟩ := (h2.eventually_lt_const (show (0 : ℝ) < ε / 3 by positivity)).exists
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hmid m) (ε / 3) (by positivity)
    refine ⟨N, fun j hj => ?_⟩
    have h3 := exists_subseq_tendsto_integral_mul_of_bounded_est μ (g (k j)) f (F m) C (hm (k j))
      (hb (k j)) hf (hFi m)
    have h4 := exists_subseq_tendsto_integral_mul_of_bounded_est μ h f (F m) C
      hhm.aestronglyMeasurable (Eventually.of_forall hhb) hf (hFi m)
    have h5 := hN j hj
    rw [Real.dist_eq, abs_lt] at h5 ⊢
    rw [abs_le] at h3 h4
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  refine ⟨k, hk, h, hhm, hhb, fun f hf => ?_⟩
  have h2 := main (hf.1.mk f) hf.1.stronglyMeasurable_mk.measurable (hf.congr hf.1.ae_eq_mk)
  have h3 : ∀ u : α → ℝ, ∫ x, u x * hf.1.mk f x ∂μ = ∫ x, u x * f x ∂μ := fun u =>
    integral_congr_ae (hf.1.ae_eq_mk.mono fun x hx => by simp only [← hx])
  simpa only [h3] using h2

/-- The same for functions with values in an interval. -/
theorem exists_subseq_tendsto_integral_mul_of_mem_Icc (μ : Measure α) [SigmaFinite μ]
    (g : ℕ → α → ℝ) (a b : ℝ) (hab : a ≤ b) (hm : ∀ n, AEStronglyMeasurable (g n) μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, g n x ∈ Set.Icc a b) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ h : α → ℝ, Measurable h ∧ (∀ x, h x ∈ Set.Icc a b) ∧
      ∀ f : α → ℝ, Integrable f μ →
        Tendsto (fun j => ∫ x, g (k j) x * f x ∂μ) atTop (𝓝 (∫ x, h x * f x ∂μ)) := by
  set c : ℝ := (a + b) / 2 with hc
  set r : ℝ := (b - a) / 2 with hr
  have hgr : ∀ n, ∀ᵐ x ∂μ, |g n x - c| ≤ r := fun n => (hb n).mono fun x hx =>
    abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hgm : ∀ n, AEStronglyMeasurable (fun x => g n x - c) μ := fun n =>
    (hm n).sub aestronglyMeasurable_const
  obtain ⟨k, hk, h, hhm, hhb, hh⟩ := exists_subseq_tendsto_integral_mul_of_bounded μ
    (fun n x => g n x - c) r (by linarith) hgm hgr
  refine ⟨k, hk, fun x => h x + c, hhm.add_const c, fun x => ?_, fun f hf => ?_⟩
  · have hx := abs_le.1 (hhb x)
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsplit : ∀ u : α → ℝ, AEStronglyMeasurable u μ → (∀ᵐ x ∂μ, ‖u x‖ ≤ r) →
      ∫ x, (u x + c) * f x ∂μ = (∫ x, u x * f x ∂μ) + c * ∫ x, f x ∂μ := by
    intro u hu hub
    simp only [add_mul]
    rw [integral_add (hf.bdd_mul hu hub) (hf.const_mul c), integral_const_mul]
  have h1 := (hh f hf).add_const (c * ∫ x, f x ∂μ)
  rw [← hsplit h hhm.aestronglyMeasurable (Eventually.of_forall hhb)] at h1
  refine h1.congr fun j => ?_
  rw [← hsplit (fun x => g (k j) x - c) (hgm (k j)) (hgr (k j))]
  simp only [sub_add_cancel]

end LatticeProb
