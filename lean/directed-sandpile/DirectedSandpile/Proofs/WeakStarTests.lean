/-
Bounded functions on the half space which converge against every test function converge
weakly-*. A subsequence has a weak-* limit, which gives the limit against test functions, and the
test functions are dense in the integrable functions on the half space.
-/
import DirectedSandpile.Defs
import Mathlib
import DirectedSandpile.Proofs.WeakCompactness

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

/-- The test functions are dense in the integrable functions on the half space. -/
private lemma weakStar_of_tests_dense (f : ℝ × Rd d → ℝ) (hf : IntegrableOn f (Half d))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ φ : ℝ × Rd d → ℝ, IsTest φ ∧ ∫ z in Half d, ‖f z - φ z‖ ≤ ε := by
  have hHalf : MeasurableSet (Half d) := (isOpen_lt continuous_const continuous_fst).measurableSet
  set F : ℝ × Rd d → ℝ := (Half d).indicator f with hF
  have hFi : Integrable F := hf.integrable_indicator hHalf
  set A : ℕ → Set (ℝ × Rd d) := fun m => {z | 1 / ((m : ℝ) + 1) ≤ z.1} with hA
  have hAm : ∀ m, MeasurableSet (A m) := fun m =>
    (isClosed_le continuous_const continuous_fst).measurableSet
  have hFm : ∀ m, Integrable ((A m).indicator F) := fun m => hFi.indicator (hAm m)
  have hL1 : Tendsto (fun m => ∫ z, ‖F z - (A m).indicator F z‖) atTop (𝓝 0) := by
    have h2 : Tendsto (fun m => ∫ z, ‖F z - (A m).indicator F z‖) atTop
        (𝓝 (∫ _ : ℝ × Rd d, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun z => ‖F z‖)
        (fun m => (hFi.sub (hFm m)).norm.aestronglyMeasurable) hFi.norm (fun m => ?_) ?_
      · refine Eventually.of_forall fun z => ?_
        rw [norm_norm]
        by_cases hz : z ∈ A m <;> simp [hz]
      · refine Eventually.of_forall fun z => ?_
        refine tendsto_const_nhds.congr' ?_
        by_cases hz : 0 < z.1
        · filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hz] with m hm
          have hzm : z ∈ A m := hm
          simp [hzm]
        · have h0 : F z = 0 := Set.indicator_of_notMem (show z ∉ Half d from hz) f
          refine Eventually.of_forall fun m => ?_
          by_cases hzm : z ∈ A m <;> simp [hzm, h0]
    simpa only [integral_zero] using h2
  obtain ⟨m, hm⟩ := (hL1.eventually_lt_const (half_pos hε)).exists
  set δ : ℝ := 1 / ((m : ℝ) + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨g, gc, gs, ge⟩ := MemLp.exist_eLpNorm_sub_le (p := 1) ENNReal.one_ne_top le_rfl
    (memLp_one_iff_integrable.2 (hFm m)) (half_pos hε)
  have gi : Integrable g := gs.continuous.integrable_of_hasCompactSupport gc
  have hg : ∫ z, ‖(A m).indicator F z - g z‖ ≤ ε / 2 := by
    have h2 := integral_norm_eq_lintegral_enorm ((hFm m).sub gi).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_enorm ((hFm m).sub gi).aestronglyMeasurable] at ge
    simp only [Pi.sub_apply] at h2 ge
    rw [h2]
    exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le ge
  obtain ⟨χ, χs, χr, χsupp, χ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (s := {z : ℝ × Rd d | δ / 2 < z.1}) (t := {z : ℝ × Rd d | δ ≤ z.1})
    (isOpen_lt continuous_const continuous_fst) (isClosed_le continuous_const continuous_fst)
    (fun z hz => lt_of_lt_of_le (half_lt_self hδ0) hz)
  have htest : IsTest (fun z => χ z * g z) := by
    refine ⟨χs.mul gs, gc.mul_left, ?_⟩
    refine (tsupport_mul_subset_left (f := χ) (g := g)).trans ?_
    intro z hz
    rw [tsupport, χsupp] at hz
    have h2 : δ / 2 ≤ z.1 := closure_lt_subset_le continuous_const continuous_fst hz
    exact lt_of_lt_of_le (half_pos hδ0) h2
  have φi : Integrable (fun z => χ z * g z) :=
    htest.smooth.continuous.integrable_of_hasCompactSupport htest.compact
  refine ⟨fun z => χ z * g z, htest, ?_⟩
  have hpt : ∀ z, ‖F z - χ z * g z‖
      ≤ ‖F z - (A m).indicator F z‖ + ‖(A m).indicator F z - g z‖ := by
    intro z
    by_cases hz : z ∈ A m
    · have h1 : χ z = 1 := (χ1 z).1 hz
      rw [h1, one_mul, Set.indicator_of_mem hz]
      simp
    · have h1 : χ z ∈ Set.Icc (0 : ℝ) 1 := χr ⟨z, rfl⟩
      have h2 : ‖χ z * g z‖ ≤ ‖g z‖ := by
        rw [norm_mul, Real.norm_of_nonneg h1.1]
        exact mul_le_of_le_one_left (norm_nonneg _) h1.2
      rw [Set.indicator_of_notMem hz, sub_zero, zero_sub, norm_neg]
      exact (norm_sub_le _ _).trans (by gcongr)
  calc ∫ z in Half d, ‖f z - χ z * g z‖
      = ∫ z in Half d, ‖F z - χ z * g z‖ :=
        setIntegral_congr_fun hHalf fun z hz => by simp only [hF, Set.indicator_of_mem hz]
    _ ≤ ∫ z, ‖F z - χ z * g z‖ :=
        setIntegral_le_integral (hFi.sub φi).norm (Eventually.of_forall fun z => norm_nonneg _)
    _ ≤ ∫ z, (‖F z - (A m).indicator F z‖ + ‖(A m).indicator F z - g z‖) :=
        integral_mono (hFi.sub φi).norm ((hFi.sub (hFm m)).norm.add ((hFm m).sub gi).norm) hpt
    _ = (∫ z, ‖F z - (A m).indicator F z‖) + ∫ z, ‖(A m).indicator F z - g z‖ :=
        integral_add (hFi.sub (hFm m)).norm ((hFm m).sub gi).norm
    _ ≤ ε := by linarith

/-- Changing the integrable factor changes the pairing with a bounded function by little. -/
private lemma weakStar_of_tests_est (μ : Measure (ℝ × Rd d)) (u f f' : ℝ × Rd d → ℝ)
    (C : ℝ) (hu : AEStronglyMeasurable u μ) (hb : ∀ z, |u z| ≤ C) (hf : Integrable f μ)
    (hf' : Integrable f' μ) :
    |(∫ z, u z * f z ∂μ) - ∫ z, u z * f' z ∂μ| ≤ C * ∫ z, ‖f z - f' z‖ ∂μ := by
  have hb' : ∀ᵐ z ∂μ, ‖u z‖ ≤ C := Eventually.of_forall fun z => by
    simpa only [Real.norm_eq_abs] using hb z
  rw [← integral_sub (hf.bdd_mul hu hb') (hf'.bdd_mul hu hb'), ← integral_const_mul,
    ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hf.sub hf').norm.const_mul C) ?_
  filter_upwards [hb'] with z hz
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

/-- Bounded functions which converge against test functions converge weakly-*. -/
theorem weakStar_of_tests (s : ℕ → ℝ × Rd d → ℝ) (C : ℝ) (hs : ∀ n, Measurable (s n))
    (hb : ∀ n z, |s n z| ≤ C)
    (hconv : ∀ φ : ℝ × Rd d → ℝ, IsTest φ →
      ∃ l : ℝ, Tendsto (fun n => ∫ z, s n z * φ z) atTop (𝓝 l)) :
    ∃ s' : ℝ × Rd d → ℝ, Measurable s' ∧ (∀ z, |s' z| ≤ C) ∧ WeakStar s s' := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0 0)
  obtain ⟨k, hk, h, hhm, hhb, hh⟩ :=
    LatticeProb.exists_subseq_tendsto_integral_mul_of_bounded (volume.restrict (Half d)) s C
      hC (fun n => (hs n).aestronglyMeasurable) (fun n => Eventually.of_forall (hb n))
  refine ⟨h, hhm, hhb, fun f hf => ?_⟩
  have htest : ∀ φ : ℝ × Rd d → ℝ, IsTest φ →
      Tendsto (fun n => ∫ z in Half d, s n z * φ z) atTop (𝓝 (∫ z in Half d, h z * φ z)) := by
    intro φ hφ
    obtain ⟨l, hl⟩ := hconv φ hφ
    have e : ∀ n, ∫ z in Half d, s n z * φ z = ∫ z, s n z * φ z := fun n =>
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport (fun h' => hz (hφ.supp h')), mul_zero]
    have hl' : Tendsto (fun n => ∫ z in Half d, s n z * φ z) atTop (𝓝 l) := by
      simpa only [e] using hl
    have hφi : IntegrableOn φ (Half d) :=
      (hφ.smooth.continuous.integrable_of_hasCompactSupport hφ.compact).integrableOn
    have h2 := tendsto_nhds_unique (hh φ hφi) (hl'.comp hk.tendsto_atTop)
    rwa [h2]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε' : 0 < ε / (4 * (C + 1)) := by positivity
  obtain ⟨φ, hφ, hfφ⟩ := weakStar_of_tests_dense f hf _ hε'
  have hφi : IntegrableOn φ (Half d) :=
    (hφ.smooth.continuous.integrable_of_hasCompactSupport hφ.compact).integrableOn
  have hCφ : C * ∫ z in Half d, ‖f z - φ z‖ ≤ ε / 4 := by
    refine (mul_le_mul_of_nonneg_left hfφ hC).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (htest φ hφ) (ε / 4) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h3 := weakStar_of_tests_est (volume.restrict (Half d)) (s n) f φ C
    (hs n).aestronglyMeasurable (hb n) hf hφi
  have h4 := weakStar_of_tests_est (volume.restrict (Half d)) h f φ C
    hhm.aestronglyMeasurable hhb hf hφi
  have h5 := hN n hn
  rw [Real.dist_eq, abs_lt] at h5 ⊢
  rw [abs_le] at h3 h4
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]

end DirectedSandpile
