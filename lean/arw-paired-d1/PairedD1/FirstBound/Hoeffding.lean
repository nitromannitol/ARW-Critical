/-
Activated random walk in dimension one: Hoeffding's inequality for the exits of the ordinary walks.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps
import PairedD1.FirstBound.TreeLaw

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- Hoeffding's lemma for a variable with two values. -/
private lemma P1_Hoeffding_two {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (t : ℝ) :
    (1 - r) + r * Real.exp t ≤ Real.exp (t * r + t ^ 2 / 8) := by
  set μ : Measure ℝ := ENNReal.ofReal (1 - r) • Measure.dirac 0 + ENNReal.ofReal r • Measure.dirac 1
    with hμ
  have hr : 0 ≤ 1 - r := by linarith
  have : IsProbabilityMeasure μ := by
    constructor
    rw [hμ, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ,
      measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add hr h0,
      sub_add_cancel, ENNReal.ofReal_one]
  have hint : ∀ f : ℝ → ℝ, ∫ x, f x ∂μ = (1 - r) * f 0 + r * f 1 := by
    intro f
    have hf : ∀ (c : ℝ) (a : ℝ), Integrable f (ENNReal.ofReal c • Measure.dirac a) := fun c a =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [hμ, integral_add_measure (hf _ _) (hf _ _), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal h0,
      smul_eq_mul, smul_eq_mul]
  have hb : ∀ᵐ x ∂μ, id x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff, hμ, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.dirac_apply, Measure.dirac_apply]
    simp
  have h := (hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := id) aemeasurable_id hb).mgf_le t
  have hm : ∫ x, id x ∂μ = r := by
    rw [hint]
    simp
  rw [mgf, hint, hm] at h
  have hc : ((((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0)) : ℝ) = 1 / 4 := by
    simp
    norm_num
  rw [hc] at h
  simp only [id_eq] at h
  have e : (1 - r) + r * Real.exp t
      = Real.exp (t * r) * ((1 - r) * Real.exp (t * (0 - r)) + r * Real.exp (t * (1 - r))) := by
    have e1 : Real.exp (t * r) * Real.exp (t * (0 - r)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_zero]
      ring_nf
    have e2 : Real.exp (t * r) * Real.exp (t * (1 - r)) = Real.exp t := by
      rw [← Real.exp_add]
      ring_nf
    linear_combination -(1 - r) * e1 - r * e2
  rw [e, Real.exp_add]
  refine mul_le_mul_of_nonneg_left (h.trans_eq ?_) (Real.exp_pos _).le
  congr 1
  ring

/-- The tail bound for a variable with the moment generating function of a sum of independent
variables with two values. -/
private lemma P1_Hoeffding_tail {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (I : Finset ι) (r : ι → ℝ)
    (k : ι → ℕ) (hr0 : ∀ i ∈ I, 0 ≤ r i) (hr1 : ∀ i ∈ I, r i ≤ 1)
    (hmgf : ∀ θ : ℝ, ∫ ω, Real.exp (θ * X ω) ∂μ
      = ∏ i ∈ I, ((1 - r i) + r i * Real.exp θ) ^ k i)
    (M : ℝ) (hM : ∑ i ∈ I, (k i : ℝ) ≤ M) (s : ℝ) (hs : 0 ≤ s) :
    μ {ω | s < |X ω - ∑ i ∈ I, (k i : ℝ) * r i|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(2 * s ^ 2 / M))) := by
  set m : ℝ := ∑ i ∈ I, (k i : ℝ) * r i with hm
  set N : ℝ := ∑ i ∈ I, (k i : ℝ) with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hpos : ∀ θ : ℝ, ∀ i ∈ I, 0 < (1 - r i) + r i * Real.exp θ := by
    intro θ i hi
    have h1 := hr0 i hi
    have h2 := hr1 i hi
    rcases h1.lt_or_eq with h | h
    · have := mul_pos h (Real.exp_pos θ)
      linarith
    · rw [← h]
      norm_num
  have hexpX : ∀ θ : ℝ, (fun ω => Real.exp (θ * (X ω - m)))
      = fun ω => Real.exp (-(θ * m)) * Real.exp (θ * X ω) := by
    intro θ
    funext ω
    rw [← Real.exp_add]
    ring_nf
  have hsub : HasSubgaussianMGF (fun ω => X ω - m) (Real.toNNReal (N / 4)) μ := by
    constructor
    · intro θ
      rw [hexpX]
      refine (Integrable.of_integral_ne_zero ?_).const_mul _
      rw [hmgf]
      exact (Finset.prod_pos fun i hi => pow_pos (hpos θ i hi) _).ne'
    · intro θ
      rw [mgf, hexpX, integral_const_mul, hmgf, Real.coe_toNNReal _ (by positivity)]
      have h1 : ∏ i ∈ I, ((1 - r i) + r i * Real.exp θ) ^ k i
          ≤ ∏ i ∈ I, Real.exp ((k i : ℝ) * (θ * r i + θ ^ 2 / 8)) := by
        refine Finset.prod_le_prod₀ (fun i hi => (pow_pos (hpos θ i hi) _).le) fun i hi => ?_
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (hpos θ i hi).le
          (P1_Hoeffding_two (hr0 i hi) (hr1 i hi) θ) _
      have h2 : ∑ i ∈ I, (k i : ℝ) * (θ * r i + θ ^ 2 / 8) = θ * m + θ ^ 2 / 8 * N := by
        rw [hm, hN, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [← Real.exp_sum, h2] at h1
      refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      congr 1
      ring
  rcases hN0.lt_or_eq with hNpos | hNz
  swap
  · have h0 : Real.toNNReal (N / 4) = 0 := by simp [← hNz]
    rw [h0] at hsub
    have h1 := hsub.ae_eq_zero_of_hasSubgaussianMGF_zero
    refine le_trans (le_of_eq (measure_mono_null (fun ω hω => ?_) (ae_iff.1 h1))) zero_le
    intro (h : X ω - m = 0)
    rw [Set.mem_ofPred_eq, h, abs_zero] at hω
    exact absurd hω (not_lt.2 hs)
  have hc : (Real.toNNReal (N / 4) : ℝ) = N / 4 := Real.coe_toNNReal _ (by positivity)
  have htail : ∀ Y : Ω → ℝ, HasSubgaussianMGF Y (Real.toNNReal (N / 4)) μ →
      μ.real {ω | s ≤ Y ω} ≤ Real.exp (-(2 * s ^ 2 / M)) := by
    intro Y hY
    refine (hY.measure_ge_le hs).trans (Real.exp_le_exp.2 ?_)
    rw [hc]
    have e : -s ^ 2 / (2 * (N / 4)) = -(2 * s ^ 2 / N) := by
      field_simp
      ring
    rw [e, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) hNpos hM
  have h1 := htail _ hsub
  have h2 := htail _ hsub.neg
  have h3 : μ.real {ω | s < |X ω - m|} ≤ 2 * Real.exp (-(2 * s ^ 2 / M)) := by
    have hincl : {ω | s < |X ω - m|}
        ⊆ {ω | s ≤ X ω - m} ∪ {ω | s ≤ (-fun ω => X ω - m) ω} := by
      intro ω (hω : s < |X ω - m|)
      rcases lt_abs.1 hω with h | h
      · exact Or.inl h.le
      · exact Or.inr h.le
    refine (measureReal_mono hincl).trans ((measureReal_union_le _ _).trans ?_)
    linarith
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal h3

theorem P1_Hoeffding_holds (𝓜 : Set Model) : P1_Hoeffding 𝓜 := by
  intro _ hmgf lam hlam n hn v hv M hM s hs
  have := libTreeLaw_prob lam n
  have hcast : ∀ i : ℕ, ((v i).toNat : ℝ) = (v i : ℝ) := fun i => by
    have h : ((v i).toNat : ℤ) = v i := Int.toNat_of_nonneg (hv _)
    exact_mod_cast h
  have hsum : ∑ i ∈ Finset.Icc 1 n, ((v i).toNat : ℝ) ≤ M := by
    simpa only [hcast] using hM
  have hp : ∀ i ∈ Finset.Icc 1 n, 0 ≤ (i : ℝ) / (n + 1) ∧ (i : ℝ) / (n + 1) ≤ 1 := by
    intro i hi
    refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
    have : (i : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.1 hi).2
    linarith
  constructor
  · have h := P1_Hoeffding_tail (lawTree lam n) (fun ω => ((exitsW n v ω).1 : ℝ))
      (Finset.Icc 1 n)
      (fun i => 1 - (i : ℝ) / (n + 1)) (fun i => (v i).toNat)
      (fun i hi => sub_nonneg.2 (hp i hi).2) (fun i hi => sub_le_self _ (hp i hi).1)
      (fun θ => by
        have h := hmgf lam hlam n hn v hv θ 0
        simp only [zero_mul, add_zero, Real.exp_zero, mul_one] at h
        rw [h]
        exact Finset.prod_congr rfl fun i _ => by
          congr 1
          ring)
      M hsum s hs
    simpa only [hcast] using h
  · have h := P1_Hoeffding_tail (lawTree lam n) (fun ω => ((exitsW n v ω).2 : ℝ))
      (Finset.Icc 1 n)
      (fun i => (i : ℝ) / (n + 1)) (fun i => (v i).toNat)
      (fun i hi => (hp i hi).1) (fun i hi => (hp i hi).2)
      (fun θ => by
        have h := hmgf lam hlam n hn v hv 0 θ
        simp only [zero_mul, zero_add, Real.exp_zero, mul_one] at h
        rw [h])
      M hsum s hs
    simpa only [hcast] using h

end ArwHyper
