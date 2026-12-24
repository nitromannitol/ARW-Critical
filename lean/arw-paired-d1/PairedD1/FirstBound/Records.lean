import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps
import PairedD1.LimitFamily.Basics

/-
Lines 540-546: if no constant works, there are records with arbitrarily large constants.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

theorem P1_Records_holds (𝓜 : Set Model) : P1_Records 𝓜 := by
  intro hSol hOut hZero lam hlam β hβ hβ1 hno A0
  set μ := lawLeft lam with hμ
  set X : ℕ → LineEnv → ℝ := fun n ω => errS lam ω 0 n 0 0 with hX
  have hresp : ∀ n, Measurable fun ω => respS 0 ω 0 n 0 0 := fun n => (hOut 0 0 n 0 0).2.2
  have hXm : ∀ n, Measurable (X n) := by
    intro n
    have h1 := (hresp n).fst
    have h2 := (hresp n).snd
    simp only [hX, errS, residS, bigger]
    fun_prop
  have hSolμ : ∀ᵐ ω ∂μ, SolEnv ω := (hSol lam hlam).1
  have hXn : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ X n ω ∧ X n ω ≤ n := by
    intro n
    have hF : ∀ᵐ ω ∂μ, (respS 0 ω 0 n 0 0).1 ∈ Set.Icc (0 : ℝ) n ∧
        (respS 0 ω 0 n 0 0).2 ∈ Set.Icc (0 : ℝ) n := by
      filter_upwards [hSolμ] with ω hω
      obtain ⟨h1, h2, h3, -⟩ := hZero ω hω 0 n
      exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩
    have hmean : ∀ g : LineEnv → ℝ, Measurable g → (∀ᵐ ω ∂μ, g ω ∈ Set.Icc (0 : ℝ) n) →
        ∫ ω, g ω ∂μ ∈ Set.Icc (0 : ℝ) n := by
      intro g hg hb
      have hint : Integrable g μ := by
        refine Integrable.of_bound hg.aestronglyMeasurable (n : ℝ) ?_
        filter_upwards [hb] with ω hω
        rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
        exact hω.2
      refine ⟨integral_nonneg_of_ae (hb.mono fun ω hω => hω.1), ?_⟩
      have := integral_mono_ae hint (integrable_const (n : ℝ)) (hb.mono fun ω hω => hω.2)
      simpa using this
    have hf : fmean lam n ∈ Set.Icc (0 : ℝ) n :=
      hmean _ (hresp n).fst (hF.mono fun ω hω => hω.1)
    have hg : gmean lam n ∈ Set.Icc (0 : ℝ) n :=
      hmean _ (hresp n).snd (hF.mono fun ω hω => hω.2)
    filter_upwards [hF] with ω hω
    have e1 : (residS 0 ω 0 n 0 0).1 = (respS 0 ω 0 n 0 0).1 := by simp [residS]
    have e2 : (residS 0 ω 0 n 0 0).2 = (respS 0 ω 0 n 0 0).2 := by simp [residS]
    simp only [hX, errS, bigger, Prod.fst_sub, Prod.snd_sub, e1, e2]
    refine ⟨le_max_of_le_left (abs_nonneg _), max_le ?_ ?_⟩
    · exact abs_sub_le_iff.2 ⟨by linarith [hω.1.2, hf.1], by linarith [hf.2, hω.1.1]⟩
    · exact abs_sub_le_iff.2 ⟨by linarith [hω.2.2, hg.1], by linarith [hg.2, hω.2.1]⟩
  set g : ℕ → ℝ → ℝ := fun n A => ∫ ω, Real.exp (X n ω / Qs β A n) ∂μ with hg
  have hQ : ∀ (n : ℕ) (A : ℝ), 1 ≤ n → 0 < A → 0 < Qs β A n := by
    intro n A hn hA
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact mul_pos hA (Real.rpow_pos_of_pos this β)
  have hbound : ∀ (n : ℕ) (v : ℝ), 0 < v → ∀ᵐ ω ∂μ, ‖Real.exp (X n ω / v)‖ ≤ Real.exp (n / v) := by
    intro n v hv
    filter_upwards [hXn n] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right hω.2 hv.le)
  have hint : ∀ (n : ℕ) (v : ℝ), 0 < v → Integrable (fun ω => Real.exp (X n ω / v)) μ := by
    intro n v hv
    refine Integrable.of_bound ?_ _ (hbound n v hv)
    exact (Real.measurable_exp.comp ((hXm n).div_const v)).aestronglyMeasurable
  have hmom : ∀ (n : ℕ) (A : ℝ), 1 ≤ n → 0 < A →
      momS lam n (Qs β A n) = ENNReal.ofReal (g n A) := by
    intro n A hn hA
    rw [hg]
    exact (ofReal_integral_eq_lintegral_ofReal (hint n _ (hQ n A hn hA))
      (ae_of_all _ fun ω => (Real.exp_pos _).le)).symm
  have hanti : ∀ (n : ℕ) (A A' : ℝ), 1 ≤ n → 0 < A → A ≤ A' → g n A' ≤ g n A := by
    intro n A A' hn hA hAA
    have hA' : 0 < A' := lt_of_lt_of_le hA hAA
    refine integral_mono_ae (hint n _ (hQ n A' hn hA')) (hint n _ (hQ n A hn hA)) ?_
    filter_upwards [hXn n] with ω hω
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_left hω.1 (hQ n A hn hA) ?_)
    exact mul_le_mul_of_nonneg_right hAA (Real.rpow_nonneg (Nat.cast_nonneg n) β)
  have hsmall : ∀ (n : ℕ) (A : ℝ), 1 ≤ n → 0 < A → 2 * (n : ℝ) ≤ Qs β A n → g n A < 2 := by
    intro n A hn hA h2n
    have hv := hQ n A hn hA
    have h1 : g n A ≤ Real.exp (1 / 2) := by
      have h2 : g n A ≤ ∫ _, Real.exp (1 / 2) ∂μ := by
        refine integral_mono_ae (hint n _ hv) (integrable_const _) ?_
        filter_upwards [hXn n] with ω hω
        refine Real.exp_le_exp.2 ?_
        rw [div_le_iff₀ hv]
        linarith [hω.2]
      simpa using h2
    refine lt_of_le_of_lt h1 ?_
    rw [← Real.lt_log_iff_exp_lt two_pos]
    linarith [Real.log_two_gt_d9]
  -- the first length at which the constant `max A0 1` fails
  set A1 := max A0 1 with hA1def
  have hA1 : 0 < A1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hex : ∃ n : ℕ, 1 ≤ n ∧ 2 < g n A1 := by
    by_contra h
    push Not at h
    refine hno ⟨A1, hA1, fun n hn => ?_⟩
    rw [hmom n A1 hn hA1]
    exact (ENNReal.ofReal_le_ofReal (h n hn)).trans (by simp)
  classical
  set N := Nat.find hex with hNdef
  have hN : 1 ≤ N ∧ 2 < g N A1 := Nat.find_spec hex
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN.1
  set A2 := max A1 (2 * (N : ℝ)) with hA2def
  have hA2 : 0 < A2 := lt_of_lt_of_le hA1 (le_max_left _ _)
  have h2 : g N A2 < 2 := by
    refine hsmall N A2 hN.1 hA2 ?_
    have hp : (1 : ℝ) ≤ (N : ℝ) ^ β := Real.one_le_rpow hNr (by linarith)
    calc 2 * (N : ℝ) ≤ A2 := le_max_right _ _
      _ = A2 * 1 := (mul_one _).symm
      _ ≤ A2 * (N : ℝ) ^ β := mul_le_mul_of_nonneg_left hp hA2.le
  have hcont : ContinuousOn (g N) (Set.Icc A1 A2) := by
    refine continuousOn_of_dominated (bound := fun _ => Real.exp (N / Qs β A1 N)) ?_ ?_
      (integrable_const _) ?_
    · intro A _
      exact (Real.measurable_exp.comp ((hXm N).div_const _)).aestronglyMeasurable
    · intro A hA
      have hA0 : 0 < A := lt_of_lt_of_le hA1 hA.1
      filter_upwards [hbound N _ (hQ N A hN.1 hA0), hXn N] with ω hω hω'
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.2 ?_
      have hle : Qs β A1 N ≤ Qs β A N :=
        mul_le_mul_of_nonneg_right hA.1 (Real.rpow_nonneg (Nat.cast_nonneg N) β)
      exact (div_le_div_of_nonneg_right hω'.2 (hQ N A hN.1 hA0).le).trans
        (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (hQ N A1 hN.1 hA1) hle)
    · refine ae_of_all _ fun ω A hA => ?_
      have hA0 : 0 < A := lt_of_lt_of_le hA1 hA.1
      have hne : Qs β A N ≠ 0 := (hQ N A hN.1 hA0).ne'
      have hQc : ContinuousAt (fun A : ℝ => Qs β A N) A := by
        unfold Qs; fun_prop
      exact (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.div hQc hne)).continuousWithinAt
  obtain ⟨A, hAmem, hAeq⟩ := intermediate_value_Icc' (le_max_left _ _) hcont
    (show (2 : ℝ) ∈ Set.Icc (g N A2) (g N A1) from ⟨h2.le, hN.2.le⟩)
  have hA : 0 < A := lt_of_lt_of_le hA1 hAmem.1
  have heq : momS lam N (Qs β A N) = 2 := by
    rw [hmom N A hN.1 hA, hAeq]; simp
  refine ⟨A, (le_max_left _ _).trans hAmem.1, N, hN.1, ⟨?_, ?_⟩, heq⟩
  · intro m hm hmN
    rcases hmN.lt_or_eq with hlt | rfl
    · have h3 : g m A1 ≤ 2 := by
        have h4 := Nat.find_min hex hlt
        push Not at h4
        exact h4 hm
      rw [hmom m A hm hA]
      exact (ENNReal.ofReal_le_ofReal ((hanti m A1 A hm hA1 hAmem.1).trans h3)).trans (by simp)
    · exact heq.le
  · by_contra h
    have := hsmall N A hN.1 hA (le_of_lt (not_le.1 h))
    rw [hAeq] at this
    exact lt_irrefl _ this

end ArwHyper

#print axioms ArwHyper.P1_Records_holds
