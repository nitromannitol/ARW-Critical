import HighDimSeeded.Lower.Cuts.Rules
import ArwDensity.StackProb

/-!
Tools for the truncation errors: two integrals whose integrands differ by at most one, and only on
exceptional events, differ by at most the measure of these events; products of indicators.
-/

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.TruncErr

/-- The law on the torus is a probability for a density in `[0, 1]`. -/
lemma isProbabilityMeasure_lawT {d n : ℕ} {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : IsProbabilityMeasure (lawT d n lam r p) := by
  have h : coin01 r = coin r := by rw [coin01, min_eq_left hr.2, max_eq_right hr.1]
  have : IsProbabilityMeasure (coin r) := by
    rw [← h]
    infer_instance
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  unfold lawT lawKV
  infer_instance

section

variable {Ω : Type} {ι : Type*}

lemma ind_mem_Icc (A : Set Ω) (ω : Ω) : ind A ω ∈ Set.Icc (0 : ℝ) 1 := by
  unfold ind
  by_cases h : ω ∈ A <;> simp [h]

lemma prod_ind_mem_Icc (s : Finset ι) (A : ι → Set Ω) (ω : Ω) :
    ∏ i ∈ s, ind (A i) ω ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun i _ => (ind_mem_Icc (A i) ω).1,
    Finset.prod_le_one₀ (fun i _ => (ind_mem_Icc (A i) ω).1) fun i _ => (ind_mem_Icc (A i) ω).2⟩

lemma ind_congr {A B : Set Ω} {ω : Ω} (h : ω ∈ A ↔ ω ∈ B) : ind A ω = ind B ω := by
  unfold ind
  by_cases hA : ω ∈ A
  · rw [Set.indicator_of_mem hA, Set.indicator_of_mem (h.1 hA)]
  · rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem (mt h.2 hA)]

variable [MeasurableSpace Ω]

lemma measurable_ind {A : Set Ω} (hA : MeasurableSet A) : Measurable (ind A) :=
  measurable_const.indicator hA

lemma measurable_prod_ind (s : Finset ι) (A : ι → Set Ω) (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    Measurable fun ω => ∏ i ∈ s, ind (A i) ω :=
  s.measurable_fun_prod fun i hi => measurable_ind (hA i hi)

lemma integrable_of_abs_le_one (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) (h : ∀ ω, |f ω| ≤ 1) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact h ω)

/-- Integrands which differ by at most one, and only on the events `E x`. -/
lemma abs_integral_sub_le (μ : Measure Ω) [IsFiniteMeasure μ] {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (s : Finset ι) (E : ι → Set Ω)
    (hE : ∀ x ∈ s, MeasurableSet (E x)) (h : ∀ᵐ ω ∂μ, |f ω - g ω| ≤ ∑ x ∈ s, ind (E x) ω) :
    |∫ ω, f ω ∂μ - ∫ ω, g ω ∂μ| ≤ ∑ x ∈ s, μ.real (E x) := by
  have hi : ∀ x ∈ s, Integrable (ind (E x)) μ := fun x hx =>
    (integrable_const (1 : ℝ)).indicator (hE x hx)
  rw [← integral_sub hf hg]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono_ae (hf.sub hg).abs (integrable_finsetSum s hi) h).trans (le_of_eq ?_)
  rw [integral_finsetSum s hi]
  refine Finset.sum_congr rfl fun x hx => ?_
  unfold ind
  rw [integral_indicator_const _ (hE x hx), smul_eq_mul, mul_one]

omit [MeasurableSpace Ω] in
/-- The sum of the indicators of the events is at least one where one of them occurs. -/
lemma one_le_sum_ind {s : Finset ι} {E : ι → Set Ω} {ω : Ω} (h : ∃ x ∈ s, ω ∈ E x) :
    1 ≤ ∑ x ∈ s, ind (E x) ω := by
  obtain ⟨x, hx, hω⟩ := h
  have h1 : ind (E x) ω = 1 := Set.indicator_of_mem hω _
  rw [← h1]
  exact Finset.single_le_sum (f := fun y => ind (E y) ω) (fun y _ => (ind_mem_Icc _ _).1) hx

omit [MeasurableSpace Ω] in
/-- Integrands within one which agree as long as none of the events occurs. -/
lemma abs_sub_le_sum_ind {s : Finset ι} {E : ι → Set Ω} {ω : Ω} {a b : ℝ} (h1 : |a - b| ≤ 1)
    (h0 : (∀ x ∈ s, ω ∉ E x) → a = b) : |a - b| ≤ ∑ x ∈ s, ind (E x) ω := by
  by_cases h : ∃ x ∈ s, ω ∈ E x
  · exact h1.trans (one_le_sum_ind h)
  · rw [h0 fun x hx hω => h ⟨x, hx, hω⟩, sub_self, abs_zero]
    exact Finset.sum_nonneg fun x _ => (ind_mem_Icc _ _).1

end

end ArwHighDim.Seeded.Lower.TruncErr
