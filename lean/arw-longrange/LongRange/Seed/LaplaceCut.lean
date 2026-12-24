/-
The laws are probability measures; `1 - exp (-z x)` for `x` in `ℕ∞` after cutting `x` at a level `N`,
and the mean of a function of the cut variable as a finite sum of tail probabilities.

Text: line 159.
-/
import LongRange.Seed.LaplaceTree
import LongRange.StepLaw
import LongRange.MarkLaws

open MeasureTheory ArwMonotonicity
open scoped ENNReal

namespace ArwLongrange.StageB.Laplace

variable {d : ℕ} {lam α r : ℝ}

lemma mark_prob (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) [IsProbabilityMeasure (stepLaw d α)] :
    IsProbabilityMeasure (markLaw d lam α r) := by
  have := Short.MarkLaws.coin_prob hr.1 hr.2
  have := Short.MarkLaws.coin_prob (Short.MarkLaws.sOf_nonneg hlam)
    (Short.MarkLaws.sOf_lt_one hlam).le
  unfold markLaw
  infer_instance

lemma law_prob (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    [IsProbabilityMeasure (stepLaw d α)] : IsProbabilityMeasure (law d lam α r) := by
  have hinstr : IsProbabilityMeasure (instrLawP d lam α) := by
    have hs0 := Short.MarkLaws.sOf_nonneg hlam
    have hs1 := (Short.MarkLaws.sOf_lt_one hlam).le
    constructor
    simp only [instrLawP, uOf, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hs0 (by linarith)]
    norm_num
  have := Short.MarkLaws.coin_prob hr.1 hr.2
  unfold law
  infer_instance

/-! ## Cutting at a level -/

/-- `min x N`, as a number. -/
noncomputable def cut (N : ℕ) (x : ℕ∞) : ℕ := (min x (N : ℕ∞)).toNat

/-- `1 - exp (-z k)`. -/
noncomputable def gain (z : ℝ) (k : ℕ) : ℝ := 1 - Real.exp (-(z * k))

lemma cut_coe (N j : ℕ) : cut N (j : ℕ∞) = min j N := by
  rcases le_total j N with h | h
  · rw [cut, min_eq_left (Nat.cast_le.2 h), ENat.toNat_natCast, min_eq_left h]
  · rw [cut, min_eq_right (Nat.cast_le.2 h), ENat.toNat_natCast, min_eq_right h]

lemma cut_top (N : ℕ) : cut N ⊤ = N := by rw [cut, min_eq_right le_top, ENat.toNat_natCast]

lemma gain_mem {z : ℝ} (hz : 0 ≤ z) (k : ℕ) : gain z k ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : Real.exp (-(z * k)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hz (Nat.cast_nonneg _)))
  have h2 := Real.exp_pos (-(z * k))
  exact ⟨by rw [gain]; linarith, by rw [gain]; linarith⟩

lemma lapl_coe (z : ℝ) (j : ℕ) : lapl z ((j : ℕ∞) : ℝ≥0∞) = Real.exp (-(z * j)) := by
  simp [lapl]

/-- Cutting at `N` costs at most `exp (-z N)`. -/
lemma abs_sub_gain {z : ℝ} (hz : 0 ≤ z) (N : ℕ) (x : ℕ∞) :
    |(1 - lapl z (x : ℝ≥0∞)) - gain z (cut N x)| ≤ Real.exp (-(z * N)) := by
  induction x using ENat.recTopCoe with
  | top =>
    have : lapl z ((⊤ : ℕ∞) : ℝ≥0∞) = 0 := by simp [lapl]
    rw [this, cut_top, gain, abs_of_nonneg] <;> linarith [Real.exp_pos (-(z * N))]
  | coe j =>
    rw [lapl_coe, cut_coe, gain]
    rcases le_total j N with h | h
    · rw [min_eq_left h, sub_self, abs_zero]
      exact (Real.exp_pos _).le
    · rw [min_eq_right h]
      have h1 : Real.exp (-(z * j)) ≤ Real.exp (-(z * N)) :=
        Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h) hz))
      have h2 := Real.exp_pos (-(z * j))
      rw [abs_le]
      constructor <;> linarith

/-- The mean of a function of the cut variable is a finite sum of its tail probabilities. -/
lemma integral_cut {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℕ∞) (N : ℕ) (F : ℕ → ℝ) (hm : ∀ i : ℕ, MeasurableSet {ω | (i : ℕ∞) ≤ X ω}) :
    ∫ ω, F (cut N (X ω)) ∂μ
      = F 0 + ∑ i ∈ Finset.range N,
          (F (i + 1) - F i) * μ.real {ω | ((i + 1 : ℕ) : ℕ∞) ≤ X ω} := by
  classical
  have hpt : (fun ω => F (cut N (X ω))) = fun ω => F 0 + ∑ i ∈ Finset.range N,
      {ω | ((i + 1 : ℕ) : ℕ∞) ≤ X ω}.indicator (fun _ => F (i + 1) - F i) ω := by
    funext ω
    have key : ∀ m ≤ N, (∀ i ∈ Finset.range N, ((i + 1 : ℕ) : ℕ∞) ≤ X ω ↔ i < m) →
        F m = F 0 + ∑ i ∈ Finset.range N,
          {ω | ((i + 1 : ℕ) : ℕ∞) ≤ X ω}.indicator (fun _ => F (i + 1) - F i) ω := by
      intro m hm' h
      have e : ∑ i ∈ Finset.range N,
          {ω | ((i + 1 : ℕ) : ℕ∞) ≤ X ω}.indicator (fun _ => F (i + 1) - F i) ω
          = ∑ i ∈ Finset.range m, (F (i + 1) - F i) := by
        have : Finset.range m = (Finset.range N).filter fun i => i < m := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [this, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Set.indicator_apply]
        exact ite_congr (propext (h i hi)) (fun _ => rfl) fun _ => rfl
      rw [e, Finset.sum_range_sub]
      ring
    cases hx : X ω using ENat.recTopCoe with
    | top =>
      rw [cut_top]
      refine key N le_rfl fun i hi => ?_
      rw [hx]
      exact iff_of_true le_top (Finset.mem_range.1 hi)
    | coe j =>
      rw [cut_coe]
      refine key _ (min_le_right _ _) fun i hi => ?_
      rw [hx, Nat.cast_le]
      have := Finset.mem_range.1 hi
      omega
  have hint : ∀ i ∈ Finset.range N, Integrable
      ({ω | ((i + 1 : ℕ) : ℕ∞) ≤ X ω}.indicator fun _ => F (i + 1) - F i) μ :=
    fun i _ => (integrable_const _).indicator (hm _)
  rw [hpt, integral_add (integrable_const _) (integrable_finsetSum _ hint),
    integral_finsetSum _ hint, integral_const, probReal_univ, one_smul]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [integral_indicator_const _ (hm _), smul_eq_mul, mul_comm]

/-- A supremum of measurable numbers is measurable into `ℕ∞`. -/
lemma measurable_sup {Ω : Type*} [MeasurableSpace Ω] (f : ℕ → Ω → ℕ) (hf : ∀ m, Measurable (f m)) :
    Measurable fun ω => ⨆ m, (f m ω : ℕ∞) := by
  have h : ∀ i : ℕ, MeasurableSet {ω | (i : ℕ∞) < ⨆ m, (f m ω : ℕ∞)} := fun i => by
    have e : {ω | (i : ℕ∞) < ⨆ m, (f m ω : ℕ∞)} = ⋃ m, f m ⁻¹' Set.Ioi i := by
      ext ω
      simp [lt_iSup_iff]
    rw [e]
    exact MeasurableSet.iUnion fun m => hf m MeasurableSet.of_discrete
  refine measurable_to_countable' fun x => ?_
  induction x using ENat.recTopCoe with
  | top =>
    have e : (fun ω => ⨆ m, (f m ω : ℕ∞)) ⁻¹' {⊤}
        = ⋂ i : ℕ, {ω | (i : ℕ∞) < ⨆ m, (f m ω : ℕ∞)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ENat.eq_top_iff_forall_gt
    rw [e]
    exact MeasurableSet.iInter h
  | coe j =>
    have e : (fun ω => ⨆ m, (f m ω : ℕ∞)) ⁻¹' {(j : ℕ∞)}
        = {ω | (j : ℕ∞) < ⨆ m, (f m ω : ℕ∞)}ᶜ
          ∩ ⋂ i : ℕ, ⋂ _ : i < j, {ω | (i : ℕ∞) < ⨆ m, (f m ω : ℕ∞)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_iInter, Set.mem_ofPred_eq, not_lt]
      generalize ⨆ m, (f m ω : ℕ∞) = y
      induction y using ENat.recTopCoe with
      | top => simp
      | coe y =>
        simp only [Nat.cast_inj, Nat.cast_le, Nat.cast_lt]
        refine ⟨fun h => ⟨h.le, fun i hi => h ▸ hi⟩, fun ⟨h1, h2⟩ => le_antisymm h1 ?_⟩
        by_contra hc
        exact lt_irrefl y (h2 y (not_le.1 hc))
    rw [e]
    exact (h j).compl.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => h i)

end ArwLongrange.StageB.Laplace
