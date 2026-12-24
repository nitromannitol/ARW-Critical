import HighDimSeeded.Lower.Proofs.Shared.TruncErr

/-!
The truncation error of the first rule: the exact value of a term and the combination given by the
truncated coefficients are integrals against the same law, and the integrands agree unless a
delivery to a site of `F ∪ C` comes after the truncation depth.
-/

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

open TruncErr

/-- A product of centred indicators, each between `-r` and `1 - r`. -/
private lemma abs_prod_centred_le {Ω : Type} {ι : Type*} (s : Finset ι) (A : ι → Set Ω)
    (ω : Ω) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : |∏ x ∈ s, (ind (A x) ω - r)| ≤ 1 := by
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun x _ => abs_nonneg _) fun x _ => ?_
  have h := ind_mem_Icc (A x) ω
  exact abs_le.2 ⟨by linarith [h.1, hr.2], by linarith [h.2, hr.1]⟩

/-- Two values of the product in (R1) differ by at most one: if the occupations differ at some
site, the two factors there have absolute values with sum one. -/
private lemma abs_term_sub_le {Ω : Type} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (A B : ι → Set Ω) (ω : Ω) {r a b : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |a * ∏ x ∈ s, (ind (A x) ω - r) - b * ∏ x ∈ s, (ind (B x) ω - r)| ≤ 1 := by
  by_cases h : ∀ x ∈ s, ind (A x) ω = ind (B x) ω
  · rw [Finset.prod_congr rfl fun x hx => by rw [h x hx], ← sub_mul, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (abs_prod_centred_le s B ω hr)
    exact abs_le.2 ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
  push Not at h
  obtain ⟨y, hy, hne⟩ := h
  have key : ∀ (C : ι → Set Ω) (c : ℝ), c ∈ Set.Icc (0 : ℝ) 1 →
      |c * ∏ x ∈ s, (ind (C x) ω - r)| ≤ |ind (C y) ω - r| := by
    intro C c hc
    rw [← Finset.mul_prod_erase s _ hy, abs_mul, abs_mul]
    refine (mul_le_of_le_one_left (by positivity) ?_).trans
      (mul_le_of_le_one_right (abs_nonneg _) (abs_prod_centred_le _ C ω hr))
    exact abs_le.2 ⟨by linarith [hc.1], hc.2⟩
  refine (abs_sub _ _).trans ((add_le_add (key A a ha) (key B b hb)).trans ?_)
  have two : ∀ C : ι → Set Ω, ind (C y) ω = 0 ∨ ind (C y) ω = 1 := fun C => by
    unfold ind
    by_cases hω : ω ∈ C y <;> simp [hω]
  rcases two A with hA | hA <;> rcases two B with hB | hB
  · exact absurd (hA.trans hB.symm) hne
  · rw [hA, hB, zero_sub, abs_neg, abs_of_nonneg hr.1, abs_of_nonneg (sub_nonneg.2 hr.2)]
    linarith
  · rw [hA, hB, zero_sub, abs_neg, abs_of_nonneg hr.1, abs_of_nonneg (sub_nonneg.2 hr.2)]
    linarith
  · exact absurd (hA.trans hB.symm) hne

/-- **The truncation error of `(R1)` at `j`.** -/
theorem R1TruncStmt_holds : R1TruncStmt := by
  intro abel meas exact1 interp late d n lam r p hd hlam hr hp α b₀ S F C j hwf hj
  have hrI : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
  have := isProbabilityMeasure_lawT (n := n) (p := p) hd hlam hrI
  have hjS : j ∉ S := Finset.disjoint_left.1 hwf.2 hj
  have hm := fun x => meas d n α b₀ S j x
  have hV : MeasurableSet (visT α (insert j S) j : Set (KEnvV (Torus d n) d)) :=
    (meas d n α b₀ (insert j S) j j).1
  rw [exact1 d n lam r p hd hlam hrI hp α S F C j hwf hj,
    interp d n lam r p hd hlam hr hp α b₀ S F C j hwf hj]
  have hint : ∀ (A B : Torus d n → Set (KEnvV (Torus d n) d)), (∀ x, MeasurableSet (A x)) →
      (∀ x, MeasurableSet (B x)) → Integrable (fun κ => ind (visT α (insert j S) j) κ *
        (∏ i ∈ F, ind (A i) κ) * ∏ x ∈ C, (ind (B x) κ - r)) (lawT d n lam r p) := by
    intro A B hA hB
    refine integrable_of_abs_le_one _ (((measurable_ind hV).mul
      (measurable_prod_ind F A fun i _ => hA i)).mul (C.measurable_fun_prod fun x _ =>
        (measurable_ind (hB x)).sub_const r)) fun κ => ?_
    have h1 := ind_mem_Icc (visT α (insert j S) j) κ
    have h2 := prod_ind_mem_Icc F A κ
    rw [abs_mul, abs_mul, abs_of_nonneg h1.1, abs_of_nonneg h2.1]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_left h2.1 h1.2).trans h2.2)).trans (abs_prod_centred_le C B κ hrI)
  refine abs_integral_sub_le _
    (hint _ _ (fun i => (hm i).1) fun x => (hm x).2.1)
    (hint _ _ (fun i => (hm i).2.2.2.1) fun x => (hm x).2.2.1)
    (F ∪ C) (fun x => lateEv α b₀ S j x) (fun x _ => (hm x).2.2.2.2.1) ?_
  filter_upwards [late abel d n lam r p hd hlam hrI hp α b₀ S j hjS] with κ hκ
  by_cases hv : κ ∈ visT α (insert j S) j
  swap
  · have h0 : ind (visT α (insert j S) j) κ = 0 := Set.indicator_of_notMem hv _
    simp only [h0, zero_mul, sub_self, abs_zero]
    exact Finset.sum_nonneg fun x _ => (ind_mem_Icc _ _).1
  have h1 : ind (visT α (insert j S) j) κ = 1 := Set.indicator_of_mem hv _
  refine abs_sub_le_sum_ind ?_ fun h => ?_
  · rw [h1, one_mul, one_mul]
    exact abs_term_sub_le C _ _ κ hrI (prod_ind_mem_Icc F _ κ) (prod_ind_mem_Icc F _ κ)
  congr 1
  · congr 1
    exact Finset.prod_congr rfl fun i hi =>
      ind_congr (hκ hv i (h i (Finset.mem_union_left _ hi))).1
  · exact Finset.prod_congr rfl fun x hx => by
      rw [ind_congr (hκ hv x (h x (Finset.mem_union_right _ hx))).2]

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.R1TruncStmt_holds
