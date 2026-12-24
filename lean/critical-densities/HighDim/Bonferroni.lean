/-
Bonferroni's inequality: truncating the inclusion-exclusion expansion of the measure of
`E ∩ ⋂ i ∈ Γ, (A i)ᶜ` after the subsets of size at most `K` makes an error that is at most the sum
of the measures of `E ∩ ⋂ i ∈ I, A i` over the subsets `I` of size `K + 1`.
-/
import HighDim.Pieces
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical
namespace ArwHighDim

section BonferroniProof

variable {Ω ι : Type} [MeasurableSpace Ω] [DecidableEq ι] (μ : Measure Ω) [IsFiniteMeasure μ]
  (A : ι → Set Ω)

/-- A sum over the subsets of `insert a s` that satisfy `P` splits into the subsets of `s` that
satisfy `P` and the sets `insert a J`, for the subsets `J` of `s` such that `insert a J`
satisfies `P`. -/
private lemma sum_filter_powerset_insert {a : ι} {s : Finset ι} (P : Finset ι → Prop)
    [DecidablePred P] (ha : a ∉ s) (F : Finset ι → ℝ) :
    ∑ I ∈ (insert a s).powerset.filter P, F I =
      ∑ I ∈ s.powerset.filter P, F I
        + ∑ J ∈ s.powerset.filter (fun J => P (insert a J)), F (insert a J) := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_powerset_insert ha]

/-- Adding one more set `A a` to avoid removes the part of `E ∩ A a` that avoids the others. -/
private lemma compl_step {a : ι} (s : Finset ι) (E : Set Ω) (hA : MeasurableSet (A a)) :
    μ.real (E ∩ ⋂ i ∈ insert a s, (A i)ᶜ)
      = μ.real (E ∩ ⋂ i ∈ s, (A i)ᶜ) - μ.real ((E ∩ A a) ∩ ⋂ i ∈ s, (A i)ᶜ) := by
  have h1 : E ∩ ⋂ i ∈ insert a s, (A i)ᶜ = (E ∩ ⋂ i ∈ s, (A i)ᶜ) \ A a := by
    rw [Finset.set_biInter_insert]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff]
    tauto
  rw [h1, Set.inter_right_comm]
  linarith [measureReal_inter_add_sdiff (μ := μ) (s := E ∩ ⋂ i ∈ s, (A i)ᶜ) hA]

omit [IsFiniteMeasure μ] in
/-- The truncated inclusion-exclusion sum over the subsets of `insert a s` is the sum over the
subsets of `s` minus the corresponding sum for `E ∩ A a`, truncated one size earlier. -/
private lemma trunc_step {a : ι} {s : Finset ι} (ha : a ∉ s) (E : Set Ω) (K : ℕ) :
    ∑ I ∈ (insert a s).powerset.filter (fun I => I.card ≤ K),
        (-1 : ℝ) ^ I.card * μ.real (E ∩ ⋂ i ∈ I, A i)
      = ∑ I ∈ s.powerset.filter (fun I => I.card ≤ K),
          (-1 : ℝ) ^ I.card * μ.real (E ∩ ⋂ i ∈ I, A i)
        - ∑ J ∈ s.powerset.filter (fun J => J.card + 1 ≤ K),
          (-1 : ℝ) ^ J.card * μ.real ((E ∩ A a) ∩ ⋂ i ∈ J, A i) := by
  rw [sum_filter_powerset_insert _ ha, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr (Finset.filter_congr fun J hJ => ?_) fun J hJ => ?_
  · rw [Finset.card_insert_of_notMem fun h => ha (Finset.mem_powerset.1 hJ h)]
  · have hJ' : a ∉ J := fun h => ha (Finset.mem_powerset.1 (Finset.mem_filter.1 hJ).1 h)
    rw [Finset.set_biInter_insert, Finset.card_insert_of_notMem hJ', pow_succ,
      ← Set.inter_assoc]
    ring

omit [IsFiniteMeasure μ] in
/-- The sum over the subsets of `insert a s` of size `K + 1` splits into those of `s` and the
sets `insert a J` with `J` a subset of `s` of size `K`. -/
private lemma card_step {a : ι} {s : Finset ι} (ha : a ∉ s) (E : Set Ω) (K : ℕ) :
    ∑ I ∈ (insert a s).powersetCard (K + 1), μ.real (E ∩ ⋂ i ∈ I, A i)
      = ∑ I ∈ s.powersetCard (K + 1), μ.real (E ∩ ⋂ i ∈ I, A i)
        + ∑ J ∈ s.powersetCard K, μ.real ((E ∩ A a) ∩ ⋂ i ∈ J, A i) := by
  simp only [Finset.powersetCard_eq_filter]
  rw [sum_filter_powerset_insert _ ha]
  congr 1
  refine Finset.sum_congr (Finset.filter_congr fun J hJ => ?_) fun J hJ => ?_
  · rw [Finset.card_insert_of_notMem fun h => ha (Finset.mem_powerset.1 hJ h)]
    constructor <;> intro h <;> omega
  · rw [Finset.set_biInter_insert, ← Set.inter_assoc]

/-- Bonferroni's inequality, proved by induction on the finite family of indices, for all sets
`E` and all truncation levels at once. -/
private lemma bonferroni_aux (Γ : Finset ι) :
    ∀ (E : Set Ω) (K : ℕ), (∀ i ∈ Γ, MeasurableSet (A i)) →
    |μ.real (E ∩ ⋂ i ∈ Γ, (A i)ᶜ)
        - ∑ I ∈ Γ.powerset.filter (fun I => I.card ≤ K),
          (-1 : ℝ) ^ I.card * μ.real (E ∩ ⋂ i ∈ I, A i)|
      ≤ ∑ I ∈ Γ.powersetCard (K + 1), μ.real (E ∩ ⋂ i ∈ I, A i) := by
  induction Γ using Finset.induction_on with
  | empty =>
    intro E K _
    rw [Finset.powersetCard_eq_empty.2 (by simp : (∅ : Finset ι).card < K + 1)]
    simp [Finset.filter_singleton]
  | insert a s ha ih =>
    intro E K hA
    have hA' : ∀ i ∈ s, MeasurableSet (A i) := fun i hi => hA i (Finset.mem_insert_of_mem hi)
    rw [compl_step μ A s E (hA a (Finset.mem_insert_self a s)), trunc_step μ A ha,
      card_step μ A ha]
    have h1 := ih E K hA'
    rw [abs_le] at h1 ⊢
    cases K with
    | zero =>
      have hB : ∑ J ∈ s.powerset.filter (fun J => J.card + 1 ≤ 0),
          (-1 : ℝ) ^ J.card * μ.real ((E ∩ A a) ∩ ⋂ i ∈ J, A i) = 0 :=
        Finset.sum_eq_zero fun J hJ => absurd (Finset.mem_filter.1 hJ).2 (by omega)
      have h2 : 0 ≤ μ.real ((E ∩ A a) ∩ ⋂ i ∈ s, (A i)ᶜ) := measureReal_nonneg
      have h3 : μ.real ((E ∩ A a) ∩ ⋂ i ∈ s, (A i)ᶜ) ≤ μ.real (E ∩ A a) :=
        measureReal_mono Set.inter_subset_left
      have h4 : (E ∩ A a) ∩ ⋂ i ∈ (∅ : Finset ι), A i = E ∩ A a := by simp
      rw [hB, Finset.powersetCard_zero, Finset.sum_singleton, h4]
      constructor <;> linarith [h1.1, h1.2]
    | succ k =>
      have h2 := abs_le.1 (ih (E ∩ A a) k hA')
      have hF : s.powerset.filter (fun J => J.card + 1 ≤ k + 1)
          = s.powerset.filter (fun J => J.card ≤ k) :=
        Finset.filter_congr fun J _ => add_le_add_iff_right 1
      rw [hF]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end BonferroniProof

/-- **Bonferroni's inequality.** The error of the inclusion-exclusion expansion of
`μ (E ∩ ⋂ i ∈ Γ, (A i)ᶜ)`, truncated after the subsets of size at most `K`, is at most the sum of
`μ (E ∩ ⋂ i ∈ I, A i)` over the subsets `I` of `Γ` of size `K + 1`. -/
theorem Bonferroni_holds : Bonferroni := by
  intro Ω ι _ _ μ _ A E Γ K hA _
  exact bonferroni_aux μ A Γ E K hA

end ArwHighDim
