import HyperuniformD1.LimitFamily.Basics
import ArwStacks.AllMeasurable

/-! Measurability of signed counts of letters and of finite maxima. -/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

attribute [local irreducible] ArwStacks.count in
/-- A signed count of the letters of a stack, up to a measurable height. -/
lemma measurable_count_comp {α : Type*} [MeasurableSpace α] (s : α → ℤ → Bool)
    (hs : ∀ k, Measurable fun a => s a k) (S : Set Bool) (l : α → ℤ) (hl : Measurable l) :
    Measurable fun a => count (s a) S (l a) := by
  have hS : MeasurableSet S := S.toFinite.measurableSet
  have hn : ∀ n : ℤ, Measurable fun a => count (s a) S n := fun n =>
    AllMeas.measurable_count s hs S hS n
  refine measurable_to_countable' fun z => ?_
  have e : (fun a => count (s a) S (l a)) ⁻¹' {z}
      = ⋃ n : ℤ, l ⁻¹' {n} ∩ (fun a => count (s a) S n) ⁻¹' {z} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      exists_eq_left']
  rw [e]
  exact MeasurableSet.iUnion fun n =>
    (hl (measurableSet_singleton n)).inter (hn n (measurableSet_singleton z))

/-- The same for the arrows of one site of the line. -/
lemma measurable_count_arrows (i : ℤ) (S : Set Bool) (l : LineEnv → ℤ) (hl : Measurable l) :
    Measurable fun ω : LineEnv => count (ω.1 i) S (l ω) :=
  measurable_count_comp (fun ω : LineEnv => ω.1 i)
    (fun k => (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_fst)) S l hl

lemma measurable_fold_max {ι : Type*} (s : Finset ι) (f : ι → LineEnv → ℝ)
    (hf : ∀ i, Measurable (f i)) : Measurable fun ω => s.fold max 0 fun i => f i ω := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp only [Finset.fold_cons]
    exact (hf a).max ih

end ArwHyper
