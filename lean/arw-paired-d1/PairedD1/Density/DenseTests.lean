/-
For every `A ≥ 1` there is a countable family of test functions which is dense in `C¹`, with the
supports under control. The family is the union, over all rational intervals, of countable sets
of test functions whose values and derivatives are dense on `[-A, A]`.
-/
import PairedD1.Density.LimitStatements
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwPaired

private lemma exists_countable_close {α X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] (J : α → X) :
    ∃ D : Set α, D.Countable ∧ ∀ f, ∀ ε : ℝ, 0 < ε → ∃ g ∈ D, dist (J g) (J f) < ε := by
  obtain ⟨E, hE, hd⟩ := TopologicalSpace.exists_countable_dense (Set.range J)
  choose g hg using fun y : Set.range J => y.2
  refine ⟨g '' E, hE.image g, fun f ε hε => ?_⟩
  obtain ⟨y, hy, h⟩ := Metric.dense_iff.1 hd ⟨J f, f, rfl⟩ ε hε
    |>.imp fun y hy => show y ∈ E ∧ dist y ⟨J f, f, rfl⟩ < ε from ⟨hy.2, hy.1⟩
  exact ⟨g y, Set.mem_image_of_mem g hy, by rw [hg]; exact h⟩

private lemma testFn_zero (A : ℕ) : TestFn A 0 :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩

private lemma eq_zero_outside {A : ℕ} {f : ℝ → ℝ} (hf : TestFn A f) {x : ℝ}
    (hx : x ∉ Set.Icc (-(A : ℝ)) A) : f x = 0 ∧ deriv f x = 0 := by
  have h : x ∉ tsupport f := fun h => hx (Set.Ioo_subset_Icc_self (hf.2.2 h))
  exact ⟨image_eq_zero_of_notMem_tsupport h,
    Function.notMem_support.1 fun h' => h (support_deriv_subset h')⟩

private lemma exists_countable_tests (A : ℕ) (r s : ℚ) :
    ∃ D : Set (ℝ → ℝ), D.Countable ∧ (∀ g ∈ D, TestFn A g ∧ tsupport g ⊆ Set.Ioo (r : ℝ) s) ∧
      ∀ f, TestFn A f → tsupport f ⊆ Set.Ioo (r : ℝ) s → ∀ ε : ℝ, 0 < ε →
        ∃ g ∈ D, ∀ x, |g x - f x| ≤ ε ∧ |deriv g x - deriv f x| ≤ ε := by
  let S := {f : ℝ → ℝ // TestFn A f ∧ tsupport f ⊆ Set.Ioo (r : ℝ) s}
  let I := Set.Icc (-(A : ℝ)) A
  let J : S → C(I, ℝ) × C(I, ℝ) := fun f =>
    (⟨fun x => f.1 x, f.2.1.1.continuous.comp continuous_subtype_val⟩,
      ⟨fun x => deriv f.1 x,
        (f.2.1.1.continuous_deriv (by norm_num)).comp continuous_subtype_val⟩)
  obtain ⟨D, hD, h⟩ := exists_countable_close J
  refine ⟨Subtype.val '' D, hD.image _, ?_, fun f hf hfs ε hε => ?_⟩
  · rintro _ ⟨g, _, rfl⟩
    exact g.2
  obtain ⟨g, hg, hd⟩ := h ⟨f, hf, hfs⟩ ε hε
  refine ⟨g.1, Set.mem_image_of_mem _ hg, fun x => ?_⟩
  by_cases hx : x ∈ I
  · rw [Prod.dist_eq, max_lt_iff] at hd
    exact ⟨(ContinuousMap.dist_apply_le_dist ⟨x, hx⟩).trans hd.1.le,
      (ContinuousMap.dist_apply_le_dist ⟨x, hx⟩).trans hd.2.le⟩
  · have h1 := eq_zero_outside g.2.1 hx
    have h2 := eq_zero_outside hf hx
    rw [h1.1, h1.2, h2.1, h2.2]
    simpa using hε.le

theorem DenseTests_holds : DenseTests := by
  intro A _
  choose D hD hmem happ using exists_countable_tests A
  set F : Set (ℝ → ℝ) := insert 0 (⋃ r : ℚ, ⋃ s : ℚ, D r s) with hF
  have hFc : F.Countable :=
    (Set.countable_iUnion fun r => Set.countable_iUnion fun s => hD r s).insert 0
  obtain ⟨Φ, hΦ⟩ := hFc.exists_eq_range (Set.insert_nonempty _ _)
  have hin : ∀ g ∈ F, ∃ i, Φ i = g := fun g hg => by rwa [hΦ] at hg
  refine ⟨Φ, fun i => ?_, fun f hf c d hcd ε hε => ?_⟩
  · have hi : Φ i ∈ F := hΦ ▸ Set.mem_range_self i
    rcases Set.mem_insert_iff.1 hi with h | h
    · exact h ▸ testFn_zero A
    · obtain ⟨r, s, h⟩ := Set.mem_iUnion₂.1 h
      exact (hmem r s _ h).1
  rcases (tsupport f).eq_empty_or_nonempty with h0 | h0
  · have hf0 : f = 0 := tsupport_eq_empty_iff.1 h0
    obtain ⟨i, hi⟩ := hin 0 (Set.mem_insert _ _)
    refine ⟨i, ?_, fun x => ?_⟩
    · rw [hi, ← hf0, h0]
      exact Set.empty_subset _
    · rw [hi, hf0]
      simpa using hε.le
  have hK : IsCompact (tsupport f) := hf.2.1
  obtain ⟨r, hcr, hrm⟩ := exists_rat_btwn (hcd (hK.sInf_mem h0)).1
  obtain ⟨s, hMs, hsd⟩ := exists_rat_btwn (hcd (hK.sSup_mem h0)).2
  have hfs : tsupport f ⊆ Set.Ioo (r : ℝ) s := fun x hx =>
    ⟨hrm.trans_le (csInf_le hK.bddBelow hx), (le_csSup hK.bddAbove hx).trans_lt hMs⟩
  obtain ⟨g, hg, hclose⟩ := happ r s f hf hfs ε hε
  obtain ⟨i, hi⟩ := hin g (Set.mem_insert_of_mem _ (Set.mem_iUnion₂.2 ⟨r, s, hg⟩))
  refine ⟨i, ?_, hi ▸ hclose⟩
  rw [hi]
  exact (hmem r s g hg).2.trans (Set.Ioo_subset_Ioo hcr.le hsd.le)

end ArwPaired
