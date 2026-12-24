import HyperuniformD1.Balanced.Statements
import ArwStacks.CountCocycle
import ArwStacks.LeastSolves
import ArwStacks.ShiftsPreserve

/-! Counts of left and right jumps in a stack, and the index of a given left jump. -/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- A left jump is determined by its number. -/
lemma leftJump_unique (e : ℤ → Bool) {q q' : ℤ} (h : e q = false) (h' : e q' = false)
    (hc : count e {false} q = count e {false} q') : q = q' := by
  have key : ∀ a b : ℤ, a < b → e b = false → count e {false} a < count e {false} b := by
    intro a b hab hb
    have h1 := Compare.count_succ e {false} (b - 1)
    rw [sub_add_cancel] at h1
    rw [ite_eq_left (show e b ∈ ({false} : Set Bool) from hb)] at h1
    have h2 := Least.count_mono e {false} (show a ≤ b - 1 by omega)
    omega
  rcases lt_trichotomy q q' with hlt | heq | hgt
  · have := key q q' hlt h'
    omega
  · exact heq
  · have := key q' q hgt h
    omega

lemma leftIdx_eq_of_count {e : ℤ → Bool} {δ q : ℤ} (h : e q = false)
    (hc : count e {false} q = δ) : leftIdx e δ = q := by
  have hq : ∃ q : ℤ, e q = false ∧ count e {false} q = δ := ⟨q, h, hc⟩
  unfold leftIdx
  rw [dite_eq_left hq]
  exact leftJump_unique e hq.choose_spec.1 h (hq.choose_spec.2.trans hc.symm)

lemma leftIdx_eq_iff (e : ℤ → Bool) (δ q : ℤ) :
    leftIdx e δ = q ↔ (e q = false ∧ count e {false} q = δ) ∨
      (q = 0 ∧ ¬ ∃ q : ℤ, e q = false ∧ count e {false} q = δ) := by
  by_cases hq : ∃ q : ℤ, e q = false ∧ count e {false} q = δ
  · obtain ⟨q0, h0, hc⟩ := hq
    rw [leftIdx_eq_of_count h0 hc]
    constructor
    · rintro rfl
      exact Or.inl ⟨h0, hc⟩
    · rintro (⟨h, hc'⟩ | ⟨-, hn⟩)
      · exact leftJump_unique e h0 h (hc.trans hc'.symm)
      · exact absurd ⟨q0, h0, hc⟩ hn
  · have h0 : leftIdx e δ = 0 := by
      unfold leftIdx
      rw [dite_eq_right hq]
    rw [h0]
    constructor
    · rintro rfl
      exact Or.inr ⟨rfl, hq⟩
    · rintro (h | ⟨h, -⟩)
      · exact absurd ⟨q, h⟩ hq
      · exact h.symm

lemma measurable_count_false (q : ℤ) : Measurable fun e : ℤ → Bool => count e {false} q := by
  unfold count
  refine (Finset.measurable_sum (Finset.Ioc 0 q) fun k _ => ?_).sub
    (Finset.measurable_sum (Finset.Ioc q 0) fun k _ => ?_)
  all_goals
    exact Measurable.ite (measurable_pi_apply (X := fun _ : ℤ => Bool) k
      (measurableSet_singleton false)) measurable_const measurable_const

lemma measurableSet_leftJump (δ q : ℤ) :
    MeasurableSet {e : ℤ → Bool | e q = false ∧ count e {false} q = δ} :=
  (measurable_pi_apply (X := fun _ : ℤ => Bool) q (measurableSet_singleton false)).inter
    (measurable_count_false q (measurableSet_singleton δ))

lemma measurable_leftIdx (δ : ℤ) : Measurable fun e : ℤ → Bool => leftIdx e δ := by
  refine measurable_to_countable' fun q => ?_
  have h : (fun e : ℤ → Bool => leftIdx e δ) ⁻¹' {q}
      = {e | e q = false ∧ count e {false} q = δ} ∪
        {e | q = 0 ∧ ¬ ∃ q : ℤ, e q = false ∧ count e {false} q = δ} := by
    ext e
    exact leftIdx_eq_iff e δ q
  rw [h]
  refine (measurableSet_leftJump δ q).union ?_
  by_cases hq : q = 0
  · have h2 : {e : ℤ → Bool | q = 0 ∧ ¬ ∃ q : ℤ, e q = false ∧ count e {false} q = δ}
        = (⋃ q : ℤ, {e | e q = false ∧ count e {false} q = δ})ᶜ := by
      ext e
      simp [hq]
    rw [h2]
    exact (MeasurableSet.iUnion fun q => measurableSet_leftJump δ q).compl
  · have h2 : {e : ℤ → Bool | q = 0 ∧ ¬ ∃ q : ℤ, e q = false ∧ count e {false} q = δ} = ∅ := by
      ext e
      simp [hq]
    rw [h2]
    exact MeasurableSet.empty

/-- Every step is a left jump or a right jump. -/
lemma count_false_add_count_true (e : ℤ → Bool) (q : ℤ) : count e {false} q + count e {true} q = q
    := by
  classical
  have h : ∀ s : Finset ℤ, ((∑ k ∈ s, if e k = false then (1 : ℤ) else 0)
      + ∑ k ∈ s, if e k = true then (1 : ℤ) else 0) = s.card := by
    intro s
    rw [← Finset.sum_add_distrib, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases e k <;> simp
  have h1 := h (Finset.Ioc 0 q)
  have h2 := h (Finset.Ioc q 0)
  rw [Int.card_Ioc] at h1 h2
  simp only [count, Set.mem_singleton_iff]
  omega

lemma monotone_count (s : ℤ → Bool) (S : Set Bool) : Monotone (count s S) := by
  classical
  refine monotone_int_of_le_succ fun n => ?_
  unfold ArwStacks.count
  rcases le_or_gt 0 n with h | h
  · rw [Finset.Ioc_eq_empty (by omega : ¬ n < 0), Finset.Ioc_eq_empty (by omega : ¬ n + 1 < 0),
      ← Finset.insert_Ioc_right_eq_Ioc_add_one h, Finset.sum_insert (by simp)]
    split_ifs <;> simp
  · rw [Finset.Ioc_eq_empty (by omega : ¬ 0 < n), Finset.Ioc_eq_empty (by omega : ¬ 0 < n + 1),
      ← Finset.insert_Ioc_add_one_left_eq_Ioc h, Finset.sum_insert (by simp)]
    split_ifs <;> omega

lemma count_shift_site (s : ℤ → Bool) (S : Set Bool) (a b : ℤ) :
    count (fun k => s (a + k)) S b = count s S (a + b) - count s S a := by
  rw [CountCocycle_holds.{0} s S a b]
  ring

end ArwHyper
