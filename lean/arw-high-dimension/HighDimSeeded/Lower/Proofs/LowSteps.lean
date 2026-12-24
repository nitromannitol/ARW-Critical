/-
After at most two releases a set of two or more sites of a coefficient is the root and one other
site: a release adds its own site to the held set, and the free operations add none.
-/
import HighDimSeeded.Lower.Cuts.Kern

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-- After one release the held set is the root, and the flags lie in it. -/
private lemma low_one (lam r p : ℝ) (b₀ : ℕ) (v : Torus d n) (t' : Term d n)
    (h : Phi lam r p b₀ v 1 t' ≠ 0) : t'.1 = {v} ∧ t'.2.1 ⊆ t'.1 := by
  simp only [Phi, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at h
  unfold Next at h
  rw [ite_eq_left (Finset.singleton_nonempty v), Finset.sum_singleton, Finset.card_singleton,
    Nat.cast_one, div_one] at h
  unfold K1 at h
  split at h
  · rename_i hc
    exact ⟨hc.1.trans (insert_empty_eq v), hc.2.1⟩
  · exact absurd rfl h

/-- After two releases the flags lie in a set of the root and one other site. -/
private lemma low_two (free : FreeStmt) (lam r p : ℝ) (b₀ : ℕ) (v : Torus d n) (t' : Term d n)
    (h : Phi lam r p b₀ v 2 t' ≠ 0) : ∃ j, t'.2.1 ⊆ {v, j} := by
  rw [Phi] at h
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hS, hF⟩ := low_one lam r p b₀ v t (left_ne_zero_of_mul ht)
  have hN := right_ne_zero_of_mul ht
  unfold Next at hN
  split at hN
  · obtain ⟨j, -, hj⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (fun h0 => hN (by rw [h0, zero_div]))
    unfold K1 at hj
    split at hj
    · rename_i hc
      refine ⟨j, hc.2.1.trans ?_⟩
      rw [hc.1, hS, Finset.pair_comm]
    · exact absurd rfl hj
  · obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hN
    obtain ⟨_, _, hK⟩ := free 1
    have hx1 := ((hK d n t.1 t.2.1 hF (by rw [hS, Finset.card_singleton])).1 x
      (left_ne_zero_of_mul hx)).1
    have hx2 := right_ne_zero_of_mul hx
    unfold K2 at hx2
    split at hx2
    · rename_i hc
      refine ⟨v, hc.2.1.trans ?_⟩
      rw [hc.1]
      refine hx1.trans ?_
      rw [hS]
      exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)
    · exact absurd rfl hx2

theorem LowStepsStmt_holds : LowStepsStmt := by
  intro free d n lam r p b₀ v A hA
  -- a coefficient which does not vanish comes from a term with flags `A` and no centred bit
  have key : ∀ k, aC lam r p b₀ v k A ≠ 0 →
      ∃ t : Term d n, t.2.2 = ∅ ∧ t.2.1 = A ∧ Phi lam r p b₀ v k t ≠ 0 := by
    intro k h
    obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    split at ht
    · rename_i hc
      exact ⟨t, hc.1, hc.2, ht⟩
    · exact absurd rfl ht
  refine ⟨?_, ?_, fun h => ?_⟩
  · by_contra h
    obtain ⟨t, hC, -, ht⟩ := key 0 h
    simp only [Phi] at ht
    split at ht
    · rename_i he
      rw [he] at hC
      exact Finset.singleton_ne_empty v hC
    · exact ht rfl
  · by_contra h
    obtain ⟨t, -, rfl, ht⟩ := key 1 h
    obtain ⟨hS, hF⟩ := low_one lam r p b₀ v t ht
    have := Finset.card_le_card (hS ▸ hF)
    rw [Finset.card_singleton] at this
    omega
  · obtain ⟨t, -, rfl, ht⟩ := key 2 h
    obtain ⟨j, hj⟩ := low_two free lam r p b₀ v t ht
    have h2 : ({v, j} : Finset (Torus d n)).card ≤ 2 := Finset.card_le_two
    have he := Finset.eq_of_subset_of_card_le hj (h2.trans hA)
    refine ⟨?_, le_antisymm ((Finset.card_le_card hj).trans h2) hA⟩
    rw [he]
    exact Finset.mem_insert_self _ _

#print axioms LowStepsStmt_holds

end ArwHighDim.Seeded.Lower.LowerCut
