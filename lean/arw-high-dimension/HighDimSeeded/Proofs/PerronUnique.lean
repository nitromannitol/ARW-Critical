/-
A nonnegative matrix has at most one eigenvalue with an eigenvector between `w / 2` and `2 w`: the
powers of the matrix preserve the comparison of the two eigenvectors.
-/
import HighDimSeeded.TailPieces

set_option autoImplicit false

open Filter Matrix
open scoped Topology

namespace ArwHighDim.Seeded

theorem PerronUniqueStmt_holds : PerronUniqueStmt := by
  intro S _ _ A w V V' γ γ' hA hw ⟨t, ht⟩ hV hV' hγ hγ' hAV hAV'
  have hwt : 0 < w t := lt_of_le_of_ne (hw t) (Ne.symm ht)
  have key : ∀ (U U' : S → ℝ) (g g' : ℝ), (∀ t, w t / 2 ≤ U t ∧ U t ≤ 2 * w t) →
      (∀ t, w t / 2 ≤ U' t ∧ U' t ≤ 2 * w t) → 0 < g → 0 < g' → A *ᵥ U = g • U →
      A *ᵥ U' = g' • U' → g ≤ g' := by
    intro U U' g g' hU hU' hg hg' h1 h2
    have hiter : ∀ (X : S → ℝ) (c : ℝ), A *ᵥ X = c • X → ∀ n : ℕ, A ^ n *ᵥ X = c ^ n • X := by
      intro X c hX n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ← mulVec_mulVec, hX, mulVec_smul, ih, smul_smul, ← pow_succ']
    have hpow : ∀ (n : ℕ) (i j : S), 0 ≤ (A ^ n) i j := by
      intro n
      induction n with
      | zero =>
        intro i j
        rw [pow_zero, one_apply]
        split_ifs <;> norm_num
      | succ n ih =>
        intro i j
        rw [pow_succ, mul_apply]
        exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hA k j)
    have hUt : 0 < U t := lt_of_lt_of_le (by linarith) (hU t).1
    have hbound : ∀ n : ℕ, (g / g') ^ n ≤ 4 * U' t / U t := by
      intro n
      have h3 : (A ^ n *ᵥ U) t ≤ (A ^ n *ᵥ ((4 : ℝ) • U')) t := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hpow n t j)
        show U j ≤ 4 * U' j
        linarith [(hU j).2, (hU' j).1]
      rw [mulVec_smul, hiter U g h1, hiter U' g' h2] at h3
      simp only [Pi.smul_apply, smul_eq_mul] at h3
      rw [div_pow, div_le_div_iff₀ (pow_pos hg' n) hUt]
      linarith
    by_contra hcon
    have h4 : 1 < g / g' := (one_lt_div hg').2 (not_le.1 hcon)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (4 * U' t / U t) h4
    exact absurd (hbound n) (not_le.2 hn)
  exact le_antisymm (key V' V γ' γ hV' hV hγ' hγ hAV' hAV)
    (key V V' γ γ' hV hV' hγ hγ' hAV hAV')

end ArwHighDim.Seeded
