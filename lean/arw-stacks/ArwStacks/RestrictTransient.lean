/-
The walk on a subset of the sites, killed on leaving it, ends if the walk on the whole set ends.
-/
import ArwStacks.Statements

open MeasureTheory Filter
open scoped Topology

namespace ArwStacks

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)]

namespace Restr

variable (net : Net V A) (S : Finset V)

omit [Fintype V] in
lemma P_nonneg (i j : V) : 0 ≤ net.P i j := by
  simp only [Net.P, Matrix.of_apply]
  exact Finset.sum_nonneg fun a _ => by split <;> simp

omit [Fintype V] in
lemma P_restrict (i j : S) : (net.restrict S).P i j = net.P i.1 j.1 := by
  simp only [Net.P, Matrix.of_apply, Net.restrict]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, hk, h'⟩ := Option.bind_eq_some_iff.1 h
    split at h'
    · rw [hk, ← Option.some_inj.1 h']
    · exact absurd h' (by simp)
  · simp [h, j.2]

lemma pow_nonneg' (n : ℕ) (i j : V) : 0 ≤ (net.P ^ n) i j := by
  induction n generalizing j with
  | zero => rw [pow_zero, Matrix.one_apply]; split <;> norm_num
  | succ n ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih k) (P_nonneg net k j)

lemma pow_restrict (n : ℕ) (i j : S) :
    0 ≤ ((net.restrict S).P ^ n) i j ∧ ((net.restrict S).P ^ n) i j ≤ (net.P ^ n) i.1 j.1 := by
  induction n generalizing j with
  | zero =>
      simp only [pow_zero, Matrix.one_apply, Subtype.ext_iff]
      split <;> norm_num
  | succ n ih =>
      have h0 : ∀ k : S, 0 ≤ (net.restrict S).P k j := fun k =>
        (P_restrict net S k j).symm ▸ P_nonneg net _ _
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      refine ⟨Finset.sum_nonneg fun k _ => mul_nonneg (ih k).1 (h0 k), ?_⟩
      calc ∑ k : S, ((net.restrict S).P ^ n) i k * (net.restrict S).P k j
          ≤ ∑ k : S, (net.P ^ n) i.1 k.1 * net.P k.1 j.1 :=
            Finset.sum_le_sum fun k _ => by
              rw [P_restrict]
              exact mul_le_mul_of_nonneg_right (ih k).2 (P_nonneg net _ _)
        _ = ∑ k ∈ S, (net.P ^ n) i.1 k * net.P k j.1 :=
            Finset.sum_coe_sort S fun k => (net.P ^ n) i.1 k * net.P k j.1
        _ ≤ ∑ k, (net.P ^ n) i.1 k * net.P k j.1 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun k _ _ => mul_nonneg (pow_nonneg' net n _ k) (P_nonneg net _ _)

end Restr

theorem RestrictTransient_holds : RestrictTransient (V := V) (A := A) := by
  intro net h S
  unfold Net.Transient at h ⊢
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have h1 := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h i.1) j.1
  exact squeeze_zero (fun n => (Restr.pow_restrict net S n i j).1)
    (fun n => (Restr.pow_restrict net S n i j).2) h1

end ArwStacks
