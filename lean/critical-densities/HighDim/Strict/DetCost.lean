/-
The cost of the conditioning (`eq:detcost`): `-log det (1 - W_V) ≤ |V| log 2 / d`.  Only even
powers of `W_V` have a trace, and among the words of axes of even length at most a share `1/d`
use every axis an even number of times.
Lines of the text: l.239-243 of driven.tex.
-/
import HighDim.Strict.Pieces

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim.Strict

open ArwHighDim.LoopAux

/-- The bound of one term of even length. -/
private lemma DetCost_term {d : ℕ} (hd : 1 ≤ d) (V : Finset (Site d)) (k : ℕ) :
    term d V (2 * k + 1) ≤ V.card / (d : ℝ) *
      (((k + 1).centralBinom : ℝ) / 4 ^ (k + 1) / (2 * (k + 1))) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hshare : ((evenW d (2 * (k + 1))).card : ℝ) / (d : ℝ) ^ (2 * (k + 1)) ≤ 1 / d := by
    refine (share_anti hd (Nat.le_add_left 1 k)).trans ?_
    have h := card_even_le 1 hd
    have h' : ((evenW d (2 * 1)).card : ℝ) ≤ d := by
      exact_mod_cast h.trans (by simp)
    rw [div_le_div_iff₀ (by positivity) hd0, one_mul, mul_one, sq]
    exact mul_le_mul_of_nonneg_right h' hd0.le
  have htr : (walkM d V ^ (2 * (k + 1))).trace ≤ V.card * (1 / d * ub (k + 1)) :=
    (trace_even d V (k + 1)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hshare (ub_nonneg _)) (Nat.cast_nonneg _))
  have h2 : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
  have h3 : (((2 * k + 1 : ℕ) : ℝ) + 1) = 2 * ((k : ℝ) + 1) := by push_cast; ring
  rw [term, h2, h3]
  refine (div_le_div_of_nonneg_right htr (by positivity)).trans (le_of_eq ?_)
  unfold ub
  ring

theorem DetCost_holds : DetCost := by
  intro s9 d hd V
  obtain ⟨C, hC⟩ := LoopBound_holds 0
  obtain ⟨-, -, hlog, -⟩ := hC d hd V
  have h : (∑' n : ℕ, term d V n) ≤ V.card * (Real.log 2 / d) := by
    have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (2 * N), term d V n
        ≤ V.card / (d : ℝ) * ∑ k ∈ Finset.range N,
          ((k + 1).centralBinom : ℝ) / 4 ^ (k + 1) / (2 * (k + 1)) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        have h0 : term d V (2 * N) = 0 := by
          rw [term, trace_odd d V ⟨N, rfl⟩, zero_div]
        rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ,
          Finset.sum_range_succ, h0, add_zero, Finset.sum_range_succ _ N, mul_add]
        exact add_le_add ih (DetCost_term hd V N)
    refine Real.tsum_le_of_sum_range_le (term_nonneg d V) fun N => ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.2 (show N ≤ 2 * N by omega))
      (fun n _ _ => term_nonneg d V n)).trans ((hpart N).trans ?_)
    refine (mul_le_mul_of_nonneg_left (s9 N) (by positivity)).trans (le_of_eq ?_)
    ring
  rw [hlog, neg_neg]
  exact h

end ArwHighDim.Strict

