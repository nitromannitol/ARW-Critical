/-
Interpolation in the retention probability (line 294 of the text): a function which is close to a
Laurent polynomial of bounded degrees on `[1/16, 1]` and small on `[1/16, 1/8]` is small at `1`.
The polynomial is read off its values at `K + 1` fixed points of the small interval.
-/
import LongRange.StageBEnd

open Polynomial

namespace ArwLongrange
namespace Forest

/-- The nodes: `K + 1` equally spaced points of `[1/16, 1/8)`. -/
private noncomputable def node (K i : ℕ) : ℝ := 1 / 16 + (i : ℝ) / (16 * ((K : ℝ) + 1))

private lemma node_mem {K i : ℕ} (hi : i ∈ Finset.range (K + 1)) :
    node K i ∈ Set.Icc (1 / 16 : ℝ) (1 / 8) := by
  have hiK : (i : ℝ) ≤ K := by
    exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hK : (0 : ℝ) < 16 * ((K : ℝ) + 1) := by positivity
  have h1 : (i : ℝ) / (16 * ((K : ℝ) + 1)) ≤ 1 / 16 := by
    rw [div_le_iff₀ hK]; linarith
  have h0 : (0 : ℝ) ≤ (i : ℝ) / (16 * ((K : ℝ) + 1)) := by positivity
  unfold node
  exact ⟨by linarith, by linarith⟩

private lemma node_injOn (K : ℕ) : Set.InjOn (node K) (Finset.range (K + 1)) := by
  intro a _ b _ hab
  have hK : (16 * ((K : ℝ) + 1)) ≠ 0 := by positivity
  have h : (a : ℝ) / (16 * ((K : ℝ) + 1)) = (b : ℝ) / (16 * ((K : ℝ) + 1)) := by
    unfold node at hab; linarith
  rw [div_left_inj' hK] at h
  exact_mod_cast h

theorem InterpolatePiece_holds : InterpolatePiece := by
  intro K M
  set Λ : ℝ := ∑ i ∈ Finset.range (K + 1),
    |(Lagrange.basis (Finset.range (K + 1)) (node K) i).eval 1| with hΛ
  have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨2 * Λ + 1, by linarith, ?_⟩
  intro F Q η hQ hη hF hsmall
  have hnode : ∀ i ∈ Finset.range (K + 1), |Q.eval (node K i)| ≤ 2 * η := by
    intro i hi
    have hx := node_mem hi
    set x := node K i
    have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx.1
    have hx1 : x ≤ 1 := hx.2.trans (by norm_num)
    have hxM : (0 : ℝ) < x ^ M := pow_pos hx0 M
    have h1 := hF x ⟨hx.1, hx1⟩
    have h2 := hsmall x hx
    have h3 : |Q.eval x / x ^ M| ≤ 2 * η := by
      have := abs_sub_abs_le_abs_sub (Q.eval x / x ^ M) (F x)
      rw [abs_sub_comm] at this
      linarith
    rw [abs_div, abs_of_pos hxM, div_le_iff₀ hxM] at h3
    have h4 : x ^ M ≤ 1 := pow_le_one₀ hx0.le hx1
    exact h3.trans (mul_le_of_le_one_right (by linarith) h4)
  have hdeg : Q.degree < (Finset.range (K + 1)).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hQ)
  have hQ1 : Q.eval 1 = ∑ i ∈ Finset.range (K + 1),
      Q.eval (node K i) * (Lagrange.basis (Finset.range (K + 1)) (node K) i).eval 1 := by
    conv_lhs => rw [Lagrange.eq_interpolate (node_injOn K) hdeg]
    rw [Lagrange.interpolate_apply, eval_finsetSum]
    simp only [eval_mul, eval_C]
  have hQ1' : |Q.eval 1| ≤ 2 * η * Λ := by
    rw [hQ1, hΛ, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hnode i hi) (abs_nonneg _)
  have h1 := hF 1 ⟨by norm_num, le_rfl⟩
  rw [one_pow, div_one] at h1
  have h2 := abs_sub_abs_le_abs_sub (F 1) (Q.eval 1)
  nlinarith

end Forest
end ArwLongrange
