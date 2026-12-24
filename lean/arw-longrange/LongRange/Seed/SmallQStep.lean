/-
`q_z` is small near `(s, 1, 0)`: at most `2 ^ h` pending visits each start a tree which is near a
critical binary tree for a fixed number of steps, since a visit finds an earlier site with
probability at most a multiple of `δ`.

Text: line 150.
-/
import LongRange.Seed.SmallQIter
import LongRange.Tree.RealOps

open Filter
open scoped Topology

namespace ArwLongrange
namespace StageB

open SmallQ TorusLimit OrderAux

theorem SmallQStep_holds : SmallQStep := by
  intro hO hE h hh lam hlam η hη
  have hs0 : 0 < sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf
    exact (div_lt_one (by positivity)).2 (by linarith)
  set s := sOf lam with hsdef
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.le, hs1.le⟩
  have hu : 0 < 1 - s := sub_pos.2 hs1
  have hsu : 0 < s * (1 - s) := mul_pos hs0 hu
  set W : ℝ := 2 ^ h * 2 with hW
  have hW0 : 0 < W := by positivity
  -- the number of steps
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * W / (η * (s * (1 - s))))
  have hx : (SmallQ.yStep s s 1)^[n] 1 < η / (2 * W) := by
    refine (crit_le hs n).trans_lt ?_
    have h1 : 2 * W < n * (η * (s * (1 - s))) := (div_lt_iff₀ (mul_pos hη hsu)).1 hn
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- the parameters near `(s, 1)`
  have cont : Continuous fun w : ℝ × ℝ => (SmallQ.yStep s w.1 w.2)^[n] 1 := by
    have : ∀ k, Continuous fun w : ℝ × ℝ => (SmallQ.yStep s w.1 w.2)^[k] 1 := by
      intro k
      induction k with
      | zero => exact continuous_const
      | succ k ih =>
        simp only [Function.iterate_succ_apply']
        unfold SmallQ.yStep
        fun_prop
    exact this n
  obtain ⟨ε, hε, near⟩ := Metric.eventually_nhds_iff.1
    ((cont.tendsto (s, 1)).eventually (gt_mem_nhds hx))
  set ρ := min (ε / 2) (min s (1 - s)) with hρ
  have hρ0 : 0 < ρ := lt_min (half_pos hε) (lt_min hs0 hu)
  set C : ℝ := 2 ^ h * 2 ^ (h + 1) * (2 * 4320 ^ (2 ^ h)) with hC
  have hC0 : 0 < C := by positivity
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  refine ⟨η / (4 * 2 ^ n * C), ρ, η / (4 * 2 ^ n * W), by positivity, hρ0, by positivity, ?_⟩
  intro G _ _ P δ hP hδ r p hr hp z hz t
  have hρs : ρ ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have hρu : ρ ≤ 1 - s := (min_le_right _ _).trans (min_le_right _ _)
  have hr' := abs_le.1 hr
  have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hr'.1], by linarith [hr'.2]⟩
  have hp01 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
  have eqn := fun t : TState G h => (hE hO h hh G P δ hP s hs r hr01 p hp01 t).1 z hz.1
  set q := qz P s r p z with hqd
  have hq : ∀ t, q t ∈ Set.Icc (0 : ℝ) 1 := fun t => ⟨(eqn t).1, (eqn t).2.1⟩
  have diff : ∀ t : TState G h, meanOp P s r p q t - pairOp P s r p q q t
      = visits P s r p (List.range' (2 ^ h) (2 ^ h)) (fun T => kidSum q T - pairKid q T)
          t.tree := fun t => by
    have b1 : ∀ T : ℕ → TCell G, ‖kidSum q T‖ ≤ 2 := fun T =>
      (norm_kidSum_le (𝕜 := ℝ) (B := 1) (fun u => by
        rw [Real.norm_of_nonneg (hq u).1]; exact (hq u).2) T).trans_eq one_add_one_eq_two
    have b2 : ∀ T : ℕ → TCell G, ‖pairKid q T‖ ≤ 2 := fun T =>
      (kids_order (fun u => (hq u).1) (fun _ => le_rfl) (fun u => (hq u).2) T).2.1.trans
        one_le_two
    exact (visits_sub hP hs hr01 hp01 _ b1 b2 _).symm
  have H : Small s r p := by
    refine ⟨hs, ?_, ?_⟩ <;> rw [Real.norm_eq_abs, abs_le]
    · exact ⟨by linarith [hr01.1], by linarith [hr01.2]⟩
    · exact ⟨by linarith [hp01.1], by linarith [hp01.2]⟩
  have D0 : ∀ t : TState G h, 0 ≤ visits P s r p (List.range' (2 ^ h) (2 ^ h))
      (fun T => kidSum q T - pairKid q T) t.tree := fun t =>
    visits_nonneg hP hs hr01 hp01 _ (fun T =>
      (kids_order (fun u => (hq u).1) (fun _ => le_rfl) (fun u => (hq u).2) T).2.2.1) _
  have step : ∀ t : TState G h, q t ≤ z * W
      + visits P s r p (List.range' (2 ^ h) (2 ^ h)) (fun T => kidSum q T - pairKid q T)
          t.tree := fun t => by
    have e1 : q t = 1 - Real.exp (-(z * frontier t))
        + Real.exp (-(z * frontier t)) * (meanOp P s r p q t - pairOp P s r p q q t) :=
      (eqn t).2.2.1
    rw [diff] at e1
    have hf : (frontier t : ℝ) ≤ W := by rw [hW]; exact_mod_cast frontier_le_two_pow t
    have h1 := Real.add_one_le_exp (-(z * frontier t))
    have h2 : Real.exp (-(z * frontier t)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hz.1 (Nat.cast_nonneg _)))
    have h3 := mul_le_of_le_one_left (D0 t) h2
    have h4 := mul_le_mul_of_nonneg_left hf hz.1
    linarith
  have eq0 : ∀ t : TState G h, frontier t = 0 → q t
      ≤ visits P s r p (List.range' (2 ^ h) (2 ^ h)) (fun T => kidSum q T - pairKid q T)
          t.tree := fun t ht => by
    have e1 : q t = 1 - Real.exp (-(z * frontier t))
        + Real.exp (-(z * frontier t)) * (meanOp P s r p q t - pairOp P s r p q q t) :=
      (eqn t).2.2.1
    rw [diff, ht, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, sub_self, zero_add,
      one_mul] at e1
    exact e1.le
  have main := (smallq_bound hh hP hs hr01 hp01 hq (mul_nonneg hz.1 hW0.le) step eq0 n).2 t
  have hy := (smallq_bound hh hP hs hr01 hp01 hq (mul_nonneg hz.1 hW0.le) step eq0 n).1
  set y := (SmallQ.yStep s r p)^[n] 1 with hyd
  -- the first term
  have hyle : y < η / (2 * W) := by
    refine near (y := (r, p)) ?_
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    have hρε : ρ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    refine ⟨hr.trans_lt hρε, lt_of_le_of_lt (abs_le.2 ⟨?_, ?_⟩) hρε⟩
    · linarith [hp.1]
    · linarith [hp.2]
  have g1 : SmallQ.surv y t ≤ η / 2 := by
    have h1 := one_add_mul_le_pow (a := -y) (by linarith [hy.2]) (frontier t)
    have hf : (frontier t : ℝ) ≤ W := by rw [hW]; exact_mod_cast frontier_le_two_pow t
    have h2 := mul_le_mul hf hyle.le hy.1 hW0.le
    have h3 : W * (η / (2 * W)) = η / 2 := by field_simp
    rw [← sub_eq_add_neg] at h1
    unfold SmallQ.surv
    linarith
  -- the errors
  have hδ0 : 0 ≤ δ := (hP.1 0).trans (hP.2.2 0)
  have g2 : (2 ^ n - 1) * (z * W + 2 ^ h * 2 ^ (h + 1) * δ * (2 * 4320 ^ (2 ^ h))) ≤ η / 2 := by
    have e1 : (2 : ℝ) ^ h * 2 ^ (h + 1) * δ * (2 * 4320 ^ (2 ^ h)) = C * δ := by rw [hC]; ring
    rw [e1]
    have h1 : z * W ≤ η / (4 * 2 ^ n) := by
      refine (mul_le_mul_of_nonneg_right hz.2 hW0.le).trans_eq ?_
      field_simp
    have h2 : C * δ ≤ η / (4 * 2 ^ n) := by
      refine (mul_le_mul_of_nonneg_left hδ hC0.le).trans_eq ?_
      field_simp
    have h3 : (2 : ℝ) ^ n * (η / (4 * 2 ^ n) + η / (4 * 2 ^ n)) = η / 2 := by
      field_simp
      ring
    refine le_trans ?_ h3.le
    have h4 : 0 ≤ z * W + C * δ := add_nonneg (mul_nonneg hz.1 hW0.le) (mul_nonneg hC0.le hδ0)
    exact mul_le_mul (sub_le_self _ zero_le_one) (add_le_add h1 h2) h4 h2n.le
  linarith

end StageB
end ArwLongrange
