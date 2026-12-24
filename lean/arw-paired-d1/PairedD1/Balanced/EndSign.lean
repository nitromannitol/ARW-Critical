/-
Line 831: at the two ends `j = -4n` and `j = 4n` the last difference has the
sign of its deterministic value, except with exponentially small probability.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Balanced.Statements
import PairedD1.LimitFamily.Basics

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- The changes of source add at most `n ^ 2` to the deterministic path. -/
private lemma EndSignStmt_traj (h h' : ℤ → ℤ) (hk : ∀ l, |h' l - h l| ≤ 1) (j : ℤ) (n i : ℕ)
    (hi : i ≤ n) : |traj h h' 0 j j i - (j + i * j)| ≤ (n : ℤ) ^ 2 := by
  have e : traj h h' 0 j j i - (j + i * j)
      = -∑ k ∈ Finset.Ioc 0 i, ∑ s ∈ Finset.Ioc (0 : ℤ) (0 + k), (h' s - h s) := by
    simp only [traj, fluxAt, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ioc,
      Nat.sub_zero, nsmul_eq_mul]
    ring
  rw [e, abs_neg]
  have h1 : ∀ k ∈ Finset.Ioc 0 i,
      |∑ s ∈ Finset.Ioc (0 : ℤ) (0 + k), (h' s - h s)| ≤ (n : ℤ) := by
    intro k hk'
    have hkn : k ≤ n := (Finset.mem_Ioc.1 hk').2.trans hi
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun s _ => hk s).trans ?_
    simp only [Finset.sum_const, Int.card_Ioc, nsmul_eq_mul, mul_one, zero_add, sub_zero,
      Int.toNat_natCast]
    exact_mod_cast hkn
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h1).trans ?_)
  simp only [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
  rw [sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)

theorem EndSignStmt_holds (𝓜 : Set Model) : EndSignStmt 𝓜 := by
  intro hST
  obtain ⟨C, hC, hST⟩ := hST
  set ε : ℝ := min (1 / C) (1 / (9 * C ^ 2)) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : C * ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (min_le_left (1 / C) (1 / (9 * C ^ 2))) hC.le
    rwa [mul_one_div_cancel hC.ne'] at this
  have hε2 : 9 * C ^ 2 * ε ≤ 1 := by
    have h9 : (0 : ℝ) < 9 * C ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left (min_le_right (1 / C) (1 / (9 * C ^ 2))) h9.le
    rwa [mul_one_div_cancel h9.ne'] at this
  refine ⟨ε, 4, hε0, by norm_num, ?_⟩
  intro lam hlam n hn h h' hk
  by_cases hsmall : ε * n < 1
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    have h1 : Real.exp (-1) ≤ Real.exp (-(ε * n)) := Real.exp_le_exp.2 (by linarith)
    have h2 : (1 : ℝ) ≤ 4 * Real.exp (-1) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos 1), one_mul]
      exact Real.exp_one_lt_d9.le.trans (by norm_num)
    linarith
  rw [not_lt] at hsmall
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by positivity
  -- the deviation allowed at `t = ε n` stays below `3 n ^ 2`
  have hdev : C * (Real.sqrt (n * (ε * n) * (9 * (n : ℝ) ^ 2)) + n * (ε * n))
      ≤ 3 * (n : ℝ) ^ 2 := by
    have h1 : Real.sqrt (n * (ε * n) * (9 * (n : ℝ) ^ 2)) ≤ (n : ℝ) ^ 2 / C := by
      rw [Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right hε2 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 4)
      nlinarith [this]
    have h2 := mul_le_mul_of_nonneg_left h1 hC.le
    rw [mul_div_cancel₀ _ hC.ne'] at h2
    have h3 := mul_le_mul_of_nonneg_right hε1 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
    nlinarith [h2, h3, sq_nonneg (n : ℝ)]
  have key : ∀ j : ℤ, |j| = 4 * n →
      lawLeft lam {ω | ∃ i ≤ n, C * (Real.sqrt (n * (ε * n) * (9 * (n : ℝ) ^ 2)) + n * (ε * n))
          < |(dlt h h' 0 j j ω i : ℝ) - traj h h' 0 j j i|}
        ≤ ENNReal.ofReal (2 * Real.exp (-(ε * n))) := by
    intro j hj
    refine hST lam hlam h h' 0 n j j _ (fun i hi => ?_) _ hsmall
    have h1 := EndSignStmt_traj h h' hk j n i hi
    have h2 : |j + (i : ℤ) * j| ≤ 4 * n * (n + 1) := by
      have e : j + (i : ℤ) * j = (i + 1) * j := by ring
      rw [e, abs_mul, hj, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (i : ℤ) + 1)]
      have : (i : ℤ) ≤ n := by exact_mod_cast hi
      nlinarith
    have h3 : |traj h h' 0 j j i| ≤ 9 * (n : ℤ) ^ 2 := by
      have e : traj h h' 0 j j i = (traj h h' 0 j j i - (j + i * j)) + (j + i * j) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
      have : (1 : ℤ) ≤ n := by exact_mod_cast hn
      nlinarith
    exact_mod_cast h3
  have hsub : {ω | ¬ (shootEnd n (-(4 * n)) h h' ω < 0 ∧ 0 < shootEnd n (4 * n) h h' ω)}
      ⊆ {ω | ∃ i ≤ n, C * (Real.sqrt (n * (ε * n) * (9 * (n : ℝ) ^ 2)) + n * (ε * n))
          < |(dlt h h' 0 (4 * n) (4 * n) ω i : ℝ) - traj h h' 0 (4 * n) (4 * n) i|}
        ∪ {ω | ∃ i ≤ n, C * (Real.sqrt (n * (ε * n) * (9 * (n : ℝ) ^ 2)) + n * (ε * n))
          < |(dlt h h' 0 (-(4 * n)) (-(4 * n)) ω i : ℝ)
              - traj h h' 0 (-(4 * n)) (-(4 * n)) i|} := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hc
    refine hω ?_
    have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
    constructor
    · have h1 := (hc.2 n le_rfl).trans hdev
      have h2 := (abs_le.1 (EndSignStmt_traj h h' hk (-(4 * n)) n n le_rfl)).2
      have h3 : traj h h' 0 (-(4 * n)) (-(4 * n)) n < -(3 * (n : ℤ) ^ 2) := by nlinarith
      have h4 : (traj h h' 0 (-(4 * n)) (-(4 * n)) n : ℝ) < -(3 * (n : ℝ) ^ 2) := by
        exact_mod_cast h3
      have h5 := (abs_le.1 h1).2
      have h6 : (dlt h h' 0 (-(4 * n)) (-(4 * n)) ω n : ℝ) < 0 := by linarith
      unfold shootEnd
      exact_mod_cast h6
    · have h1 := (hc.1 n le_rfl).trans hdev
      have h2 := (abs_le.1 (EndSignStmt_traj h h' hk (4 * n) n n le_rfl)).1
      have h3 : 3 * (n : ℤ) ^ 2 < traj h h' 0 (4 * n) (4 * n) n := by nlinarith
      have h4 : 3 * (n : ℝ) ^ 2 < (traj h h' 0 (4 * n) (4 * n) n : ℝ) := by exact_mod_cast h3
      have h5 := (abs_le.1 h1).1
      have h6 : (0 : ℝ) < (dlt h h' 0 (4 * n) (4 * n) ω n : ℝ) := by linarith
      unfold shootEnd
      exact_mod_cast h6
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (key (4 * n) (abs_of_nonneg (by positivity)))
    (key (-(4 * n)) (by rw [abs_neg]; exact abs_of_nonneg (by positivity)))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end ArwHyper

#print axioms ArwHyper.EndSignStmt_holds
