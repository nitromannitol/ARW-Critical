/-
`CentreLimit` (l.695 of paired.tex, 354946d6395c): the numbers `k n` of the count
bound satisfy `k n / n → ρ`. Both `t:dens` and the count bound concentrate the number of particles,
so for large `n` there is a pattern on which both hold.
-/
import PairedD1.Tails.Statements

open Filter ArwMonotonicity ArwDensity ArwHyper ArwPoint ArwThermodynamic.Sandpile
open scoped Topology Classical

namespace ArwPaired

private lemma meet_two {V : Type*} [Fintype V] (p : V → ℝ) (h0 : ∀ y, 0 ≤ p y) (h1 : ∑ y, p y = 1)
    {A B : V → Prop} [DecidablePred A] [DecidablePred B]
    (h : ∑ y ∈ Finset.univ.filter A, p y + ∑ y ∈ Finset.univ.filter B, p y < 1) :
    ∃ y, ¬ A y ∧ ¬ B y := by
  by_contra hc
  have : ∑ y, p y ≤ ∑ y ∈ Finset.univ.filter A, p y + ∑ y ∈ Finset.univ.filter B, p y := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    have := h0 y
    by_cases hA : A y
    · by_cases hB : B y <;> simp [hA, hB, this]
    · have hB : B y := by_contra fun hB => hc ⟨y, hA, hB⟩
      simp [hA, hB]
  linarith

theorem CentreLimit_holds : CentreLimit := by
  intro chain dens b c C k hb hc hC hcount
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨c', C', hc', _, hd⟩ := dens (ε / 2) (by positivity)
  set t0 := max 1 (Real.log (2 * C) / c + 1) with ht0def
  have ht0 : 1 ≤ t0 := le_max_left _ _
  have hsmall : C * Real.exp (-(c * t0)) < 1 / 2 := by
    have h4 : Real.log (2 * C) < c * t0 := by
      have h1 : Real.log (2 * C) / c + 1 ≤ t0 := le_max_right _ _
      have h2 := mul_le_mul_of_nonneg_left h1 hc.le
      rw [mul_add, mul_div_cancel₀ _ hc.ne'] at h2
      linarith
    have h3 : Real.exp (-(c * t0)) < Real.exp (-Real.log (2 * C)) := Real.exp_lt_exp.2 (by linarith)
    rw [Real.exp_neg (Real.log _), Real.exp_log (by positivity)] at h3
    calc C * Real.exp (-(c * t0)) < C * (2 * C)⁻¹ := mul_lt_mul_of_pos_left h3 hC
      _ = 1 / 2 := by field_simp
  have h1 : Tendsto (fun n : ℕ => C' * Real.exp (-(c' * n))) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => c' * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hc'
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp this).const_mul C'
  have h2 : Tendsto (fun n : ℕ => t0 * (n : ℝ) ^ (b - 1)) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => x ^ (-(1 - b))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by linarith)
    have := (h.comp tendsto_natCast_atTop_atTop).const_mul t0
    simpa [neg_sub, Function.comp_def] using this
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).and
      ((h2.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))).and
        (eventually_ge_atTop 1)))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨e1, e2, hn1⟩ := hN n hn
  obtain ⟨p, hp, -⟩ := chain n hn1
  have A := hcount n hn1 p hp t0 ht0
  have B := hd n hn1 p hp
  unfold tailP at A B
  obtain ⟨y, hA, hB⟩ := meet_two p hp.1 hp.2.1
    (lt_of_le_of_lt (add_le_add A B) (by linarith))
  rw [not_lt] at hA hB
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set X : ℝ := (countIn (seg 1 n) (seg 1 n) y : ℝ)
  have h5 : |k n - (rhoCS 1 : ℝ) * n| ≤ t0 * (n : ℝ) ^ b + ε / 2 * n :=
    calc |k n - (rhoCS 1 : ℝ) * n| = |(X - (rhoCS 1 : ℝ) * n) - (X - k n)| := by congr 1; ring
      _ ≤ |X - (rhoCS 1 : ℝ) * n| + |X - k n| := abs_sub _ _
      _ ≤ _ := by linarith
  have h6 : t0 * (n : ℝ) ^ b = t0 * (n : ℝ) ^ (b - 1) * n := by
    rw [mul_assoc, ← Real.rpow_add_one hn0.ne', sub_add_cancel]
  have h7 : k n / n - (rhoCS 1 : ℝ) = (k n - (rhoCS 1 : ℝ) * n) / n := by field_simp
  rw [Real.dist_eq, h7, abs_div, abs_of_pos hn0, div_lt_iff₀ hn0]
  have := mul_lt_mul_of_pos_right e2 hn0
  linarith

end ArwPaired

#print axioms ArwPaired.CentreLimit_holds
