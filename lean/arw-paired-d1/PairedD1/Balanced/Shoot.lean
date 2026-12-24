/-
Lines 827-833: some shot ends near zero (`ShootStmt`).
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Balanced.Statements

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity
open scoped Topology ENNReal

namespace ArwHyper

/-- A walk from a negative to a positive value with increments at most `s` visits `[0, s]`. -/
theorem ShootStmt_visit (f : ℤ → ℤ) (a b s : ℤ) (hab : a ≤ b) (ha : f a < 0) (hb : 0 < f b)
    (hstep : ∀ j, a ≤ j → j < b → f (j + 1) - f j ≤ s) :
    ∃ j, a ≤ j ∧ j ≤ b ∧ 0 ≤ f j ∧ f j ≤ s := by
  by_contra hc
  have key : ∀ j, a ≤ j → j ≤ b → f j < 0 := by
    intro j hj
    induction j, hj using Int.leInduction with
    | base => exact fun _ => ha
    | succ j hj ih =>
      intro hle
      have h1 := ih (by omega)
      have h2 := hstep j hj (by omega)
      by_contra h3
      exact hc ⟨j + 1, by omega, hle, by omega, by omega⟩
  have := key b hab le_rfl
  omega

theorem ShootStmt_holds (𝓜 : Set Model) : ShootStmt 𝓜 := by
  intro hgood hend hgap htailS
  obtain ⟨c1, C1, hc1, hC1, hE⟩ := hend htailS
  refine ⟨min c1 1, C1 + 24, lt_min hc1 one_pos, by linarith, ?_⟩
  intro lam hlam n hn h h' hh t ht htn
  set s : ℕ := ⌊((n : ℝ) + 1) * t⌋₊ with hs
  set J : Finset ℤ := Finset.Ico (-(4 * (n : ℤ))) (4 * n) with hJ
  set A : Set LineEnv :=
    {ω | ¬ (shootEnd n (-(4 * n)) h h' ω < 0 ∧ 0 < shootEnd n (4 * n) h h' ω)} with hA
  set B : ℤ → Set LineEnv :=
    fun j => {ω | (s : ℤ) < shootEnd n (j + 1) h h' ω - shootEnd n j h h' ω} with hB
  have hsub : {ω | ¬ ∃ j : ℤ, |j| ≤ 4 * n ∧ |(shootEnd n j h h' ω : ℝ)| ≤ (C1 + 24) * (n + 1) * t}
      ⊆ A ∪ ⋃ j ∈ J, B j := by
    intro ω hω
    by_contra hc
    rw [Set.mem_union, not_or, Set.mem_iUnion₂] at hc
    obtain ⟨hcA, hcB⟩ := hc
    have hends := not_not.1 hcA
    have hstep : ∀ j : ℤ, -(4 * (n : ℤ)) ≤ j → j < 4 * n →
        shootEnd n (j + 1) h h' ω - shootEnd n j h h' ω ≤ (s : ℤ) := by
      intro j h1 h2
      by_contra h3
      exact hcB ⟨j, Finset.mem_Ico.2 ⟨h1, h2⟩, not_le.1 h3⟩
    obtain ⟨j, h1, h2, h3, h4⟩ := ShootStmt_visit (fun j => shootEnd n j h h' ω)
      (-(4 * n)) (4 * n) s (by omega) hends.1 hends.2 hstep
    refine hω ⟨j, abs_le.2 ⟨h1, h2⟩, ?_⟩
    have h5 : (0 : ℝ) ≤ (shootEnd n j h h' ω : ℝ) := by exact_mod_cast h3
    have h6 : (shootEnd n j h h' ω : ℝ) ≤ (s : ℝ) := by exact_mod_cast h4
    have h7 : (s : ℝ) ≤ ((n : ℝ) + 1) * t := Nat.floor_le (by positivity)
    rw [abs_of_nonneg h5, mul_assoc]
    exact h6.trans (h7.trans (le_mul_of_one_le_left (by positivity) (by linarith)))
  have hAle : lawLeft lam A ≤ ENNReal.ofReal (C1 * Real.exp (-(min c1 1 * t))) := by
    refine (hE lam hlam n hn h h' hh).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hC1.le
    exact mul_le_mul (min_le_left _ _) htn (by linarith) hc1.le
  have hpow : ((n : ℝ) / (n + 1)) ^ s ≤ 3 * Real.exp (-(min c1 1 * t)) := by
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    have h1 : (n : ℝ) / (n + 1) ≤ Real.exp (-(1 / (n + 1))) := by
      have := Real.add_one_le_exp (-(1 / ((n : ℝ) + 1)))
      have e : (n : ℝ) / (n + 1) = -(1 / (n + 1)) + 1 := by field_simp; ring
      rw [e]; exact this
    have h2 : ((n : ℝ) + 1) * t - 1 ≤ s := by
      have := Nat.lt_floor_add_one (((n : ℝ) + 1) * t)
      rw [← hs] at this
      linarith
    have h3 : t - 1 ≤ (s : ℝ) * (1 / (n + 1)) := by
      rw [mul_one_div, le_div_iff₀ hn1]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    refine (pow_le_pow_left₀ (by positivity) h1 s).trans ?_
    rw [← Real.exp_nat_mul]
    have h4 : (s : ℝ) * -(1 / (n + 1)) ≤ 1 + -(min c1 1 * t) := by
      have h5 : min c1 1 * t ≤ t := mul_le_of_le_one_left (by linarith) (min_le_right _ _)
      rw [mul_neg]; linarith
    refine (Real.exp_le_exp.2 h4).trans ?_
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Real.exp_pos _).le
  have hBle : ∀ j ∈ J, lawLeft lam (B j) ≤ ENNReal.ofReal (3 * Real.exp (-(min c1 1 * t))) :=
    fun j _ => ((hgap hgood lam hlam n j h h').2 s).trans (ENNReal.ofReal_le_ofReal hpow)
  have hcard : J.card = 8 * n := by
    rw [hJ, Int.card_Ico]; omega
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hAle ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum hBle))).trans ?_
  set x := Real.exp (-(min c1 1 * t)) with hx
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  rw [Finset.sum_const, hcard, ← ENNReal.ofReal_nsmul, ← ENNReal.ofReal_add
    (mul_nonneg hC1.le hx0) (by positivity), nsmul_eq_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  have h1 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  nlinarith [mul_nonneg (mul_nonneg hC1.le h1) hx0, mul_nonneg h1 hx0]

end ArwHyper
