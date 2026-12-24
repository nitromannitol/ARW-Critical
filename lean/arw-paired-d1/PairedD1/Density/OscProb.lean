import PairedD1.Density.ArrowBits

/-
Lines 335-338 of the text: the sum over the sites of the oscillations of the direction errors on a
window of length `h R²` is at most `K h^{1/2} R²`.
-/

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwPaired

/-- The oscillation around `l0` within `d` is at most twice the maximum over `2 ⌊d⌋` steps from
`l0 - ⌊d⌋`. -/
lemma oscErr_le (ω : SStacks 1) (y : ℤ) (n l0 : ℕ) (d : ℝ) :
    oscErr ω y n l0 d ≤ 2 * walkMax y (l0 - ⌊d⌋₊) (2 * ⌊d⌋₊) ω := by
  set D := ⌊d⌋₊ with hD
  set s := l0 - D with hs
  refine Finset.sup'_le Finset.nonempty_range_add_one _ fun l _ => ?_
  split_ifs with h
  swap
  · exact mul_nonneg two_pos.le (walkMax_nonneg _ _ _ _)
  have hnat : l ≤ l0 + D ∧ l0 ≤ l + D := by
    have h' := abs_le.1 h
    have hd : 0 ≤ d := (abs_nonneg _).trans h
    constructor
    · rcases le_total l l0 with hl | hl
      · omega
      have h1 : l - l0 ≤ D := Nat.le_floor (by rw [Nat.cast_sub hl]; exact h'.2)
      omega
    · rcases le_total l0 l with hl | hl
      · omega
      have h1 : l0 - l ≤ D := Nat.le_floor (by rw [Nat.cast_sub hl]; linarith [h'.1])
      omega
  have e1 : dirErr ω y l = dirErr ω y s + walkSum y s (l - s) ω := by
    rw [← dirErr_add]
    congr 1
    omega
  have e2 : dirErr ω y l0 = dirErr ω y s + walkSum y s (l0 - s) ω := by
    rw [← dirErr_add]
    congr 1
    omega
  rw [e1, e2, add_sub_add_left_eq_sub, two_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · exact abs_walkSum_le y s _ _ (by omega) ω
  · exact abs_walkSum_le y s _ _ (by omega) ω

theorem OscProb_holds : OscProb := by
  intro p A M hA hM
  obtain ⟨C, hC1, hmom⟩ := walk_sq_moment
  set C1 : ℝ := Real.exp (1 / 2) * C with hC1def
  have hC11 : 1 ≤ C1 := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) hC1
  have hlC : 0 ≤ Real.log C1 := Real.log_nonneg hC11
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  set K : ℝ := 2 * Real.sqrt 2 * ((2 * A + 1) * Real.log C1 + 1) with hK
  refine ⟨K, by positivity, fun N c h hN hh hh1 => ⟨1, one_pos, 1, fun R hR => ?_⟩⟩
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  set n : ℕ := M * R ^ 2 with hn
  set T := Finset.Icc (-((A : ℤ) * R)) ((A : ℤ) * R) with hT
  set d : ℝ := h * (R : ℝ) ^ 2 with hd
  set D := ⌊d⌋₊ with hD
  have hDd : (D : ℝ) ≤ d := Nat.floor_le (by positivity)
  set l0 : ℤ → ℕ := fun y => stepLevel A M N c R y with hl0
  have hosc : ∀ ω : SStacks 1, ∑ y ∈ T, oscErr ω y n (l0 y) d
      ≤ ∑ y ∈ T, 2 * walkMax y (l0 y - D) (2 * D) ω :=
    fun ω => Finset.sum_le_sum fun y _ => oscErr_le ω y n (l0 y) d
  have hbad : ∀ ω : SStacks 1, ¬ OscOK K h A M N c R ω →
      K * Real.sqrt h * (R : ℝ) ^ 2 < ∑ y ∈ T, 2 * walkMax y (l0 y - D) (2 * D) ω :=
    fun ω hω => (not_le.1 hω).trans_le (hosc ω)
  rcases Nat.eq_zero_or_pos D with hD0 | hD0
  · have e : {ω | ¬ OscOK K h A M N c R ω} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
      have h1 := hbad ω hω
      have h3 : ∑ y ∈ T, 2 * walkMax y (l0 y - D) (2 * D) ω = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        have e0 : walkMax y (l0 y - D) (2 * D) ω = 0 := by
          refine le_antisymm (Finset.sup'_le Finset.nonempty_range_add_one _ fun k hk => ?_)
            (walkMax_nonneg _ _ _ _)
          have hk0 : k = 0 := by
            rw [Finset.mem_range] at hk
            omega
          simp [hk0]
        rw [e0, mul_zero]
      rw [h3] at h1
      exact absurd h1 (not_lt.2 (by positivity))
    change pileLaw p {ω | ¬ OscOK K h A M N c R ω} ≤ _
    rw [e, measure_empty]
    exact zero_le
  set m : ℕ := 2 * D with hm
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  set q : ℝ := Real.sqrt m with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 hm0
  have hq2 : q ^ 2 = m := Real.sq_sqrt hm0.le
  have hqle : q ≤ Real.sqrt 2 * Real.sqrt h * R := by
    have e : Real.sqrt 2 * Real.sqrt h * R = Real.sqrt (2 * d) := by
      rw [hd, Real.sqrt_mul two_pos.le, Real.sqrt_mul hh.le, Real.sqrt_sq hR0.le, mul_assoc]
    rw [e]
    refine Real.sqrt_le_sqrt ?_
    rw [hm]
    push_cast
    linarith
  set F : ℤ → (ℕ → Fin 1 × Bool) → ℝ := fun y v => siteMax (l0 y - D) m v / q with hF
  have hmom1 : ∀ y ∈ T, ∫⁻ ω, ENNReal.ofReal (Real.exp (F y (ω.2 (pt y)))) ∂(pileLaw p)
      ≤ ENNReal.ofReal C1 := by
    intro y _
    have hpt : ∀ ω : SStacks 1, ENNReal.ofReal (Real.exp (F y (ω.2 (pt y))))
        ≤ ENNReal.ofReal (Real.exp (1 / 2))
          * ENNReal.ofReal (Real.exp (walkMax y (l0 y - D) m ω ^ 2 / (2 * m))) := by
      intro ω
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      change walkMax y (l0 y - D) m ω / q ≤ 1 / 2 + walkMax y (l0 y - D) m ω ^ 2 / (2 * m)
      have e : walkMax y (l0 y - D) m ω ^ 2 / (2 * m)
          = (walkMax y (l0 y - D) m ω / q) ^ 2 / 2 := by
        rw [div_pow, hq2, div_div, mul_comm]
      rw [e]
      nlinarith [sq_nonneg (walkMax y (l0 y - D) m ω / q - 1)]
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hC1def,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul_right (hmom p y _ m hm1) _
  have hmk := sites_markov p T F (fun y => (measurable_siteMax _ m).div_const _) C1
    (zero_le_one.trans hC11) hmom1 (((2 * A + 1) * Real.log C1 + 1) * R)
  have hsub : {ω | ¬ OscOK K h A M N c R ω}
      ⊆ {ω | ((2 * A + 1) * Real.log C1 + 1) * R ≤ ∑ y ∈ T, F y (ω.2 (pt y))} := by
    intro ω hω
    have h1 := hbad ω hω
    have e : ∑ y ∈ T, 2 * walkMax y (l0 y - D) m ω = 2 * q * ∑ y ∈ T, F y (ω.2 (pt y)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      change 2 * walkMax y (l0 y - D) m ω = 2 * q * (walkMax y (l0 y - D) m ω / q)
      field_simp
    rw [e] at h1
    have hS : 0 ≤ ∑ y ∈ T, F y (ω.2 (pt y)) :=
      Finset.sum_nonneg fun y _ => div_nonneg (walkMax_nonneg y _ _ ω) hq0.le
    have h3 : 2 * q * ∑ y ∈ T, F y (ω.2 (pt y))
        ≤ 2 * (Real.sqrt 2 * Real.sqrt h * R) * ∑ y ∈ T, F y (ω.2 (pt y)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqle two_pos.le) hS
    have h4 := h1.trans_le h3
    change ((2 * A + 1) * Real.log C1 + 1) * R ≤ ∑ y ∈ T, F y (ω.2 (pt y))
    have hpos : 0 < 2 * (Real.sqrt 2 * Real.sqrt h * R) := by
      have := Real.sqrt_pos.2 hh
      positivity
    have e2 : K * Real.sqrt h * (R : ℝ) ^ 2
        = 2 * (Real.sqrt 2 * Real.sqrt h * R) * (((2 * A + 1) * Real.log C1 + 1) * R) := by
      rw [hK]
      ring
    rw [e2] at h4
    exact (lt_of_mul_lt_mul_left h4 hpos.le).le
  refine (measure_mono hsub).trans (hmk.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [one_mul, one_mul]
  exact pow_exp_le hC11 (card_sites A R hR) le_rfl

end ArwPaired

#print axioms ArwPaired.OscProb_holds
