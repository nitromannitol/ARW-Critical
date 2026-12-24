/-
`RatLower` (l.1831-1834): on a path which dies out, the logarithm of the ratio of the weights of the
rounded and the original path is at least the sum, over the rounded indices, of the two logarithms.

The ratio is a product over the edges, and each edge has ratio at least the product of the two
ratios for raising one of its ends.
-/
import PairedD1.Parity.LogCostCut

open scoped ENNReal NNReal

namespace ArwPaired

open Parity Parity.LogCostCut

lemma RatLower_offspring (m y : ℕ) :
    (offspring (m + 1) y : ℝ) = ((m + y).choose y : ℝ) / 2 ^ (m + 1 + y) := by
  unfold offspring
  rw [ite_eq_right (Nat.succ_ne_zero m), show m + 1 + y - 1 = m + y by omega]
  push_cast
  rfl

/-- One edge. The two ends are raised or not, and the bound is the sum of the two single costs. -/
lemma RatLower_edge (x y : ℕ) (hx : 1 ≤ x) (e d : Prop) [Decidable e] [Decidable d] :
    0 < (offspring x y : ℝ) ∧
    0 < (offspring (if e then x + 1 else x) (if d then y + 1 else y) : ℝ) ∧
    (if e then Real.log (((x : ℝ) + y) / (2 * x)) else 0)
        + (if d then Real.log (((x : ℝ) + y) / (2 * ((y : ℝ) + 1))) else 0)
      ≤ Real.log (offspring (if e then x + 1 else x) (if d then y + 1 else y))
        - Real.log (offspring x y) := by
  obtain ⟨m, rfl⟩ : ∃ m, x = m + 1 := ⟨x - 1, by omega⟩
  set c : ℝ := ((m + y).choose y : ℝ) with hc
  have hc0 : 0 < c := by
    rw [hc]
    exact_mod_cast Nat.choose_pos (Nat.le_add_left y m)
  set p : ℝ := c / 2 ^ (m + 1 + y) with hp
  have hp0 : 0 < p := by positivity
  have h00 : (offspring (m + 1) y : ℝ) = p := RatLower_offspring m y
  -- the three binomial identities
  have i1 : (((m + y + 1).choose y : ℕ) : ℝ) * ((m : ℝ) + 1) = c * ((m : ℝ) + y + 1) := by
    have h := Nat.choose_mul_succ_eq (m + y) y
    rw [show m + y + 1 - y = m + 1 by omega] at h
    rw [hc]
    exact_mod_cast h.symm
  have i2 : (((m + y + 1).choose (y + 1) : ℕ) : ℝ) * ((y : ℝ) + 1) = c * ((m : ℝ) + y + 1) := by
    have h := Nat.add_one_mul_choose_eq (m + y) y
    rw [hc, mul_comm ((_ : ℕ) : ℝ) ((m : ℝ) + y + 1)]
    exact_mod_cast h.symm
  have i3 : (((m + y + 2).choose (y + 1) : ℕ) : ℝ) * ((y : ℝ) + 1)
      = ((m : ℝ) + y + 2) * (((m + y + 1).choose y : ℕ) : ℝ) := by
    have h := Nat.add_one_mul_choose_eq (m + y + 1) y
    exact_mod_cast h.symm
  have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hy0 : (0 : ℝ) < (y : ℝ) + 1 := by positivity
  have hs0 : (0 : ℝ) < (m : ℝ) + 1 + y := by positivity
  set a : ℝ := ((m : ℝ) + 1 + y) / (2 * ((m : ℝ) + 1)) with ha
  set b : ℝ := ((m : ℝ) + 1 + y) / (2 * ((y : ℝ) + 1)) with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have ecast : (((m + 1 : ℕ) : ℝ) + y) / (2 * ((m + 1 : ℕ) : ℝ)) = a := by
    rw [ha]
    push_cast
    rfl
  have ecast' : (((m + 1 : ℕ) : ℝ) + y) / (2 * ((y : ℝ) + 1)) = b := by
    rw [hb]
    push_cast
    rfl
  rw [ecast, ecast', h00]
  refine ⟨hp0, ?_⟩
  by_cases he : e <;> by_cases hd : d <;> simp only [he, hd, ↓reduceIte]
  · have h11 : p * (a * b) ≤ (offspring (m + 1 + 1) (y + 1) : ℝ) := by
      have v : (offspring (m + 1 + 1) (y + 1) : ℝ) = p * (a * b) * (((m : ℝ) + y + 2)
          / ((m : ℝ) + y + 1)) := by
        rw [RatLower_offspring, show m + 1 + (y + 1) = m + y + 2 by omega,
          show m + 1 + 1 + (y + 1) = (m + 1 + y) + 2 by omega, pow_add, hp, ha, hb]
        have h4 : (((m + y + 2).choose (y + 1) : ℕ) : ℝ)
            = c * ((m : ℝ) + y + 1) * ((m : ℝ) + y + 2) / (((m : ℝ) + 1) * ((y : ℝ) + 1)) := by
          rw [eq_div_iff (by positivity)]
          linear_combination ((m : ℝ) + 1) * i3 + ((m : ℝ) + y + 2) * i1
        rw [h4]
        have : (0 : ℝ) < (m : ℝ) + y + 1 := by positivity
        field_simp
        ring
      rw [v]
      refine le_mul_of_one_le_right (by positivity) ?_
      rw [one_le_div (by positivity)]
      linarith
    have h0 : 0 < p * (a * b) := by positivity
    refine ⟨lt_of_lt_of_le h0 h11, ?_⟩
    have h := Real.log_le_log h0 h11
    rw [Real.log_mul hp0.ne' (by positivity), Real.log_mul ha0.ne' hb0.ne'] at h
    linarith
  · have v : (offspring (m + 1 + 1) y : ℝ) = p * a := by
      rw [RatLower_offspring, show m + 1 + y = m + y + 1 by omega,
        show m + 1 + 1 + y = (m + 1 + y) + 1 by omega, pow_add, hp, ha]
      have h4 : (((m + y + 1).choose y : ℕ) : ℝ) = c * ((m : ℝ) + y + 1) / ((m : ℝ) + 1) := by
        rw [eq_div_iff hm0.ne']
        exact i1
      rw [h4]
      field_simp
      ring
    rw [v]
    refine ⟨mul_pos hp0 ha0, ?_⟩
    rw [Real.log_mul hp0.ne' ha0.ne']
    linarith
  · have v : (offspring (m + 1) (y + 1) : ℝ) = p * b := by
      rw [RatLower_offspring, show m + (y + 1) = m + y + 1 by omega,
        show m + 1 + (y + 1) = (m + 1 + y) + 1 by omega, pow_add, hp, hb]
      have h4 : (((m + y + 1).choose (y + 1) : ℕ) : ℝ)
          = c * ((m : ℝ) + y + 1) / ((y : ℝ) + 1) := by
        rw [eq_div_iff hy0.ne']
        exact i2
      rw [h4]
      field_simp
      ring
    rw [v]
    refine ⟨mul_pos hp0 hb0, ?_⟩
    rw [Real.log_mul hp0.ne' hb0.ne']
    linarith
  · rw [h00]
    exact ⟨hp0, by linarith⟩

theorem RatLower_holds : RatLower := by
  classical
  intro k s _ f X hX
  set x : ℕ → ℕ := pathVal X with hx
  set r : ℕ → Prop := fun n => 0 < n ∧ n < s ∧ (x n : ZMod 2) ≠ f n with hr
  set z : ℕ → ℕ := fun n => if r n then x n + 1 else x n with hz
  have xval : ∀ j : Fin (s + 1), x j = X j := fun j => by
    rw [hx]
    unfold pathVal
    rw [dite_eq_left j.2]
  have zval : ∀ j : Fin (s + 1), roundUp s f X j = z j := fun j => by
    simp only [roundUp, hz, hr, xval]
  have prodX : ∀ (Y : Fin (s + 1) → ℕ) (w : ℕ → ℕ), (∀ j : Fin (s + 1), Y j = w j) →
      (pathWeight s Y : ℝ) = ∏ i ∈ Finset.range s, (offspring (w i) (w (i + 1)) : ℝ) := by
    intro Y w h
    unfold pathWeight
    rw [NNReal.coe_prod, ← Fin.prod_univ_eq_prod_range
      (fun i => (offspring (w i) (w (i + 1)) : ℝ))]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [h, h, Fin.val_castSucc, Fin.val_succ]
  have edge := fun i (hi : i ∈ Finset.range s) =>
    RatLower_edge (x i) (x (i + 1)) (pathVal_pos hX (Finset.mem_range.1 hi)) (r i) (r (i + 1))
  rw [prodX X x fun j => (xval j).symm, prodX (roundUp s f X) z zval]
  have pos1 : ∀ i ∈ Finset.range s, (offspring (z i) (z (i + 1)) : ℝ) ≠ 0 :=
    fun i hi => (edge i hi).2.1.ne'
  have pos0 : ∀ i ∈ Finset.range s, (offspring (x i) (x (i + 1)) : ℝ) ≠ 0 :=
    fun i hi => (edge i hi).1.ne'
  rw [Real.log_div (Finset.prod_ne_zero_iff.2 pos1) (Finset.prod_ne_zero_iff.2 pos0),
    Real.log_prod pos1, Real.log_prod pos0, ← Finset.sum_sub_distrib]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i hi => (edge i hi).2.2)
  rw [Finset.sum_add_distrib]
  -- the sum over the edges, read at the left end and at the right end
  set P : ℕ → ℝ := fun j => if r j then
    Real.log (((x j : ℝ) + x (j - 1)) / (2 * ((x j : ℝ) + 1))) else 0 with hP
  set Q : ℕ → ℝ := fun j => if r j then
    Real.log (((x j : ℝ) + x (j + 1)) / (2 * x j)) else 0 with hQ
  have hrat : ∀ j ∈ Finset.Ico 1 s, ratTerm f j X = P j + Q j := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have e : r j ↔ (x j : ZMod 2) ≠ f j :=
      ⟨fun h => h.2.2, fun h => ⟨hj.1, hj.2, h⟩⟩
    unfold ratTerm
    rw [← hx]
    simp only [hP, hQ, e]
    split_ifs <;> simp
  have h0 : ∀ j, j = 0 ∨ j = s → P j = 0 ∧ Q j = 0 := by
    intro j hj
    have : ¬ r j := fun h => by
      have h1 := h.1
      have h2 := h.2.1
      omega
    simp [hP, hQ, this]
  have shift : ∀ g : ℕ → ℝ, g 0 = 0 → g s = 0 →
      (∑ j ∈ Finset.Ico 1 s, g j = ∑ i ∈ Finset.range s, g i) ∧
      ∑ j ∈ Finset.Ico 1 s, g j = ∑ i ∈ Finset.range s, g (i + 1) := by
    intro g g0 gs
    have h1 : ∑ j ∈ Finset.Ico 1 s, g j = ∑ i ∈ Finset.range s, g i := by
      refine Finset.sum_subset (fun j hj => ?_) fun j hj hj' => ?_
      · exact Finset.mem_range.2 (Finset.mem_Ico.1 hj).2
      · rw [Finset.mem_range] at hj
        rw [Finset.mem_Ico] at hj'
        rw [show j = 0 by omega, g0]
    have h2 : ∑ i ∈ Finset.range s, g (i + 1) = ∑ i ∈ Finset.range s, g i := by
      have a := Finset.sum_range_succ' g s
      have b := Finset.sum_range_succ g s
      rw [g0, add_zero] at a
      rw [gs, add_zero] at b
      exact a.symm.trans b
    exact ⟨h1, h1.trans h2.symm⟩
  rw [Finset.sum_congr rfl hrat, Finset.sum_add_distrib, add_comm,
    (shift Q (h0 0 (Or.inl rfl)).2 (h0 s (Or.inr rfl)).2).1,
    (shift P (h0 0 (Or.inl rfl)).1 (h0 s (Or.inr rfl)).1).2]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hP, Nat.add_sub_cancel]
  rw [add_comm (x (i + 1) : ℝ)]

end ArwPaired

#print axioms ArwPaired.RatLower_holds
