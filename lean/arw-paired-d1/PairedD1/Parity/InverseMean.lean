/-
The mean of the inverse of a state given the extinction time: for the starts `1` and `2` and
`1 ≤ j < s`, `E[1/X_j ; τ = s] ≤ 10 (1/j + 1/(s-j)) P(τ = s)`.

The paths are cut at time `j`; the transition numbers from the start `2` come from reversibility
and the formula for the arrival at `2`.
-/
import PairedD1.Parity.Extinction

open scoped ENNReal NNReal

namespace ArwPaired

open Parity Parity.TiltDomProof

/-- The sum of `1/X_j` sorted by the value of `X_j`. -/
private lemma inverse_cut (k s : ℕ) (j : Fin (s + 1)) :
    (∑' X : Fin (s + 1) → ℕ, inverseTerm k s j X) =
      ∑' x : ℕ, nbrMass k s j x (j + 1) (fun _ => 1) * (x : ℝ≥0∞)⁻¹ := by
  classical
  have h : ∀ X : Fin (s + 1) → ℕ, inverseTerm k s j X =
      ∑' x : ℕ, (if ExtinctAt k s X then
        (pathWeight s X : ℝ≥0∞) * (if pathVal X j = x then 1 else 0) else 0) *
        (x : ℝ≥0∞)⁻¹ := by
    intro X
    have hv : pathVal X j = X j := by
      unfold pathVal
      rw [dite_eq_left j.isLt]
    rw [tsum_eq_single (X j) (fun x hx => by
      rw [hv, ite_eq_right (Ne.symm hx), mul_zero, ite_self, zero_mul])]
    unfold inverseTerm
    by_cases hE : ExtinctAt k s X
    · rw [ite_eq_left hE, ite_eq_left hE, ite_eq_left hv, mul_one, div_eq_mul_inv]
    · rw [ite_eq_right hE, ite_eq_right hE, zero_mul]
  rw [tsum_congr h, ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  rw [nbr_eq, ENNReal.tsum_mul_right]

/-- No path is at `0` before its extinction time. -/
private lemma cut_zero (k s j n : ℕ) (hj : j < s) (g : ℕ → ℝ≥0∞) : nbrMass k s j 0 n g = 0 := by
  classical
  rw [nbr_eq]
  refine ENNReal.tsum_eq_zero.2 fun X => ?_
  by_cases hE : ExtinctAt k s X
  · have h0 : pathVal X j ≠ 0 := by
      unfold pathVal
      rw [dite_eq_left (show j < s + 1 by omega)]
      intro h
      have h' := congrArg Fin.val ((hE.2 _).1 h)
      simp only [Fin.val_last] at h'
      omega
    rw [ite_eq_left hE, ite_eq_right h0, mul_zero]
  · rw [ite_eq_right hE]

/-- The cut at time `j`. -/
private lemma cut_mass (k s j x : ℕ) (hx : 1 ≤ x) (hj : j < s) :
    nbrMass k s j x (j + 1) (fun _ => 1) = offspringIter j k x * extinctionProb x (s - j) := by
  obtain ⟨q, hq⟩ : ∃ q, s - j = q + 1 := ⟨s - j - 1, by omega⟩
  rw [nbr_next x hx _ j k s hj]
  simp only [mul_one]
  rw [hq, Nat.add_sub_cancel, ext_succ, ite_eq_right (show x ≠ 0 by omega)]

private lemma ext_div (x q : ℕ) (hx : 1 ≤ x) (hq : 1 ≤ q) :
    extinctionProb x q * (x : ℝ≥0∞)⁻¹ ≤ ENNReal.ofReal (aSeq q ^ (x - 1) / (q : ℝ) ^ 2) := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  rw [extinctionProb_eq x q hq, ← ENNReal.ofReal_natCast x, ← ENNReal.ofReal_inv_of_pos hx0,
    ← ENNReal.ofReal_mul' (inv_nonneg.2 hx0.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_inv_le_iff₀ hx0]
  have ha0 : 0 ≤ aSeq q := aSeq_nonneg q
  have hb0 : 0 ≤ ((q : ℝ) - 1) / q := div_nonneg (by linarith) hq0.le
  have hd : aSeq q - ((q : ℝ) - 1) / q = 1 / ((q : ℝ) * (q + 1)) := by
    unfold aSeq
    field_simp
    ring
  have hd0 : 0 ≤ aSeq q - ((q : ℝ) - 1) / q := by
    rw [hd]
    positivity
  have hdle : aSeq q - ((q : ℝ) - 1) / q ≤ 1 / (q : ℝ) ^ 2 := by
    rw [hd]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h := abs_pow_sub_pow_le (aSeq q) (((q : ℝ) - 1) / q) x
  rw [abs_of_nonneg hd0, abs_of_nonneg ha0, abs_of_nonneg hb0,
    max_eq_left (sub_nonneg.1 hd0)] at h
  refine (le_abs_self _).trans (h.trans ?_)
  calc (aSeq q - ((q : ℝ) - 1) / q) * x * aSeq q ^ (x - 1)
      ≤ 1 / (q : ℝ) ^ 2 * x * aSeq q ^ (x - 1) := by gcongr
    _ = aSeq q ^ (x - 1) / (q : ℝ) ^ 2 * x := by ring

/-- The sum of `1/X_j` is at most a sum over the transition numbers up to time `j`. -/
private lemma inverse_le (k s : ℕ) (j : Fin (s + 1)) (q : ℕ) (hj : (j : ℕ) < s)
    (hq : s - (j : ℕ) = q) :
    (∑' X : Fin (s + 1) → ℕ, inverseTerm k s j X) ≤
      ∑' n : ℕ, offspringIter j k (n + 1) * ENNReal.ofReal (aSeq q ^ n / (q : ℝ) ^ 2) := by
  rw [inverse_cut, tsum_eq_zero_add' ENNReal.summable, cut_zero k s j _ hj, zero_mul, zero_add]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [cut_mass k s j (n + 1) (by omega) hj, mul_assoc, hq]
  have h := ext_div (n + 1) q (by omega) (by omega)
  rw [Nat.add_sub_cancel] at h
  exact mul_le_mul' le_rfl h

/-- The transition numbers from the start `2`. -/
private lemma iter_two (hit : IterateOne) (j n : ℕ) (hj : 1 ≤ j) :
    offspringIter j 2 (n + 1) = ENNReal.ofReal (2 * aSeq j ^ (n + 1) / ((j : ℝ) + 1) ^ 2 +
      (n : ℝ) * aSeq j ^ n / (aSeq j * ((j : ℝ) + 1) ^ 4)) := by
  have ha : 0 < aSeq j := by
    have : (0 : ℝ) < j := by exact_mod_cast hj
    unfold aSeq
    positivity
  have hrev := iter_rev j (x := 2) (y := n + 1) (by omega) (by omega)
  rw [(hit j hj).2.2.2.2 (n + 1)] at hrev
  have h0 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  refine (ENNReal.mul_left_inj h0 (ENNReal.natCast_ne_top _)).1 ?_
  rw [hrev, ← ENNReal.ofReal_natCast (n + 1), ← ENNReal.ofReal_natCast 2,
    ← ENNReal.ofReal_mul' (Nat.cast_nonneg _), ← ENNReal.ofReal_mul' (Nat.cast_nonneg _)]
  congr 1
  rw [Nat.cast_choose_two, pow_succ]
  push_cast
  field_simp
  ring

private lemma one_sub_prod (J Q : ℝ) (hJ : 0 ≤ J) (hQ : 0 ≤ Q) :
    1 - J / (J + 1) * (Q / (Q + 1)) = (J + Q + 1) / ((J + 1) * (Q + 1)) := by
  have h1 : J + 1 ≠ 0 := by positivity
  have h2 : Q + 1 ≠ 0 := by positivity
  field_simp
  ring

private lemma mass_diff (S : ℝ) (hS : 0 < S) :
    S / (S + 1) - (S - 1) / S = 1 / (S * (S + 1)) := by
  have h1 : S + 1 ≠ 0 := by positivity
  have h2 : S ≠ 0 := hS.ne'
  field_simp
  ring

private lemma real_one (J Q : ℝ) (hJ : 1 ≤ J) (hQ : 1 ≤ Q) :
    (1 - J / (J + 1) * (Q / (Q + 1)))⁻¹ * (1 / ((J + 1) ^ 2 * Q ^ 2)) ≤
      10 * (1 / J + 1 / Q) * ((J + Q) / (J + Q + 1) - (J + Q - 1) / (J + Q)) := by
  have hJ0 : 0 < J := by linarith
  have hQ0 : 0 < Q := by linarith
  have hS1 : 0 < J + Q + 1 := by linarith
  rw [one_sub_prod J Q hJ0.le hQ0.le, mass_diff (J + Q) (by linarith), inv_div]
  have e1 : (J + 1) * (Q + 1) / (J + Q + 1) * (1 / ((J + 1) ^ 2 * Q ^ 2)) =
      (Q + 1) / ((J + Q + 1) * (J + 1) * Q ^ 2) := by
    field_simp
  have e2 : 10 * (1 / J + 1 / Q) * (1 / ((J + Q) * (J + Q + 1))) =
      10 / (J * Q * (J + Q + 1)) := by
    have : J + Q ≠ 0 := by positivity
    field_simp
    ring
  rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (Q + 1) * J ≤ 10 * ((J + 1) * Q) := by nlinarith
  have h' := mul_le_mul_of_nonneg_right h (mul_nonneg hQ0.le hS1.le)
  nlinarith [h']

private lemma real_two (J Q : ℝ) (hJ : 1 ≤ J) (hQ : 1 ≤ Q) :
    (1 - J / (J + 1) * (Q / (Q + 1)))⁻¹ * (2 * (J / (J + 1)) / ((J + 1) ^ 2 * Q ^ 2)) +
      J / (J + 1) * (Q / (Q + 1)) / (1 - J / (J + 1) * (Q / (Q + 1))) ^ 2 *
        (1 / (J / (J + 1) * (J + 1) ^ 4 * Q ^ 2)) ≤
      10 * (1 / J + 1 / Q) *
        (((J + Q) / (J + Q + 1)) ^ 2 - ((J + Q - 1) / (J + Q)) ^ 2) := by
  have hJ0 : 0 < J := by linarith
  have hQ0 : 0 < Q := by linarith
  have hS0 : 0 < J + Q := by linarith
  have hS1 : 0 < J + Q + 1 := by linarith
  have e1 : (1 - J / (J + 1) * (Q / (Q + 1)))⁻¹ * (2 * (J / (J + 1)) / ((J + 1) ^ 2 * Q ^ 2)) =
      2 * J * (Q + 1) / ((J + Q + 1) * (J + 1) ^ 2 * Q ^ 2) := by
    rw [one_sub_prod J Q hJ0.le hQ0.le, inv_div]
    field_simp
  have e2 : J / (J + 1) * (Q / (Q + 1)) / (1 - J / (J + 1) * (Q / (Q + 1))) ^ 2 *
        (1 / (J / (J + 1) * (J + 1) ^ 4 * Q ^ 2)) =
      (Q + 1) / ((J + Q + 1) ^ 2 * (J + 1) ^ 2 * Q) := by
    rw [one_sub_prod J Q hJ0.le hQ0.le]
    field_simp
  have b1 : 2 * J * (Q + 1) / ((J + Q + 1) * (J + 1) ^ 2 * Q ^ 2) ≤
      4 / (J * Q * (J + Q + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : 2 * J ^ 2 * (Q + 1) ≤ 4 * ((J + 1) ^ 2 * Q) := by
      have h1 : J ^ 2 ≤ (J + 1) ^ 2 := by nlinarith
      have h2 : Q + 1 ≤ 2 * Q := by linarith
      have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
      nlinarith [h3]
    have h' := mul_le_mul_of_nonneg_right h (mul_nonneg hQ0.le hS1.le)
    nlinarith [h']
  have b2 : (Q + 1) / ((J + Q + 1) ^ 2 * (J + 1) ^ 2 * Q) ≤ 1 / (J * Q * (J + Q + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : J * (Q + 1) ≤ (J + 1) ^ 2 * (J + Q + 1) :=
      mul_le_mul (by nlinarith) (by linarith) (by positivity) (by positivity)
    have h' := mul_le_mul_of_nonneg_right h (mul_nonneg hQ0.le hS1.le)
    nlinarith [h']
  have hm : 5 / (J * Q * (J + Q + 1)) ≤ 10 * (1 / J + 1 / Q) *
      (((J + Q) / (J + Q + 1)) ^ 2 - ((J + Q - 1) / (J + Q)) ^ 2) := by
    have ha : 1 / 2 ≤ (J + Q) / (J + Q + 1) := by
      rw [le_div_iff₀ hS1]
      linarith
    have hb : 0 ≤ (J + Q - 1) / (J + Q) := div_nonneg (by linarith) hS0.le
    have e : 10 * (1 / J + 1 / Q) * (1 / ((J + Q) * (J + Q + 1))) =
        10 / (J * Q * (J + Q + 1)) := by
      have : J + Q ≠ 0 := hS0.ne'
      field_simp
      ring
    have e' : 5 / (J * Q * (J + Q + 1)) = 1 / 2 * (10 / (J * Q * (J + Q + 1))) := by ring
    rw [sq_sub_sq, mass_diff (J + Q) hS0, e', ← e]
    have hsum : 1 / 2 ≤ (J + Q) / (J + Q + 1) + (J + Q - 1) / (J + Q) := by linarith
    have h0 : 0 ≤ 10 * (1 / J + 1 / Q) * (1 / ((J + Q) * (J + Q + 1))) := by positivity
    have h := mul_le_mul_of_nonneg_right hsum h0
    exact h.trans_eq (by ring)
  rw [e1, e2]
  refine (add_le_add b1 b2).trans (le_trans (le_of_eq ?_) hm)
  ring

theorem InverseMeanPiece_holds : IterateOne → ExtinctionTime → InverseMean := by
  rintro hit ⟨c, _, hext⟩
  refine ⟨10, by norm_num, fun k hk s j hj1 hjs => ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, s - (j : ℕ) = q := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by omega
  have hs1 : 1 ≤ s := by omega
  have hsr : (s : ℝ) = ((j : ℕ) : ℝ) + q := by exact_mod_cast (show s = (j : ℕ) + q by omega)
  have hJ : (1 : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hj1
  have hQ : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hsq : (s : ℝ) - ((j : ℕ) : ℝ) = q := by
    rw [hsr]
    ring
  refine (inverse_le k s j q hjs hq).trans ?_
  rw [(hext k hk s hs1).1, hsq, ← ENNReal.ofReal_mul (by positivity), hsr]
  have haj : 0 ≤ aSeq j := aSeq_nonneg _
  have haq : 0 ≤ aSeq q := aSeq_nonneg _
  have hb0 : 0 ≤ aSeq j * aSeq q := mul_nonneg haj haq
  have hb1 : aSeq j * aSeq q < 1 := by
    have h1 : aSeq j < 1 := by
      unfold aSeq
      rw [div_lt_one (by positivity)]
      linarith
    exact (mul_le_of_le_one_right haj (aSeq_le_one q)).trans_lt h1
  have hg := hasSum_geometric_of_lt_one hb0 hb1
  have has : aSeq s =
      (((j : ℕ) : ℝ) + q) / (((j : ℕ) : ℝ) + q + 1) := by
    unfold aSeq
    rw [hsr]
  rcases hk with rfl | rfl
  · have hsum := hg.mul_right (1 / ((((j : ℕ) : ℝ) + 1) ^ 2 * (q : ℝ) ^ 2))
    have ht : ∀ n : ℕ, offspringIter j 1 (n + 1) * ENNReal.ofReal (aSeq q ^ n / (q : ℝ) ^ 2) =
        ENNReal.ofReal ((aSeq j * aSeq q) ^ n *
          (1 / ((((j : ℕ) : ℝ) + 1) ^ 2 * (q : ℝ) ^ 2))) := by
      intro n
      rw [(hit j hj1).2.2.1 n, ← ENNReal.ofReal_mul (by positivity), mul_pow]
      congr 1
      generalize ((j : ℕ) : ℝ) + 1 = D
      ring
    rw [tsum_congr ht, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum.summable,
      hsum.tsum_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [pow_one, pow_one, has]
    exact real_one _ _ hJ hQ
  · have hajpos : 0 < aSeq j := by
      unfold aSeq
      have : (0 : ℝ) < ((j : ℕ) : ℝ) := by linarith
      positivity
    have hn : ‖aSeq j * aSeq q‖ < 1 := by rwa [Real.norm_of_nonneg hb0]
    have hsum := (hg.mul_right (2 * aSeq j / ((((j : ℕ) : ℝ) + 1) ^ 2 * (q : ℝ) ^ 2))).add
      ((hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_right
        (1 / (aSeq j * (((j : ℕ) : ℝ) + 1) ^ 4 * (q : ℝ) ^ 2)))
    have ht : ∀ n : ℕ, offspringIter j 2 (n + 1) * ENNReal.ofReal (aSeq q ^ n / (q : ℝ) ^ 2) =
        ENNReal.ofReal ((aSeq j * aSeq q) ^ n *
            (2 * aSeq j / ((((j : ℕ) : ℝ) + 1) ^ 2 * (q : ℝ) ^ 2)) +
          (n : ℝ) * (aSeq j * aSeq q) ^ n *
            (1 / (aSeq j * (((j : ℕ) : ℝ) + 1) ^ 4 * (q : ℝ) ^ 2))) := by
      intro n
      rw [iter_two hit j n hj1, ← ENNReal.ofReal_mul (by positivity), mul_pow, pow_succ]
      congr 1
      generalize ((j : ℕ) : ℝ) + 1 = D
      ring
    rw [tsum_congr ht, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum.summable,
      hsum.tsum_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [has]
    exact real_two _ _ hJ hQ

end ArwPaired
