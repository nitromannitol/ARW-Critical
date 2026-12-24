/-
Line 852: the record scales satisfy the hypotheses of the limiting
family, with exponents 3/8 and 5/8, `q = sqrt` and `kappa = 1`.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Balanced.Statements

open Filter MeasureTheory
open scoped Topology ENNReal

namespace ArwHyper

/-- Two factors at most one with exponents between 3/8 and 5/8. -/
private lemma RecordsScaleHypStmt_pow {x y α β : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y)
    (hy1 : y ≤ 1) (hα : 3 / 8 ≤ α) (hα' : α ≤ 5 / 8) (hβ : 3 / 8 ≤ β) (hβ' : β ≤ 5 / 8) :
    (x * y) ^ (5 / 8 : ℝ) ≤ x ^ α * y ^ β ∧ x ^ α * y ^ β ≤ (x * y) ^ (3 / 8 : ℝ) := by
  rw [Real.mul_rpow hx.le hy.le, Real.mul_rpow hx.le hy.le]
  exact ⟨mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hx hx1 hα')
      (Real.rpow_le_rpow_of_exponent_ge hy hy1 hβ') (Real.rpow_nonneg hy.le _)
      (Real.rpow_nonneg hx.le _),
    mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hx hx1 hα)
      (Real.rpow_le_rpow_of_exponent_ge hy hy1 hβ) (Real.rpow_nonneg hy.le _)
      (Real.rpow_nonneg hx.le _)⟩

theorem RecordsScaleHypStmt_holds (𝓜 : Set Model) : RecordsScaleHypStmt 𝓜 := by
  intro attain lam ε S h
  have hn : ∀ j, (0 : ℝ) < S.n j := fun j => by exact_mod_cast h.n_pos j
  have hQpos : ∀ j m : ℕ, 1 ≤ m → 0 < S.Q j m := by
    intro j m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [h.Q_eq]
    exact mul_pos (h.d_pos j) (Real.rpow_pos_of_pos (div_pos hm' (hn j)) _)
  have hunit : ∀ j, S.unit j = dNorm lam (S.n j) := by
    intro j
    rw [Scales.unit, h.Q_eq, div_self (hn j).ne', Real.one_rpow, mul_one]
  refine
    { lam_mem := h.lam_mem
      b_pos := by norm_num
      b_le := by norm_num
      B_lt := by norm_num
      pos := hQpos
      ratio := ?_
      moment := fun j m hm θ =>
        (attain lam h.lam_mem m hm).2.2 θ _ (hQpos j m hm) (h.d_le j m hm)
      n_top := h.n_top
      low_top := h.low_top
      conv := ?_
      norm := ?_ }
  · intro j k m hk hkm
    have hε0 := h.eps_pos j
    have hε1 := h.eps_lt j
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hm' : (0 : ℝ) < m := by exact_mod_cast le_trans hk hkm
    have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
    have hN := hn j
    rw [h.Q_eq, h.Q_eq, mul_div_mul_left _ _ (h.d_pos j).ne']
    have same : ∀ e : ℝ, 3 / 8 ≤ e → e ≤ 5 / 8 →
        ((k : ℝ) / m) ^ (5 / 8 : ℝ) ≤ ((k : ℝ) / S.n j) ^ e / ((m : ℝ) / S.n j) ^ e ∧
          ((k : ℝ) / S.n j) ^ e / ((m : ℝ) / S.n j) ^ e ≤ ((k : ℝ) / m) ^ (3 / 8 : ℝ) := by
      intro e he he'
      have key := RecordsScaleHypStmt_pow (x := (k : ℝ) / m) (y := 1) (α := e) (β := e)
        (div_pos hk' hm') ((div_le_one hm').2 hkm') one_pos le_rfl he he' he he'
      rw [mul_one, Real.one_rpow, mul_one] at key
      rw [← Real.div_rpow (div_nonneg hk'.le hN.le) (div_nonneg hm'.le hN.le),
        div_div_div_cancel_right₀ hN.ne']
      exact key
    by_cases hmN : m ≤ S.n j
    · rw [ite_eq_left (le_trans hkm hmN), ite_eq_left hmN]
      exact same _ (by linarith) (by linarith)
    by_cases hkN : k ≤ S.n j
    · rw [ite_eq_left hkN, ite_eq_right hmN]
      have hkN' : (k : ℝ) ≤ S.n j := by exact_mod_cast hkN
      have hNm : (S.n j : ℝ) ≤ m := by exact_mod_cast (not_le.1 hmN).le
      have key := RecordsScaleHypStmt_pow (x := (k : ℝ) / S.n j) (y := (S.n j : ℝ) / m)
        (α := 1 / 2 - ε j) (β := 1 / 2 + ε j) (div_pos hk' hN) ((div_le_one hN).2 hkN')
        (div_pos hN hm') ((div_le_one hm').2 hNm) (by linarith) (by linarith) (by linarith)
        (by linarith)
      have e1 : (k : ℝ) / S.n j * ((S.n j : ℝ) / m) = (k : ℝ) / m := by
        have := hN.ne'
        have := hm'.ne'
        field_simp
      have e2 : ((k : ℝ) / S.n j) ^ (1 / 2 - ε j) / ((m : ℝ) / S.n j) ^ (1 / 2 + ε j)
          = ((k : ℝ) / S.n j) ^ (1 / 2 - ε j) * ((S.n j : ℝ) / m) ^ (1 / 2 + ε j) := by
        rw [div_eq_mul_inv, ← Real.inv_rpow (div_nonneg hm'.le hN.le), inv_div]
      rw [e1] at key
      rw [e2]
      exact key
    · rw [ite_eq_right hkN, ite_eq_right hmN]
      exact same _ (by linarith) (by linarith)
  · intro m l hl hm
    have e : (fun j => S.Q j (m j) / S.unit j) = fun j => ((m j : ℝ) / S.n j) ^
        (if m j ≤ S.n j then 1 / 2 - ε j else 1 / 2 + ε j) := by
      funext j
      rw [h.Q_eq, hunit, mul_div_cancel_left₀ _ (h.d_pos j).ne']
    have hexp : Tendsto (fun j => if m j ≤ S.n j then 1 / 2 - ε j else 1 / 2 + ε j) atTop
        (𝓝 (1 / 2)) := by
      have h1 : Tendsto (fun j => 1 / 2 - ε j) atTop (𝓝 (1 / 2)) := by
        have := h.eps_zero.const_sub (1 / 2 : ℝ)
        rwa [sub_zero] at this
      have h2 : Tendsto (fun j => 1 / 2 + ε j) atTop (𝓝 (1 / 2)) := by
        have := h.eps_zero.const_add (1 / 2 : ℝ)
        rwa [add_zero] at this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun j => ?_) fun j => ?_
      · have := h.eps_pos j
        dsimp only
        split_ifs <;> linarith
      · have := h.eps_pos j
        dsimp only
        split_ifs <;> linarith
    rw [e, Real.sqrt_eq_rpow]
    exact hm.rpow hexp (Or.inl hl.ne')
  · have e : (fun j => normExp (lawLeft lam) (fun ω => errZero lam (S.θ j) ω (S.n j)) / S.unit j)
        = fun _ => (1 : ℝ) := by
      funext j
      rw [h.attained j, hunit, div_self (h.d_pos j).ne']
    rw [e]
    exact tendsto_const_nhds

end ArwHyper

#print axioms ArwHyper.RecordsScaleHypStmt_holds
