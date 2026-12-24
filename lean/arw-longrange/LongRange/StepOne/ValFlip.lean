/-
The bit at `j` flipped: with bit one forced to one, and with bit zero forced to zero, the same
number of particles leaves `j`. The weights differ by the factor `s / (1 - s) ≤ κ` for each
delivery at `j`.
-/
import LongRange.StepOne.ValMono

namespace ArwLongrange.StepOne

universe u

/-- **R2b.** -/
theorem ValFlip_holds : ValFlip.{u} := by
  intro V _ _ P s p D j g H n
  have hκ : 1 ≤ kappa s := le_max_left _ _
  have hu : 0 < 1 - s := sub_pos.2 H.s_lt
  have hsκ : s ≤ kappa s * (1 - s) := (div_le_iff₀ hu).1 (le_max_right _ _)
  have h0 : ∀ (n : ℕ) (a : V → Bool) (q : List (V × ℕ)), 0 ≤ val P s p D (wZero j) g n a q :=
    fun n a q => (ValMono_holds V P s p D H.nonneg H.s_pos.le H.s_lt.le H.p_pos.le H.p_le
      (wZero j) (wZero j) g g
      (fun y b => ⟨by unfold wZero; split_ifs <;> norm_num, le_rfl⟩)
      (fun a q => ⟨H.g_nonneg a q, le_rfl⟩) n a q).1
  have hp : 0 ≤ 1 - p := sub_nonneg.2 H.p_le
  have hp0 : 0 ≤ p := H.p_pos.le
  induction n with
  | zero =>
    intro a q
    simp [val, H.g_bit]
  | succ n ih =>
    intro a q
    cases h : q.find? (fun e => decide (e.2 ≤ D)) with
    | none =>
      simp only [val, h, H.g_bit]
      exact le_mul_of_one_le_left (H.g_nonneg _ _) (one_le_pow₀ hκ)
    | some e =>
      obtain ⟨x, k⟩ := e
      simp only [val, h]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hy : y = j
      · subst hy
        simp [wOne, wZero]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hP := H.nonneg x y
        have hih := ih a (q.eraseP (fun e => decide (e.2 ≤ D)) ++ List.replicate i (y, k + 1))
        have hv := h0 n (Function.update a y false)
          (q.eraseP (fun e => decide (e.2 ≤ D)) ++ List.replicate i (y, k + 1))
        have hs := H.s_pos.le
        have hκ0 : 0 ≤ kappa s := zero_le_one.trans hκ
        refine (mul_le_mul_of_nonneg_left hih (by positivity)).trans ?_
        refine le_of_le_of_eq (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsκ hP)
              (Nat.cast_nonneg _)) (pow_nonneg hp0 _)) (pow_nonneg hp _))
          (mul_nonneg (pow_nonneg hκ0 _) hv)) ?_
        ring
      · rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hw1 : wOne j y b = 1 := ite_eq_right hy
        have hw0 : wZero j y b = 1 := ite_eq_right hy
        rw [hw1, hw0, Function.update_of_ne hy, Function.update_of_ne hy,
          Function.update_comm (Ne.symm hy), Function.update_comm (Ne.symm hy), mul_left_comm]
        have hP := H.nonneg x y
        have hb : (0 : ℝ) ≤ if b then s else 1 - s := by split <;> linarith [H.s_pos]
        refine mul_le_mul_of_nonneg_left ((ih _ _).trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hκ n.le_succ) (h0 _ _ _)

end ArwLongrange.StepOne
