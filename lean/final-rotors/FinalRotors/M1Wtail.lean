/-
Symmetry in final rotors, the cost average lemma: the polynomial `M_ab` against the exponential weights.
`M_ab` is at most eight times the product of the squares of `1 + |k - ζ|` for the two references, so the double
sum is bounded by the square of a single one.
-/
import FinalRotors.M1
import FinalRotors.WtailSums

namespace FinalRotors

namespace M1Wtail

open AlignedRotor

private theorem coord_le (ζ : ℂ) (k : Z2) (i : Fin 2) : |(k i : ℝ) - (if i = 0 then ζ.re else ζ.im)|
    ≤ ‖toC k - ζ‖ := by
  by_cases h : i = 0
  · subst h
    have := Complex.abs_re_le_norm (toC k - ζ)
    simpa [toC] using this
  · have h1 : i = 1 := by omega
    subst h1
    have := Complex.abs_im_le_norm (toC k - ζ)
    simpa [toC] using this

private theorem mass_le (ζ : ℂ) (a b : Ref) :
    |mixMass a.1 b.1| ≤ 8 * ((1 + ‖toC a.1.1 - ζ‖) ^ 2 * (1 + ‖toC b.1.1 - ζ‖) ^ 2) := by
  set A := 1 + ‖toC a.1.1 - ζ‖ with hA
  set B := 1 + ‖toC b.1.1 - ζ‖ with hB
  have A1 : 1 ≤ A := le_add_of_nonneg_right (norm_nonneg _)
  have B1 : 1 ≤ B := le_add_of_nonneg_right (norm_nonneg _)
  have term : ∀ i : Fin 2, |((a.1.1 i : ℝ) - b.1.1 i) * ((a.1.2 i : ℝ) - b.1.2 i)| ≤ (A + B) ^ 2 := by
    intro i
    have hk : |(a.1.1 i : ℝ) - b.1.1 i| ≤ A + B - 2 := by
      set t : ℝ := if i = 0 then ζ.re else ζ.im
      have h1 := coord_le ζ a.1.1 i
      have h2 := coord_le ζ b.1.1 i
      have h3 := abs_sub_le (a.1.1 i : ℝ) t (b.1.1 i : ℝ)
      rw [abs_sub_comm t (b.1.1 i : ℝ)] at h3
      linarith
    have hl : |(a.1.2 i : ℝ) - b.1.2 i| ≤ A + B := by
      have near : ∀ r : Ref, |(r.1.2 i : ℝ) - r.1.1 i| ≤ 1 := by
        intro r
        have : |r.1.2 i - r.1.1 i| ≤ 1 := by
          rcases r.2 i with h | h <;> rw [h] <;> decide
        exact_mod_cast this
      have h1 := abs_sub_le (a.1.2 i : ℝ) (a.1.1 i : ℝ) (b.1.2 i : ℝ)
      have h2 := abs_sub_le (a.1.1 i : ℝ) (b.1.1 i : ℝ) (b.1.2 i : ℝ)
      rw [abs_sub_comm (b.1.1 i : ℝ) (b.1.2 i : ℝ)] at h2
      linarith [near a, near b]
    rw [abs_mul, sq]
    exact mul_le_mul (by linarith) hl (abs_nonneg _) (by linarith)
  have sum : A + B ≤ 2 * (A * B) := by
    nlinarith [mul_nonneg (sub_nonneg.2 A1) (sub_nonneg.2 B1)]
  have sq : (A + B) ^ 2 ≤ 4 * (A ^ 2 * B ^ 2) := by
    have := pow_le_pow_left₀ (by linarith) sum 2
    linarith [show (2 * (A * B)) ^ 2 = 4 * (A ^ 2 * B ^ 2) by ring]
  unfold mixMass
  push_cast
  refine (abs_add_le _ _).trans ?_
  linarith [term 0, term 1]

theorem holds : wtailSum := by
  obtain ⟨S, S0, h⟩ := WtailSums.sum_Ref (by norm_num : (0 : ℝ) < 1 / 32) 2
  refine ⟨8 * (S * S), fun ζ => ?_⟩
  obtain ⟨s, le⟩ := h ζ
  set f : Ref → ℝ := fun a => Wtail (1 / 32) ζ (toC a.1.1) * (1 + ‖toC a.1.1 - ζ‖) ^ 2 with hf
  have f0 : ∀ a, 0 ≤ f a := fun a => mul_nonneg (WtailSums.nonneg _ _ _) (sq_nonneg _)
  have prod : Summable fun ab : Ref × Ref => f ab.1 * f ab.2 := s.mul_of_nonneg s f0 f0
  have le8 : ∀ ab : Ref × Ref,
      wtailRef (1 / 32) ζ ab.1 * wtailRef (1 / 32) ζ ab.2 * |mixMass ab.1.1 ab.2.1|
        ≤ 8 * (f ab.1 * f ab.2) := by
    intro ab
    unfold wtailRef
    refine (mul_le_mul_of_nonneg_left (mass_le ζ ab.1 ab.2)
      (mul_nonneg (WtailSums.nonneg _ _ _) (WtailSums.nonneg _ _ _))).trans (le_of_eq ?_)
    simp only [hf]
    ring
  have s1 : Summable fun ab : Ref × Ref =>
      wtailRef (1 / 32) ζ ab.1 * wtailRef (1 / 32) ζ ab.2 * |mixMass ab.1.1 ab.2.1| :=
    (prod.mul_left 8).of_nonneg_of_le
      (fun ab => mul_nonneg (mul_nonneg (WtailSums.nonneg _ _ _) (WtailSums.nonneg _ _ _)) (abs_nonneg _)) le8
  refine ⟨s1, (s1.tsum_le_tsum le8 (prod.mul_left 8)).trans ?_⟩
  rw [tsum_mul_left, ← s.tsum_mul_tsum s prod]
  exact mul_le_mul_of_nonneg_left (mul_le_mul le le (tsum_nonneg f0) S0) (by norm_num)

end M1Wtail

theorem wtailSum_holds : wtailSum := M1Wtail.holds

end FinalRotors

#print axioms FinalRotors.wtailSum_holds
