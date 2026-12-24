/-
The extinction time of the branching process with geometric offspring. From the start `y` the
probability of dying out exactly at time `s ≥ 1` is `a_s^y - a_{s-1}^y`, where
`a_{s-1} = (s-1)/s`; for the starts `1` and `2` it is at least `1/(4 s^2)`.
-/
import PairedD1.Parity.TiltDom

open scoped ENNReal NNReal

namespace ArwPaired

open Parity

/-- The law of the extinction time from every start. -/
theorem extinctionProb_eq (y s : ℕ) (hs : 1 ≤ s) :
    extinctionProb y s = ENNReal.ofReal (aSeq s ^ y - (((s : ℝ) - 1) / s) ^ y) := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  have h : (((m + 1 : ℕ) : ℝ) - 1) / ((m + 1 : ℕ) : ℝ) = aSeq m := by
    unfold aSeq
    rw [Nat.cast_add_one, add_sub_cancel_right]
  rw [h]
  exact TiltDomProof.ext_closed m y

theorem ExtinctionPiece_holds : IterateOne → ExtinctionTime := by
  intro _
  refine ⟨1 / 4, by norm_num, fun k hk s hs => ?_⟩
  have h := extinctionProb_eq k s hs
  refine ⟨h, ?_⟩
  rw [h]
  refine ENNReal.ofReal_le_ofReal ?_
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  have hd : aSeq s - ((s : ℝ) - 1) / s = 1 / ((s : ℝ) * (s + 1)) := by
    unfold aSeq
    field_simp
    ring
  have hlow : 1 / 2 / (s : ℝ) ^ 2 ≤ aSeq s - ((s : ℝ) - 1) / s := by
    rw [hd, div_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hq : 1 / 4 / (s : ℝ) ^ 2 ≤ 1 / 2 / (s : ℝ) ^ 2 := by
    gcongr
    norm_num
  rcases hk with rfl | rfl
  · rw [pow_one, pow_one]
    linarith
  · have ha : 1 / 2 ≤ aSeq s := by
      unfold aSeq
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hb : 0 ≤ ((s : ℝ) - 1) / s := div_nonneg (by linarith) hs0.le
    have hsum : 1 / 2 ≤ aSeq s + ((s : ℝ) - 1) / s := by linarith
    have hmul := mul_le_mul hsum hlow (by positivity) (by linarith)
    have e : 1 / 4 / (s : ℝ) ^ 2 = 1 / 2 * (1 / 2 / (s : ℝ) ^ 2) := by ring
    rw [sq_sub_sq, e]
    exact hmul

end ArwPaired
