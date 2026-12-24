/-
`ParityLower` from the extinction time, the rounding of paths and the cost of the rounding; the case
`s = 1` is the single transition from the start to `0`.
-/
import PairedD1.Parity.Statements

open scoped ENNReal NNReal

namespace ArwPaired

open Parity

theorem ParityLowerPiece_holds : ParityLowerPiece := by
  intro hET hRP hLC
  obtain ⟨c0, hc0, hE⟩ := hET
  obtain ⟨C0, hC0, hL⟩ := hLC
  refine ⟨min (1 / 4) (c0 * 2 ^ (-C0)), C0 + 2, lt_min (by norm_num) (by positivity),
    by linarith, ?_⟩
  intro k hk s hs f
  rcases eq_or_lt_of_le hs with h1 | h2
  · subst h1
    have hk0 : k ≠ 0 := by omega
    have hX : ExtinctAt k 1 ![k, 0] := by
      refine ⟨rfl, fun j => ?_⟩
      fin_cases j <;> simp [hk0]
    have hH : HasParities 1 f ![k, 0] := fun j h0 h1 => by omega
    have hterm : (pathWeight 1 ![k, 0] : ℝ≥0∞) ≤ prescribedMass k 1 f := by
      unfold prescribedMass
      refine le_trans (le_of_eq ?_) (ENNReal.le_tsum ![k, 0])
      simp only [hX, hH, and_self, ite_true]
    have hw : (1 / 4 : ℝ) ≤ (pathWeight 1 ![k, 0] : ℝ) := by
      rcases hk with rfl | rfl <;> norm_num [pathWeight, offspring]
    refine le_trans ?_ hterm
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hw)
    simp only [Nat.cast_one, Real.one_rpow, sub_self, zpow_zero, mul_one]
    exact min_le_left _ _
  · have hs2 : 2 ≤ s := h2
    obtain ⟨hsum, hlog⟩ := hL k hk s hs2 f
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hRP k hk s hs2 f hsum)
    have hsr : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
    have hfin : extinctionProb k s ≠ ⊤ := by
      rw [(hE k hk s hs).1]
      exact ENNReal.ofReal_ne_top
    have hP : c0 / (s : ℝ) ^ 2 ≤ (extinctionProb k s).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hfin).1 (hE k hk s hs).2
    set P := (extinctionProb k s).toReal
    have hPpos : 0 < P := lt_of_lt_of_le (by positivity) hP
    have hm : -C0 * Real.log (2 * s) ≤ (∑' X, logTerm k s f X) / P := (le_div_iff₀ hPpos).2 hlog
    have hexp : (2 : ℝ) ^ (-C0) * (s : ℝ) ^ (-C0) ≤
        Real.exp ((∑' X, logTerm k s f X) / P) := by
      rw [← Real.mul_rpow zero_le_two hsr.le, Real.rpow_def_of_pos (by positivity),
        mul_comm (Real.log _)]
      exact Real.exp_le_exp.2 hm
    calc min (1 / 4) (c0 * 2 ^ (-C0)) * (s : ℝ) ^ (-(C0 + 2)) * 2 ^ (1 - (s : ℤ))
        ≤ (c0 * 2 ^ (-C0)) * (s : ℝ) ^ (-(C0 + 2)) * 2 ^ (1 - (s : ℤ)) := by
          gcongr
          exact min_le_right _ _
      _ = 2 ^ (1 - (s : ℤ)) * (c0 / (s : ℝ) ^ 2) * (2 ^ (-C0) * (s : ℝ) ^ (-C0)) := by
          rw [neg_add, Real.rpow_add hsr, Real.rpow_neg hsr.le 2, Real.rpow_two]
          ring
      _ ≤ 2 ^ (1 - (s : ℤ)) * P * Real.exp ((∑' X, logTerm k s f X) / P) := by
          gcongr

end ArwPaired
