/-
A number at which the average height concentrates is not negative: the average height is never
negative, and a stationary law exists on every cube.
-/
import StoredChipsThreshold.InputLaw
import StoredChips.Main

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred)

namespace HeightStacks.Threshold

theorem concNonneg_holds : ConcNonneg := by
  intro R d _ ρ hc
  by_contra hρ
  rw [not_le] at hρ
  obtain ⟨C, c, hC, hc0, h⟩ := hc (-ρ / 2) (by linarith)
  set m : ℕ := ⌈Real.log C / c⌉₊ + 1 with hm
  have hm1 : 1 ≤ m := by omega
  have hmC : Real.log C < c * m := by
    have h1 : Real.log C / c < m := by
      refine lt_of_le_of_lt (Nat.le_ceil _) ?_
      exact_mod_cast Nat.lt_succ_self _
    rwa [div_lt_iff₀' hc0] at h1
  have hne : (StoredChips.cube (0 : Site d) m).Nonempty := by
    refine ⟨0, Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ?_⟩
    simp only [Pi.zero_apply]
    omega
  obtain ⟨p, hp, -⟩ := (HeightStacks.densityTheorem R d).1 _ hne
  have hall : {y : StoredChips.Heights R (StoredChips.cube (0 : Site d) m) |
      -ρ / 2 < |StoredChips.average y - ρ|} = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    have h0 : 0 ≤ StoredChips.average y :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
    show -ρ / 2 < |StoredChips.average y - ρ|
    rw [abs_of_nonneg (by linarith)]
    linarith
  have h1 := h 0 m hm1 p hp
  have hone : StoredChips.prob p Set.univ = 1 := by
    unfold StoredChips.prob
    simp only [Set.indicator_univ]
    exact hp.2.1
  rw [hall, hone] at h1
  have hpow : (m : ℝ) ≤ (m : ℝ) ^ d :=
    le_self_pow₀ (by exact_mod_cast hm1) (NeZero.ne d)
  have h2 : C * Real.exp (-c * (m : ℝ) ^ d) < 1 := by
    calc C * Real.exp (-c * (m : ℝ) ^ d)
        = Real.exp (Real.log C + -c * (m : ℝ) ^ d) := by
          rw [Real.exp_add, Real.exp_log hC]
      _ < 1 := by
          rw [Real.exp_lt_one_iff]
          have := mul_le_mul_of_nonneg_left hpow hc0.le
          linarith
  linarith

end HeightStacks.Threshold
