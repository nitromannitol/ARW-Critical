module

public import DimRed.Later.KernelLap
public import DimRed.Later.CutSecond

@[expose] public section

/-! The cut-off kernel with its two bounds. -/

namespace DimRed.Later

lemma cutK_comm (L : ℕ) (s z : ℤ) : cutK L s z = cutK L z s := by
  unfold cutK kern
  rw [add_comm ((s : ℝ) ^ 2), mul_comm (s : ℝ)]

theorem cutKernel_holds : KernelLap → CutoffFacts → CutSecond → CutKernel := by
  intro kl cf cs
  obtain ⟨Ck, hk⟩ := kl
  obtain ⟨C, hC⟩ := cf
  obtain ⟨Cs, hs⟩ := cs
  refine ⟨max Ck (2 * Cs), fun L hL => ⟨cutK L, ?_⟩⟩
  obtain ⟨range, one, zero, -⟩ := hC L (le_trans (by norm_num) hL)
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have kern_nonneg : ∀ s z : ℤ, 0 ≤ s → 0 ≤ z → 0 ≤ kern s z := fun s z h h' => by
    have : (0 : ℝ) ≤ s := by exact_mod_cast h
    have : (0 : ℝ) ≤ z := by exact_mod_cast h'
    unfold kern; positivity
  have inside : ∀ a b : ℤ, (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 → cutK L a b = kern a b := by
    intro a b h
    have : Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) ≤ L :=
      (Real.sqrt_le_left (by positivity)).2 h
    rw [cutK, one _ this, one_mul]
  refine ⟨fun s z h h' => mul_nonneg (range _).1 (kern_nonneg s z h h'),
    fun s => by simp [cutK, kern], fun z => by simp [cutK, kern], ?_⟩
  intro s z hs1 hz1 r2
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hz' : (1 : ℝ) ≤ z := by exact_mod_cast hz1
  have r2def : r2 = (s : ℝ) ^ 2 + (z : ℝ) ^ 2 := rfl
  have r2pos : 0 < r2 := by rw [r2def]; positivity
  refine ⟨?_, fun h => inside s z h, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact mul_le_of_le_one_left (kern_nonneg s z (by omega) (by omega)) (range _).2
  · have : 2 * (L : ℝ) ≤ Real.sqrt ((s : ℝ) ^ 2 + (z : ℝ) ^ 2) :=
      Real.le_sqrt_of_sq_le h
    rw [cutK, zero _ this, zero_mul]
  · have sL : (s : ℝ) ≤ L - 1 :=
      le_of_pow_le_pow_left₀ two_ne_zero (by linarith) (by rw [r2def] at h; nlinarith)
    have zL : (z : ℝ) ≤ L - 1 :=
      le_of_pow_le_pow_left₀ two_ne_zero (by linarith) (by rw [r2def] at h; nlinarith)
    rw [r2def] at h
    have e : lap2 (cutK L) s z = lap2 kern s z := by
      unfold lap2
      rw [inside (s + 1) z (by push_cast; nlinarith), inside (s - 1) z (by push_cast; nlinarith),
        inside s (z + 1) (by push_cast; nlinarith), inside s (z - 1) (by push_cast; nlinarith),
        inside s z (by nlinarith)]
    rw [e]
    refine (hk s z hs1 hz1).trans ?_
    exact div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  · have A := hs L hL s z hs1 hz1 h
    have B := hs L hL z s hz1 hs1 (by rw [add_comm]; exact h)
    rw [cutK_comm L (z + 1), cutK_comm L (z - 1), cutK_comm L z s] at B
    have e : lap2 (cutK L) s z
        = (cutK L (s + 1) z + cutK L (s - 1) z - 2 * cutK L s z)
          + (cutK L s (z + 1) + cutK L s (z - 1) - 2 * cutK L s z) := by
      unfold lap2; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add A B).trans ?_)
    rw [← add_div, ← two_mul]
    exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

theorem cutKernel_closed : CutKernel :=
  cutKernel_holds kernelLap_holds cutoffFacts_holds cutSecond_closed

end DimRed.Later
