/-
The lower bound of the killed Green function of a centred box, between the origin and a point of
the box of half the side.
-/
import ArwStacks.GreenPointwiseCut
import LatticeProb.Walk.GreenTwoSided.LowerBound

open ArwMonotonicity ArwDensity

namespace ArwStacks

/-- The killed Green function of the box of radius `L` between the origin and a point of the box
of radius `⌊L / 2⌋` is at least `c L^(2-d)`. -/
theorem KilledBoxLower_of : KilledBoxLower := by
  intro d hd
  obtain ⟨c, hc, h⟩ := LatticeProb.GreenTwoSided.killedGreenReal_ge_box (d := d) (by omega) 1
  refine ⟨c, hc, fun L hL i hi => ?_⟩
  have hB : ∀ z ∈ LatticeProb.box d (L / 2 + (L - L / 2)), z ∈ box d L := by
    intro z hz
    refine Fintype.mem_piFinset.2 fun k => Finset.mem_Icc.2 (abs_le.1 ?_)
    have h1 := hz k
    rwa [Nat.add_sub_cancel' (Nat.div_le_self L 2)] at h1
  have h0 : (0 : Site d) ∈ LatticeProb.box d (L / 2) := by
    intro k
    rw [Pi.zero_apply, abs_zero]
    exact Int.natCast_nonneg _
  have hi' : i ∈ LatticeProb.box d (L / 2) := fun k =>
    abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hi k))
  have hmain := h (L / 2) (L - L / 2) (by omega) (by omega) (box d L) hB 0 h0 i hi'
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) hmain
  have he : (2 : ℤ) - d = -((d - 2 : ℕ) : ℤ) := by omega
  have hρ : (0 : ℝ) < ((L - L / 2 : ℕ) : ℝ) := by
    have : 0 < L - L / 2 := by omega
    exact_mod_cast this
  rw [he, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_anti₀ (pow_pos hρ _)
    (pow_le_pow_left₀ hρ.le (Nat.cast_le.2 (Nat.sub_le _ _)) _)

end ArwStacks
