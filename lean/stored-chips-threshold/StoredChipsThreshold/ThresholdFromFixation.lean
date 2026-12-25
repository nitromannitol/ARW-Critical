import StoredChipsThreshold.ThresholdFromClaims

/-!
`ThresholdFromFixation`. The threshold is the density. The number `ρ` of the density theorem is at
least `K(0,1) / (1 + K(0,1))`, so it is positive. At every Poisson mean below `ρ` fixation holds
almost surely, and at every mean above `ρ` it does not hold almost surely, so `ρ` is the supremum of
the means at which there is fixation. Nothing is said about the mean `ρ` itself.
-/

open scoped NNReal

namespace HeightStacks.Threshold

open StoredChips (Rule Concentration Fixates rhoc)

/-- The probability of the step from height `0` to height `1` is positive. -/
private lemma up_pos (R : Rule) : 0 < (R.K 0 1).toReal := by
  refine ENNReal.toReal_pos (up_ne_zero R 0 1 ?_) (PMF.apply_ne_top _ _)
  have := R.one_le
  rw [Fin.val_one', Nat.mod_eq_of_lt (show 1 < R.B + 1 by omega)]
  simp

/-- A positive number at which the average height concentrates is the threshold. -/
private lemma rhoc_eq (h5 : FixationBelow) (h6 : FixationFailsAbove) (R : Rule) (d : ℕ) [NeZero d]
    {ρ : ℝ} (hρ : 0 < ρ)
    (hc : Concentration R d ρ) : rhoc R d = ρ := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨0, 0, rfl, h5 R d ρ hc 0 (by simpa using hρ)⟩ ?_ ?_
  · rintro r ⟨p, rfl, hp⟩
    exact le_of_not_gt fun h => h6 R d ρ hc p h hp
  · intro w hw
    obtain ⟨r, hr1, hr2⟩ := exists_between (max_lt hw hρ)
    have hr0 : 0 ≤ r := (le_max_right w 0).trans hr1.le
    exact ⟨r, ⟨⟨r, hr0⟩, rfl, h5 R d ρ hc ⟨r, hr0⟩ hr2⟩, (le_max_left w 0).trans_lt hr1⟩

/-- `ThresholdFromFixation`. -/
theorem thresholdFromFixation_holds : ThresholdFromFixation := by
  intro hD h5 h6 R d _
  obtain ⟨hstat, ρ, hlow, hup, hc⟩ := hD R d
  have hk := up_pos R
  have hρ : 0 < ρ := (div_pos hk (by linarith)).trans_le hlow
  rw [rhoc_eq h5 h6 R d hρ hc]
  exact ⟨hstat, hρ, hup, hc⟩

end HeightStacks.Threshold
