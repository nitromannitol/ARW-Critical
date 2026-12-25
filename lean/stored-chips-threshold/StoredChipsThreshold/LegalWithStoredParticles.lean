import StoredChipsThreshold.Claims

/-!
`LegalWithStoredParticles`: a list that is legal when `B` particles are stored at every site is
legal for all heights with values up to `B`. After `n` arrivals at least `n - B` jumps are required
whatever the heights are, and exactly `n - B` when `B` particles are stored.
-/

open ArwMonotonicity ArwDensity ArwStacks

namespace HeightStacks.Threshold

/-- A site that stores `B` particles sends every later one. -/
theorem needed_store (B n : ℕ) : needed (store B) n = n - B := by
  induction n with
  | zero => simp [needed]
  | succ n ih =>
    have h : needed (store B) (n + 1) = needed (store B) n + (min n B + 1 - min (n + 1) B) :=
      Finset.sum_range_succ _ n
    rw [h, ih]
    omega

/-- The required jumps are at least the arrivals and the initial height less the present one. -/
theorem add_le_needed_add {B : ℕ} (s : ℕ → Fin (B + 1)) (n : ℕ) :
    n + (s 0 : ℕ) ≤ needed s n + (s n : ℕ) := by
  induction n with
  | zero => simp [needed]
  | succ n ih =>
    have h : needed s (n + 1) = needed s n + ((s n : ℕ) + 1 - (s (n + 1) : ℕ)) :=
      Finset.sum_range_succ _ n
    omega

theorem sub_le_needed {B : ℕ} (s : ℕ → Fin (B + 1)) (n : ℕ) : n - B ≤ needed s n := by
  have h := add_le_needed_add s n
  have h' := (s n).is_le
  omega

theorem legalWithStoredParticles_holds : LegalWithStoredParticles := by
  intro d _ V B b h₁ h e l _ hle hl k hk
  obtain ⟨hV, hc⟩ := hl k hk
  exact ⟨hV, hc.trans_le ((needed_store B _).le.trans
    ((Nat.sub_le_sub_right (Nat.add_le_add_right (hle _) _) B).trans (sub_le_needed _ _)))⟩

end HeightStacks.Threshold
