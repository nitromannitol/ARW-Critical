import StoredChipsGroups.Claims

/-!
One chip added to the configuration `q η + ξ` at the site `i`.

The remainder at `i` goes up by one modulo `q`, and the quotient at `i` gets one waiting chip
exactly when the remainder wraps. In the other case no chip waits, and the cyclic rule stays at the
heights `η`. The equality of the end laws of the groups and of the cyclic rule gives the rest.
-/

namespace StoredChips.Groups

/-- From a state in which no chip waits the stabilization ends at once. -/
private lemma ends_zero {R : Rule} {d : ℕ} [NeZero d] {V : Finset (Site d)}
    (η η' : Heights R V) :
    StoredChips.ends ((η, 0) : State R V) η' = if η' = η then 1 else 0 := by
  have hs : StoredChips.step ((η, 0) : State R V) = PMF.pure (η, 0) := by
    unfold StoredChips.step
    rw [dite_eq_right]
    simp
  have hr : ∀ t, StoredChips.run t ((η, 0) : State R V) = PMF.pure (η, 0) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change (StoredChips.step ((η, 0) : State R V)).bind (StoredChips.run t) = _
      rw [hs, PMF.pure_bind, ih]
  have he : ∀ t, (StoredChips.run t ((η, 0) : State R V) (η', 0)).toReal
      = if η' = η then 1 else 0 := by
    intro t
    rw [hr, PMF.pure_apply]
    by_cases h : η' = η <;> simp [h]
  unfold StoredChips.ends
  simp only [he, ciSup_const]

/-- One chip at `i` raises the remainder at `i` by one modulo `q`; the quotient gets a chip exactly
when the remainder wraps. -/
theorem oneChipAdded : EndLaws → OneChipAdded := by
  intro hG2 q a ha d _ hq V i η η' ξ ξ'
  set r : V → Fin q := Function.update ξ i ⟨((ξ i : ℕ) + 1) % q, Nat.mod_lt _ hq⟩ with hr
  have hval : ∀ j, val (join ha η ξ) j = q * (η j : ℕ) + (ξ j : ℕ) := fun _ => rfl
  have hri : (r i : ℕ) = ((ξ i : ℕ) + 1) % q := by rw [hr, Function.update_self]
  have hrj : ∀ j, j ≠ i → r j = ξ j := fun j hj => by rw [hr, Function.update_of_ne hj]
  have hsj : ∀ j, j ≠ i → (Pi.single i 1 : V → ℕ) j = 0 := fun j hj => by simp [hj]
  have hm : ∀ w : V → ℕ, (∀ j, (val (join ha η ξ) + Pi.single i 1 : V → ℕ) j
        = q * ((η j : ℕ) + w j) + (r j : ℕ)) →
      ends q a (val (join ha η ξ) + Pi.single i 1) (val (join ha η' ξ'))
        = if ξ' = r then StoredChips.ends ((η, w) : State (cyc a ha) V) η' else 0 := by
    intro w hw
    rw [show val (join ha η ξ) + Pi.single i 1
      = fun j => q * ((η j : ℕ) + w j) + (r j : ℕ) from funext hw]
    exact hG2 q a ha d hq V (η, w) r η' ξ'
  by_cases hwrap : (ξ i : ℕ) + 1 = q
  · have h0 : (r i : ℕ) = 0 := by rw [hri, hwrap, Nat.mod_self]
    rw [hm (Pi.single i 1) ?_, ite_eq_left hwrap]
    intro j
    by_cases hj : j = i
    · rw [hj]
      simp only [Pi.add_apply, hval, Pi.single_eq_same, h0, mul_add, mul_one, add_zero]
      omega
    · simp only [Pi.add_apply, hval, hsj j hj, hrj j hj, add_zero]
  · have h1 : (r i : ℕ) = (ξ i : ℕ) + 1 :=
      hri.trans (Nat.mod_eq_of_lt (lt_of_le_of_ne (ξ i).isLt hwrap))
    rw [hm 0 ?_, ite_eq_right hwrap, ends_zero]
    intro j
    by_cases hj : j = i
    · rw [hj]
      simp only [Pi.add_apply, hval, Pi.single_eq_same, h1, Pi.zero_apply, add_zero, add_assoc]
    · simp only [Pi.add_apply, hval, hsj j hj, hrj j hj, Pi.zero_apply, add_zero]

end StoredChips.Groups
