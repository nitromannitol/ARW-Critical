import StoredChipsThreshold.RequiredJumps
import StoredChipsThreshold.Claims

/-!
`WalkCompletion`. The visits of the walks of the input, completed to exit, are the jumps plus
the visits of the walks that carry the terminal particles on along the unused directions. The jump
counts are at most the visits; the jumps plus the second visits solve the equation of the walks; and
the visits minus the jumps solve the equation of the second walks. The visits may be infinite, the
jump counts are finite.
-/

open ArwMonotonicity ArwDensity ArwStacks

namespace HeightStacks.Threshold

open TwoStage

theorem walkCompletion_holds : WalkCompletion := by
  intro R d _ V t e b hb hfin
  obtain ⟨u, hu⟩ : ∃ u : Site d → ℕ, u = madeJumps V t (e, b) := ⟨_, rfl⟩
  have hU : jumps V t e b = fun x => (u x : ℕ∞) := by
    funext x
    rw [hu]
    exact (ENat.natCast_toNat (hfin x)).symm
  obtain ⟨η, hη⟩ : ∃ η : Site d → ℕ, η = fun x => (terminal V t (e, b) x : ℕ) := ⟨_, rfl⟩
  have hA : ∀ x, arrived V t (e, b) x = if x ∈ V then t x + deliver V e u x else 0 := by
    intro x
    rw [hu]
    rfl
  have hux : ∀ x ∈ V, u x + η x = t x + deliver V e u x := by
    intro x hx
    have h1 := fixed_nat hU hx
    have h2 := needed_add_height (hb x).1 (hb x).2 (t x + deliver V e u x)
    have h3 : η x = (b x (t x + deliver V e u x) : ℕ) := by
      rw [hη]
      change (b x (arrived V t (e, b) x) : ℕ) = _
      rw [hA, ite_eq_left hx]
    omega
  have hη0 : ∀ x ∉ V, η x = 0 := by
    intro x hx
    rw [hη]
    change (b x (arrived V t (e, b) x) : ℕ) = 0
    rw [hA, ite_eq_right hx, (hb x).1]
    rfl
  obtain ⟨W, hW⟩ : ∃ W, W = jumps V t e (fun _ => store 0) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = jumps V η (after e u) (fun _ => store 0) := ⟨_, rfl⟩
  have hWfix : required V t e (fun _ => store 0) W = W := by rw [hW, required_jumps]
  have hZfix : required V η (after e u) (fun _ => store 0) Z = Z := by rw [hZ, required_jumps]
  have hUW : ∀ x, (u x : ℕ∞) ≤ W x := by
    have h1 : jumps V t e b ≤ W := by
      refine jumps_le _ _ _ _ fun x => ?_
      by_cases hx : x ∈ V
      · conv_rhs => rw [← hWfix]
        rw [required_of_mem hx, required_of_mem hx]
        refine upto_le fun n hn => le_trans (b := (needed (store 0) n : ℕ∞)) ?_ (le_upto hn)
        have h2 := needed_add_height (hb x).1 (hb x).2 n
        rw [needed_store, Nat.cast_le]
        omega
      · rw [required_of_notMem hx]
        exact bot_le
    intro x
    have h2 := h1 x
    rwa [hU] at h2
  have hWUZ : W ≤ fun x => (u x : ℕ∞) + Z x := by
    rw [hW]
    refine jumps_le _ _ _ _ fun x => ?_
    by_cases hx : x ∈ V
    · have h1 : Z x = (η x : ℕ∞) + ∑ y ∈ V, upto (sentTo (after e u) y x) (Z y) := by
        conv_lhs => rw [← hZfix]
        rw [required_of_mem hx, upto_store_zero]
      rw [required_of_mem hx, upto_store_zero, sum_upto_add, h1, ← add_assoc, ← add_assoc,
        ← Nat.cast_add, ← Nat.cast_add, hux x hx]
    · rw [required_of_notMem hx]
      exact bot_le
  have hZW : Z ≤ fun x => W x - u x := by
    rw [hZ]
    refine jumps_le _ _ _ _ fun x => ?_
    by_cases hx : x ∈ V
    · have h1 : W x = (u x : ℕ∞) + ((η x : ℕ∞)
          + ∑ y ∈ V, upto (sentTo (after e u) y x) (W y - u y)) := by
        have h2 : ∑ y ∈ V, upto (sentTo e y x) (W y)
            = (deliver V e u x : ℕ∞) + ∑ y ∈ V, upto (sentTo (after e u) y x) (W y - u y) := by
          rw [← sum_upto_add]
          exact Finset.sum_congr rfl fun y _ => by rw [add_tsub_cancel_of_le (hUW y)]
        conv_lhs => rw [← hWfix]
        rw [required_of_mem hx, upto_store_zero, h2, ← add_assoc, ← add_assoc, ← Nat.cast_add,
          ← Nat.cast_add, hux x hx]
      rw [required_of_mem hx, upto_store_zero]
      refine (ENat.addLECancellable_of_ne_top
        (ENat.natCast_ne_top (u x))).le_tsub_of_add_le_left (le_of_eq h1.symm)
    · rw [required_of_notMem hx]
      exact bot_le
  have hfinal : W = fun x => (u x : ℕ∞) + Z x := by
    funext x
    refine le_antisymm (hWUZ x) ?_
    rw [← add_tsub_cancel_of_le (hUW x)]
    exact add_le_add le_rfl (hZW x)
  change jumps V t e (fun _ => store 0) = jumps V t e b
    + jumps V (fun x => (terminal V t (e, b) x : ℕ)) (after e (madeJumps V t (e, b)))
      (fun _ => store 0)
  rw [← hW, ← hu, ← hη, ← hZ, hU, hfinal]
  rfl

end HeightStacks.Threshold
