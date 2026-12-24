/-
The walk odometer, that of stacks without sleep instructions, is monotone in the particles.
-/
import ArwPoint.PiecesB
import ArwPoint.Toppling

open ArwMonotonicity ArwDensity ArwStacks

namespace ArwPoint

variable {d : ℕ}

/-- Without sleep instructions there are no sleepers, and more particles at the start give more
particles at every site after the same list. -/
theorem runList_mono_of_jumps (h h' : Site d → ℕ) (hh : ∀ x, h x ≤ h' x)
    (a : Site d → ℕ → Fin d × Bool) (m : List (Site d)) :
    ∀ z, ∃ k k' : ℕ, (runList d (h, fun y j => some (a y j)) m).1 z = some k ∧
      (runList d (h', fun y j => some (a y j)) m).1 z = some k' ∧ k ≤ k' := by
  induction m using List.reverseRecOn with
  | nil => exact fun z => ⟨h z, h' z, rfl, rfl, hh z⟩
  | append_singleton m b ih =>
    intro z
    obtain ⟨k, k', hk, hk', hle⟩ := ih z
    obtain ⟨j, j', hj, hj', hjj⟩ := ih b
    rw [runList_snoc, runList_snoc]
    dsimp only [toppleAt]
    rw [runList_snd, runList_snd]
    simp only [useInstr]
    set p := a b (m.count b) with hp
    have hbw : nbr b p ≠ b := nbr_ne b p
    by_cases hzw : z = nbr b p
    · subst hzw
      rw [Function.update_self, Function.update_self, Function.update_of_ne hbw,
        Function.update_of_ne hbw, hk, hk']
      exact ⟨k + 1, k' + 1, rfl, rfl, by omega⟩
    rw [Function.update_of_ne hzw, Function.update_of_ne hzw]
    by_cases hzb : z = b
    · subst hzb
      rw [Function.update_self, Function.update_self, hj, hj']
      exact ⟨j - 1, j' - 1, rfl, rfl, by omega⟩
    rw [Function.update_of_ne hzb, Function.update_of_ne hzb]
    exact ⟨k, k', hk, hk', hle⟩

theorem WalkMono_holds : WalkMono := by
  intro d V h h' a hh x
  have hlegal : ∀ l, Legal d V (h, fun y j => some (a y j)) l →
      Legal d V (h', fun y j => some (a y j)) l := by
    intro l hl j hj
    obtain ⟨hmem, hact⟩ := hl j hj
    obtain ⟨k, k', hk, hk', hle⟩ := runList_mono_of_jumps h h' hh a (l.take j) l[j]
    rw [hk] at hact
    refine ⟨hmem, ?_⟩
    rw [hk']
    exact lt_of_lt_of_le hact hle
  exact iSup₂_le fun l hl => le_iSup₂_of_le l (hlegal l hl) le_rfl

end ArwPoint
