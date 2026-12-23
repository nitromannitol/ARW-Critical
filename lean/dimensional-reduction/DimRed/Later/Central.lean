/-
The reduction for any central coordinate and every time, from the sorted case of the library.
-/
module

public import DimRed.Later.Root
public import DimRed.MainTheorems
public import DimRed.Support.Symmetry

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

lemma odoUnif_perm (d N t : ℕ) (π : Equiv.Perm (Fin d)) (x : Site d) :
    odoUnif d N t (fun i => x (π i)) = odoUnif d N t x := by
  have h := DimRed.odo_cubeSym d N (fun _ => 2 * (d : ℤ)) (fun _ _ _ => rfl) t π
    (fun _ => true) x
  exact h

theorem centralAll_closed : CentralAll := by
  intro d N t hd hN x j hx hj
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht; rfl
  set x' : Site d := fun i => x (j.succAbove i) with hx'
  set σ : Equiv.Perm (Fin d) := Tuple.sort (fun i => -x' i) with hσ
  have hmono : Monotone ((fun i => -x' i) ∘ σ) := Tuple.monotone_sort _
  have hS : inSimplex d (sideHalf N) (fun i => x' (σ i)) := by
    refine ⟨fun i => hx _, fun i k hik => ?_⟩
    have := hmono hik
    simp only [Function.comp] at this
    exact neg_le_neg_iff.1 this
  set τ : Equiv.Perm (Fin (d + 1)) :=
    finSuccEquivLast.trans ((Equiv.optionCongr σ).trans (finSuccEquiv' j).symm) with hτ
  have hsnoc : (Fin.snoc (fun i => x' (σ i)) 1 : Site (d + 1)) = fun i => x (τ i) := by
    funext i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [Fin.snoc_last]
      have : τ (Fin.last d) = j := by simp [hτ]
      rw [this, hj]
    · rw [Fin.snoc_castSucc]
      have : τ k.castSucc = j.succAbove (σ k) := by simp [hτ]
      rw [this]
  have h := DimRed.dimensional_reduction N d hN hd t ht _ hS
  rw [hsnoc, odoUnif_perm, odoUnif_perm] at h
  exact h

/-- The row as listed. -/
theorem centralAll_holds : LibDimRed → LibCubeSym → CentralAll := fun _ _ => centralAll_closed

end DimRed.Later
