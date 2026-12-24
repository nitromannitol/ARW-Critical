import Threshold.WJDefs
import Threshold.RunFacts

/-!
A sleep keeps the weight of a state, and a jump from `x` to `y` multiplies it by `f y / f x`.
-/

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwThreshold

variable {d : ℕ}

theorem WJWeightPiece_holds : WJWeightPiece := by
  intro d S f σ x hx hact
  refine ⟨Finset.prod_congr rfl fun y _ => ?_, fun p hp => ?_⟩
  · simp only [useInstr, Function.update_apply]
    split_ifs with h
    · rw [h, count_sleepTry]
    · rfl
  · have hne : nbr x p ≠ x := nbr_ne_self x p
    obtain ⟨k, hk⟩ : ∃ k, σ x = some (k + 1) := by
      cases h : σ x with
      | none => rw [h] at hact; simp [actives] at hact
      | some m =>
        rw [h] at hact
        exact ⟨m - 1, congrArg some (by simp [actives] at hact; omega)⟩
    set η := useInstr d x (some p) σ with hη
    have hx' : count (η x) = k := by
      simp only [hη, useInstr, Function.update_of_ne hne.symm, Function.update_self, hk]
      simp [actives, count]
    have hy' : count (η (nbr x p)) = count (σ (nbr x p)) + 1 := by
      simp only [hη, useInstr, Function.update_self, Function.update_of_ne hne, count_arrive']
    have hz : ∀ z, z ≠ x → z ≠ nbr x p → η z = σ z := by
      intro z h1 h2
      simp only [hη, useInstr, Function.update_of_ne h1, Function.update_of_ne h2]
    have hmem : nbr x p ∈ S.erase x := Finset.mem_erase.2 ⟨hne, hp⟩
    have split : ∀ ζ : Site d → Option ℕ, weight S f ζ
        = f x ^ count (ζ x) * (f (nbr x p) ^ count (ζ (nbr x p))
          * ∏ z ∈ (S.erase x).erase (nbr x p), f z ^ count (ζ z)) := by
      intro ζ
      rw [weight, ← Finset.mul_prod_erase S _ hx, ← Finset.mul_prod_erase (S.erase x) _ hmem]
    have hrest : ∏ z ∈ (S.erase x).erase (nbr x p), f z ^ count (η z)
        = ∏ z ∈ (S.erase x).erase (nbr x p), f z ^ count (σ z) := by
      refine Finset.prod_congr rfl fun z hz' => ?_
      obtain ⟨h2, h1, -⟩ := Finset.mem_erase.1 hz' |>.imp_right Finset.mem_erase.1
      rw [hz z h1 h2]
    have hcx : count (σ x) = k + 1 := by rw [hk]; rfl
    rw [split η, split σ, hx', hy', hrest, hcx, pow_succ, pow_succ]
    ring

end ArwThreshold
