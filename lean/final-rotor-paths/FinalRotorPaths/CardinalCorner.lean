/-
The vacant corner in the proof of `prop:cardinal` (`rowK6`): the site opposite to an interior exception cannot be vacant
when the two other corners of the face are not exceptions and the face edges at the corner carry no `F`. The other steps
enter as hypotheses.
-/
import FinalRotorPaths.RowsCardinal
import FinalRotors.S2
import FinalRotors.S3
import FinalRotors.S4

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit

/-- A lattice convex set contains the middle of two of its sites, when it is a site. -/
private theorem corner_mem_of_mid {S : Set Z2} (hS : LatticeConvex S) {x p q : Z2} (hp : p ∈ S) (hq : q ∈ S)
    (h0 : p 0 + q 0 = 2 * x 0) (h1 : p 1 + q 1 = 2 * x 1) : x ∈ S := by
  refine hS x ?_
  have key := (convex_convexHull ℝ (toC '' S))
    (subset_convexHull ℝ _ ⟨p, hp, rfl⟩) (subset_convexHull ℝ _ ⟨q, hq, rfl⟩)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have e : (1 / 2 : ℝ) • toC p + (1 / 2 : ℝ) • toC q = toC x := by
    have h0' : (p 0 : ℝ) + q 0 = 2 * x 0 := by exact_mod_cast h0
    have h1' : (p 1 : ℝ) + q 1 = 2 * x 1 := by exact_mod_cast h1
    apply Complex.ext
    · simp [toC]; linarith
    · simp [toC]; linarith
  rwa [e] at key

/-- The direction of the last departure depends on the count modulo four only. -/
private theorem corner_topDir_eq {m m' : ℤ} (h : m % 4 = m' % 4) : topDir m = topDir m' := by
  unfold topDir
  congr 1
  exact Fin.ext (by simp [h])

/-- **K6.** The vacant corner. -/
theorem rowK6_of (hP1 : rowP1) (hK2 : rowK2) (hC5 : rowC5) : rowK6 := by
  intro n A u H z hzA hw h0X h1X hT hF0 hF1
  have hb := (rotCount_bounds_holds n A u H).1
  have huz : u z = 0 := by
    by_contra h
    exact hzA (used_mem H z (Nat.pos_of_ne_zero h))
  -- the two other corners of the face are occupied
  have h0A : z + step 0 ∈ A := by
    have e : z + ![1, 1] + step 3 = z + step 0 := by
      rw [add_assoc]; exact congrArg (z + ·) (by decide)
    exact e ▸ hw.2 3
  have h1A : z + step 1 ∈ A := by
    have e : z + ![1, 1] + step 2 = z + step 1 := by
      rw [add_assoc]; exact congrArg (z + ·) (by decide)
    exact e ▸ hw.2 2
  have hD4 : ∀ x ∈ A, x ∉ exceptionalSet A u → rotCount A u x = u x ∨ rotCount A u x = u x + 4 := by
    intro x hx hX
    have h := (mem_exceptional_iff_holds n A u H x hx).not.1 hX
    push Not at h
    have := hb x
    omega
  -- at the vacant corner the extra departures include east and omit north
  have hDz : 0 < rotCount A u z ∧ rotCount A u z < 4 := by
    have h := (hb z).2
    have hne : rotCount A u z % 4 ≠ 0 := by
      intro h4
      apply hT
      apply corner_topDir_eq
      rw [huz]
      omega
    omega
  have htz : topDir (u z : ℤ) = 1 := by rw [huz]; decide
  have hk0 : rotK A u z 0 = 1 := by
    rw [hP1.1 n A u H z 0, htz, huz, if_pos]
    have : ((1 : Fin 4) - 0 - 1).val = 0 := by decide
    omega
  have hk1 : rotK A u z 1 = 0 := by
    rw [hP1.1 n A u H z 1, htz, huz, if_neg]
    have : ((1 : Fin 4) - 1 - 1).val = 3 := by decide
    omega
  have hk2 : rotK A u (z + step 0) 2 = 1 := by
    have e : (0 : Fin 4) + 2 = 2 := by decide
    unfold diffF at hF0
    rw [e, hk0] at hF0
    omega
  have hk3 : rotK A u (z + step 1) 3 = 0 := by
    have e : (1 : Fin 4) + 2 = 3 := by decide
    unfold diffF at hF1
    rw [e, hk1] at hF1
    omega
  have hE : rotCount A u (z + step 0) = u (z + step 0) + 4 := by
    rcases hD4 _ h0A h0X with h | h
    · rw [hP1.1 n A u H, h, Nat.sub_self, if_neg (Nat.not_lt_zero _)] at hk2
      omega
    · exact h
  have hN : rotCount A u (z + step 1) = u (z + step 1) := by
    rcases hD4 _ h1A h1X with h | h
    · exact h
    · rw [hP1.1 n A u H, h, Nat.add_sub_cancel_left, if_pos (Fin.isLt _)] at hk3
      omega
  -- the two boundary facts, and convexity at the vacant corner
  have hp : z + step 0 - step 1 ∈ A := (hK2 n A u H).2 _ hE
  have hq : z + step 1 - step 0 ∈ A := used_mem H _ ((hK2 n A u H).1 _ h1A hN)
  refine hzA (corner_mem_of_mid (hC5 n A u H) hp hq ?_ ?_)
  · simp only [Pi.add_apply, Pi.sub_apply]; omega
  · simp only [Pi.add_apply, Pi.sub_apply]; omega

end FinalRotors

#print axioms FinalRotors.rowK6_of
