/-
The law of the stacks: a probability measure, preserved by translations, ergodic for the unit
translation.
-/
import ExtremalInterval.Pieces
import ArwDensity.StackProb
import LatticeProb.Prob.ErgodicTheorems.ZeroOne

open MeasureTheory

namespace ArwExtremal

open ArwDensity ArwMonotonicity

private def move (m : ℤ) (x : Site 1) : Site 1 := fun k => x k + m

private lemma shiftI_eq (m : ℤ) : shiftI m = LatticeProb.coordShift (move m) := rfl

private lemma move_injective (m : ℤ) : Function.Injective (move m) := fun x y h => by
  funext k
  exact add_right_cancel (congrFun h k)

private lemma move_iterate (n : ℕ) (x : Site 1) : (move 1)^[n] x 0 = x 0 + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [move, ih]
    push_cast
    ring

/-- A large translation moves a finite set of sites off itself. -/
private lemma move_off (s : Finset (Site 1)) : ∃ n : ℕ, ∀ x ∈ s, (move 1)^[n] x ∉ s := by
  refine ⟨1 + 2 * ∑ x ∈ s, (x 0).natAbs, fun x hx hmem => ?_⟩
  have h1 : (x 0).natAbs ≤ ∑ x ∈ s, (x 0).natAbs :=
    Finset.single_le_sum (f := fun x : Site 1 => (x 0).natAbs) (fun _ _ => Nat.zero_le _) hx
  have h2 := Finset.single_le_sum (f := fun x : Site 1 => (x 0).natAbs)
    (fun _ _ => Nat.zero_le _) hmem
  simp only [move_iterate] at h2
  omega

theorem pLaw_holds : pLaw := by
  intro lam hlam
  have : IsProbabilityMeasure (instrLaw 1 lam) := isProbabilityMeasure_instrLaw 1 lam le_rfl hlam
  refine ⟨by unfold instrMeasure; infer_instance, fun m => ?_, ?_⟩
  · rw [shiftI_eq]
    exact LatticeProb.measurePreserving_coordShift _ (move_injective m) fun _ => rfl
  · rw [shiftI_eq]
    exact LatticeProb.ergodic_coordShift_infinitePi _ (move_injective 1) (fun _ => rfl) move_off

end ArwExtremal
