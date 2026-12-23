import FinalRotors.J4
import FinalRotors.M0

/-!
# The broad ordinary loss of a finite set is finite

The loss grows at most quadratically in the label and the weights of the broad scale decay exponentially.
-/

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex M0

theorem j4_lossFinite_holds : j4_lossFinite := by
  intro q m T σ hσ _ Cst one lam θ X Ω hΩ
  refine DsumOf_ne_top T Cst σ hσ .thirtytwo one lam θ _ Ω hΩ fun ζ x => ?_
  have hf : ∀ d, Lin fun k => stepVal X.E x d - Eref T lam ζ x k d := fun d =>
    (lin_const _).sub ((lin_E T ζ x d).add (lin_const _))
  have hh : ∀ d, Lin fun ℓ => (stepVal X.η x d - stepVal X.E x d) - (stepVal (T.al ζ ℓ) x d - corr lam q m d) :=
    fun d => (lin_const _).sub ((lin_al T ζ x d).sub (lin_const _))
  obtain ⟨L, hL, h⟩ := sum_bound _ (fun _ _ => 0) _ hf (fun _ => lin_const 0) (fun d => (hh d).div_const 2)
  refine ⟨L, hL, fun k ℓ hkl => ?_⟩
  unfold lossF
  rw [abs_neg]
  simpa only [zero_add] using h k ℓ hkl

end FinalRotors

#print axioms FinalRotors.j4_lossFinite_holds
