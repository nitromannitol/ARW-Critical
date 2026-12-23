/-
Symmetry in final rotors: the phase, the phase correction and the corrected fields. Four statements, all
algebra; none has an estimate and none uses another.

That there is no directed circuit in a difference of currents is `j1_true` and `j1_ref` of Interfaces.lean.
The same fact for the rotated gradients `J α` is in E1b.lean.
-/
import FinalRotors.Interfaces

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex

/-- `W z`, the linear map `W = L - L₀`. -/
noncomputable def Wsl (lam : ℂ) (q m z : Z2) : ℂ := (lam - toC m / (starRingEnd ℂ) (toC q)) * (starRingEnd ℂ) (toC z)

/-- `E_k` with the phase of each site, `E_k(y; ζ_y)`: the field of the first half of the phase correction. -/
noncomputable def syncE {q m : Z2} (T : TorusFields q m) (lam θ : ℂ) (k : Z2) : Fin 2 → Z2 → ℝ :=
  fun i y => T.E (zetaAt T lam θ y) k i y

/-- `α_ℓ(y; ζ_y)`: the field of the second half of the phase correction. -/
noncomputable def syncAl {q m : Z2} (T : TorusFields q m) (lam θ : ℂ) (ℓ : Z2) : Fin 2 → Z2 → ℝ :=
  fun i y => T.al (zetaAt T lam θ y) ℓ i y

/-- The phase correction. -/
def e1_sync : Prop :=
  ∀ (q m : Z2) (T : TorusFields q m), q ≠ 0 → ∀ (lam θ : ℂ) (x z : Z2),
    zetaAt T lam θ (x + z) = zetaAt T lam θ x + (starRingEnd ℂ) (toC q) * Wsl lam q m z ∧
    (∀ k i, syncE T lam θ k i (x + z) = T.E (zetaAt T lam θ x) k i (x + z) + constField (Wsl lam q m z) i (x + z)) ∧
    ∀ ℓ i, syncAl T lam θ ℓ i (x + z) = T.al (zetaAt T lam θ x) ℓ i (x + z) - constField (Wsl lam q m z) i (x + z)

/-- The classes: the first field is solenoidal, the second is a
gradient, and their sum is the periodic orientation of `(k, ℓ)`. -/
def e1_fields : Prop :=
  ∀ (q m : Z2) (T : TorusFields q m), q ≠ 0 → ∀ (lam θ : ℂ) (k ℓ : Z2),
    (∀ x, (∃ n : ℤ, syncE T lam θ k 0 x - (θ + lam * (starRingEnd ℂ) (toC x)).re = n) ∧
      ∃ n : ℤ, syncE T lam θ k 1 x - (θ + lam * (starRingEnd ℂ) (toC x)).im = n) ∧
    (∀ x, divg (syncE T lam θ k) x = 0) ∧
    (∃ g : Z2 → ℝ, ∀ i x, syncAl T lam θ ℓ i x = g (x + unitStep i) - g x) ∧
    ∀ i x, syncE T lam θ k i x + syncAl T lam θ ℓ i x = etaRef T k ℓ i x

/-- The differences from the true fields are integers. -/
def e1_true : Prop :=
  ∀ (q m : Z2) (T : TorusFields q m), q ≠ 0 → ∀ (lam θ : ℂ) (B : Set Z2) (X : Sys), IsSystem B lam θ X →
    ∀ (i : Fin 2) (x : Z2), x ∈ B →
      (∀ k, ∃ n : ℤ, X.E i x - syncE T lam θ k i x = n) ∧
      (x + unitStep i ∈ B → ∀ ℓ, ∃ n : ℤ, (X.η i x - X.E i x) - syncAl T lam θ ℓ i x = n)

/-- The corrected fields `E_k°`, `α_ℓ°` at a vertex, the size of
the correction, and the zero sums of the corrected and of the unshifted currents. -/
def e1_corr : Prop :=
  ∀ (q m : Z2) (T : TorusFields q m), q ≠ 0 → ∀ (lam θ : ℂ) (x k ℓ : Z2),
    let ζ := zetaAt T lam θ x
    (∀ d, Eref T lam ζ x k d = stepVal (syncE T lam θ k) x d) ∧
    (∀ d, stepVal (T.al ζ ℓ) x d - corr lam q m d = stepVal (syncAl T lam θ ℓ) x d) ∧
    (∀ d, |corr lam q m d| ≤ epsOf lam q m / NN q) ∧
    ∑ d : Fin 4, Eref T lam ζ x k d = 0 ∧
    ∀ ζ' : ℂ, ∑ d : Fin 4, stepVal (T.E ζ' k) x d = 0

end FinalRotors
