/-
Symmetry in final rotors: the two facts about pairings on a torus, used in the
orthogonality estimate. Two statements and the composition in the words of Interfaces.lean.
-/
import FinalRotors.C
import FinalRotors.Interfaces

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex
open scoped ENNReal

/-- The induced ordinary field of a half-edge field: `s(x, d) - s(x + d, -d)` on the two
positive edges at `x`. -/
noncomputable def inducedField (s : Z2 → Fin 4 → ℝ) : Fin 2 → Z2 → ℝ := fun i x =>
  if i = 0 then s x 0 - s (x + unitStep 0) 2 else s x 1 - s (x + unitStep 1) 3

/-- `rf = p(T) - E/2` of a system, on the half-edges. -/
noncomputable def halfRf (X : Sys) : Z2 → Fin 4 → ℝ := fun x d => pdir d (X.arrow x) - stepVal X.E x d / 2

/-- `α = η - E` of a system. -/
noncomputable def alphaF (X : Sys) : Fin 2 → Z2 → ℝ := fun i x => X.η i x - X.E i x

/-- The dot product of two means. -/
def planeDot (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

/-- On a torus, adding up the two ends of every edge turns the half-edge pairing into the usual pairing
against the induced field. Uses the shift invariance of `torusBasics`. -/
def halfPairing : Prop :=
  ∀ q : Z2, q ≠ 0 → ∀ E : Fin 2 → Z2 → ℝ, Periodic q E → ∀ s : Z2 → Fin 4 → ℝ,
    (∀ x z d, s (x + mulG q z) d = s x d) →
    ∑ᶠ x ∈ fund q, ∑ d : Fin 4, stepVal E x d * s x d
      = ∑ᶠ x ∈ fund q, ∑ i, E i x * inducedField s i x

/-- Pairing a solenoidal field with a gradient and averaging over the torus gives
the product of the two mean vectors. The potential `g` is not periodic unless the mean of `G` is zero; `G` is. Uses
`torusBasics` (the number of sites and the shift invariance). -/
def meanPairing : Prop :=
  ∀ q : Z2, q ≠ 0 → ∀ E G : Fin 2 → Z2 → ℝ, Periodic q E → Periodic q G → (∀ x, divg E x = 0) →
    (∃ g : Z2 → ℝ, gradF g = G) →
    avgOn (fund q) (fun x => ∑ i, E i x * G i x) = planeDot (mean q E) (mean q G)

/-- Both facts for a periodic system, in the two pairings of Interfaces.lean. -/
def torusPairings : Prop :=
  ∀ q : Z2, q ≠ 0 → ∀ X : Sys, Periodic q X.E → Periodic q X.η →
    (∀ x z, X.arrow (x + mulG q z) = X.arrow x) → (∀ x, divg X.E x = 0) →
    ((∃ g : Z2 → ℝ, gradF g = alphaF X) →
      avgOn (fund q) (pairingDot X) = planeDot (mean q X.E) (mean q (alphaF X))) ∧
    ((∃ g : Z2 → ℝ, gradF g = inducedField (halfRf X)) →
      avgOn (fund q) (pairingStack X) = planeDot (mean q X.E) (mean q (inducedField (halfRf X))))

theorem torusPairings_of (h1 : halfPairing) (h2 : meanPairing) : torusPairings := by
  intro q hq X hE hη harrow hdiv
  have hα : Periodic q (alphaF X) := by
    intro i x z
    simp only [alphaF, hE i x z, hη i x z]
  have hsh : ∀ (x z : Z2) (i : Fin 2), x + mulG q z + unitStep i = x + unitStep i + mulG q z :=
    fun x z i => add_right_comm _ _ _
  have hstep : ∀ (x z : Z2) (d : Fin 4), stepVal X.E (x + mulG q z) d = stepVal X.E x d := by
    intro x z d
    have hm : ∀ i, x + mulG q z - unitStep i = x - unitStep i + mulG q z :=
      fun i => add_sub_right_comm _ _ _
    simp only [stepVal, hm, hE _ _ z]
  have hrf : ∀ x z d, halfRf X (x + mulG q z) d = halfRf X x d := by
    intro x z d
    simp only [halfRf, harrow, hstep]
  have hind : Periodic q (inducedField (halfRf X)) := by
    intro i x z
    simp only [inducedField, hsh, hrf]
  refine ⟨fun hg => h2 q hq X.E (alphaF X) hE hα hdiv hg, fun hg => ?_⟩
  rw [← h2 q hq X.E _ hE hind hdiv hg]
  unfold avgOn
  congr 1
  exact h1 q hq X.E hE (halfRf X) hrf

end FinalRotors

#print axioms FinalRotors.torusPairings_of
