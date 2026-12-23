/-
Symmetry in final rotors: the statement for the rotated gradients `J α`, that there is no directed circuit on the
dual lattice in a difference of rotated gradients. It is stated for any two systems, so that it covers a true
system and a reference, and two references, also of different periods, once their phases are adjusted.
-/
import FinalRotors.Interfaces

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex

/-- A simple circuit, of either orientation, with all its sites in `S`, along which `F` has one strict
sign. `HasDirIn` of J2.lean for real values. -/
def HasDirReal (S : Set Z2) (F : Fin 2 → Z2 → ℝ) : Prop :=
  ∃ (n : ℕ) (l : Loop n), (∀ i, l.x i ∈ S) ∧
    ((∀ i, 0 < stepVal F (l.x i) (l.d i)) ∨ ∀ i, stepVal F (l.x i) (l.d i) < 0)

/-- 60-130 lines, algebra: the two currents differ by an integer solenoidal field, so `J` of the difference is
a gradient on the dual rectangle and adds to zero round the circuit; then `J (η₁ - η₂)` is `1` (or `-1`) on
every edge, and one of the two orientations has a forbidden dual circuit. -/
def e1_dual : Prop :=
  ∀ (p p' : Z2) (E1 E2 η1 η2 : Fin 2 → Z2 → ℝ),
    (∀ v ∈ Set.Icc p p', divg (fun i x => E1 i x - E2 i x) v = 0) →
    (∀ i x, x ∈ Set.Icc p p' → x + unitStep i ∈ Set.Icc p p' → (∃ n : ℤ, E1 i x - E2 i x = n) ∧
      (η1 i x = 1 / 2 ∨ η1 i x = -(1 / 2)) ∧ (η2 i x = 1 / 2 ∨ η2 i x = -(1 / 2))) →
    (¬ ∃ (n : ℕ) (l : Loop n), (∀ k, l.x k ∈ facesIn (Set.Icc p p')) ∧ ∀ k, stepVal (dualRot η1) (l.x k) (l.d k) < 0) →
    (¬ ∃ (n : ℕ) (l : Loop n), (∀ k, l.x k ∈ facesIn (Set.Icc p p')) ∧ ∀ k, stepVal (dualRot η2) (l.x k) (l.d k) < 0) →
    ¬ HasDirReal (facesIn (Set.Icc p p')) (dualRot (fun i x => (η1 i x - E1 i x) - (η2 i x - E2 i x)))

end FinalRotors
