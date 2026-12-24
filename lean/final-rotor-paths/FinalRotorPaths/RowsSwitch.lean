/-
The third sentence of Proposition `prop:cardinal`: from any interior exception one can go to the boundary by following
the second flow backwards, with at most one switch to the first flow, and allowing a final step or a switch between
corners of a face. Definitions and `def ... : Prop` only.

`finalRotorCardinal` is the whole proposition, its three sentences.

Notation as in `RowsCardinal.lean`: `v` is `rotCount A u`, `T = topDir u`, `T' = topDir v`, `X` is
`exceptionalSet A u`, the first flow `F` is `diffF`, `I_n` is `inner4 A`, the boundary is `nearestBoundary A`, the sites
of `A` that are not in `I_n`.
-/
import FinalRotorPaths.RowsCardinal

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit

/-! ### The steps -/

/-- The face from which the second flow enters `x`: the face on the right of `T'(x)`. -/
noncomputable def entryFace (A : Set Z2) (u : Z2 → ℕ) (x : Z2) : Z2 :=
  Loop.face x (topDir (rotCount A u x) - 1)

/-- `c` is one of the four corners of the face `f`. -/
def IsCorner (f c : Z2) : Prop := ∃ q : Fin 4, c = faceCorner f q

/-- One step backwards along the second flow, from `x` to an interior exception `y`: the second flow runs from `y`
through the face `entryFace A u x` to `x`. -/
def SecondBack (A : Set Z2) (u : Z2 → ℕ) (x y : Z2) : Prop :=
  y ∈ inner4 A ∧ y ∈ exceptionalSet A u ∧
    SecondStep (fun z => (u z : ℤ)) (fun z => (rotCount A u z : ℤ)) y x

/-- One step with the first flow, from a site of `I_n` to a nearest neighbour which is exceptional. A path of such steps
stops when it leaves `I_n`. -/
def FirstForward (A : Set Z2) (u : Z2 → ℕ) (a b : Z2) : Prop :=
  a ∈ inner4 A ∧ b ∈ exceptionalSet A u ∧ ∃ d : Fin 4, b = a + step d ∧ 0 < diffF A u a d

/-- The same against the first flow. By `rowL1` the condition says that `F` is positive from `b` to `a`. -/
def FirstBackward (A : Set Z2) (u : Z2 → ℕ) (a b : Z2) : Prop :=
  a ∈ inner4 A ∧ b ∈ exceptionalSet A u ∧ ∃ d : Fin 4, b = a + step d ∧ diffF A u a d < 0

/-- From `c` the first flow leads to the boundary, both forwards and backwards; no path changes its direction. -/
def FirstFlowToBoundary (A : Set Z2) (u : Z2 → ℕ) (c : Z2) : Prop :=
  (∃ b ∈ nearestBoundary A, Relation.ReflTransGen (FirstForward A u) c b) ∧
    ∃ b ∈ nearestBoundary A, Relation.ReflTransGen (FirstBackward A u) c b

/-- The path of the third sentence. The second flow is followed backwards from `x` through interior exceptions to `y`,
perhaps with no step. The face from which the second flow enters `y` has an exceptional corner `c`, which may be `y`.
Either `c` is on the boundary: this is the final step between corners of a face, and there is no switch. Or `c` is in
`I_n` and the first flow leads from `c` to the boundary: this is the one switch. All sites of the path are in `X`. -/
def FlowsToBoundary (A : Set Z2) (u : Z2 → ℕ) (x : Z2) : Prop :=
  ∃ y, Relation.ReflTransGen (SecondBack A u) x y ∧
    ∃ c ∈ exceptionalSet A u, IsCorner (entryFace A u y) c ∧
      (c ∈ nearestBoundary A ∨ (c ∈ inner4 A ∧ FirstFlowToBoundary A u c))

/-! ### The proposition -/

/-- **Proposition `prop:cardinal`**, for every `n`. Second sentence: `finalRotorBoundaryPaths`, which also says that the
aggregate exists. First sentence: every site of `I_n` has fired. Third sentence: from every exception in `I_n` the two
flows lead to the boundary, with at most one switch. -/
def finalRotorCardinal : Prop :=
  finalRotorBoundaryPaths ∧
  ∀ (n : ℕ) (A : Set Z2) (u : Z2 → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u →
    (∀ x ∈ inner4 A, 0 < u x) ∧
    ∀ x ∈ inner4 A, x ∈ exceptionalSet A u → FlowsToBoundary A u x

/-! ### The three last steps -/

/-- **K5s.** From a site of `I_n` at which `F` does not vanish one can follow `F` to the boundary,
forwards and backwards. -/
def rowK5s : Prop :=
  ∀ (n : ℕ) (A : Set Z2) (u : Z2 → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u →
    ∀ x ∈ inner4 A, (∃ d, diffF A u x d ≠ 0) → FirstFlowToBoundary A u x

/-- **K7s.** One step back along the second flow , from an interior exception `x` through the face from
which the second flow enters `x`. A corner of the face is an exception on the boundary; or a corner of the face is an
interior exception at which `F` does not vanish; or the second flow enters the face from an interior exception. -/
def rowK7s : Prop :=
  ∀ (n : ℕ) (A : Set Z2) (u : Z2 → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u →
    ∀ x ∈ inner4 A, x ∈ exceptionalSet A u →
      (∃ c ∈ exceptionalSet A u, IsCorner (entryFace A u x) c ∧
        (c ∈ nearestBoundary A ∨ (c ∈ inner4 A ∧ ∃ d, diffF A u c d ≠ 0))) ∨
      ∃ y, SecondBack A u x y

/-- **K8s.** The proposition, from K1, K5s, K7s and P5. -/
def rowK8s : Prop := finalRotorCardinal

end FinalRotors
