import FourSectors.Statements

/-!
How the intermediate statements fit together. Each of them is a hypothesis here; they are proved in the other files.
-/

namespace AlignedRotor.FourSectors

/-- `DirectionAll`, the comparison in every direction, from the intermediate statements. -/
theorem directionAll_of_pieces
    (shape : ShapeLog) (obst : ObstQ) (kernel : KernelDiff) (sums : LatticeSums) (cut : CutLemma)
    (gradient : ShapeLog → ObstQ → KernelDiff → LatticeSums → CoarseGradient)
    (sizes : ShapeLog → CoarseGradient → SizeBound ∧ Interior)
    (irrational : Irrational2)
    (crossing : ShapeLog → CutLemma → Interior → Irrational2 → Crossing)
    (longPath : ShapeLog → CutLemma → SizeBound → Interior → LongPath)
    (amplify : Crossing → LongPath → SizeBound → DirectionAll) : DirectionAll :=
  have h := sizes shape (gradient shape obst kernel sums)
  amplify (crossing shape cut h.2 irrational) (longPath shape cut h.1 h.2) h.1

/-- The four sectors, from the intermediate statements. -/
theorem theorem1_of_pieces
    (shape : ShapeLog) (obst : ObstQ) (kernel : KernelDiff) (sums : LatticeSums) (cut : CutLemma)
    (entry : Entry) (east : Step 0) (north : Step 1) (west : Step 2) (south : Step 3)
    (chain : (∀ σ, Step σ) → ColourChain)
    (gradient : ShapeLog → ObstQ → KernelDiff → LatticeSums → CoarseGradient)
    (sizes : ShapeLog → CoarseGradient → SizeBound ∧ Interior)
    (irrational : Irrational2)
    (crossing : ShapeLog → CutLemma → Interior → Irrational2 → Crossing)
    (longPath : ShapeLog → CutLemma → SizeBound → Interior → LongPath)
    (amplify : Crossing → LongPath → SizeBound → DirectionAll)
    (last : Entry → ShapeLog → SizeBound → DirectionAll → ColourChain → Theorem1) :
    FirstEntryUnique ∧ Theorem1 := by
  refine ⟨fun z hz => (entry z hz).1, last entry shape (sizes shape (gradient shape obst kernel sums)).1
    (directionAll_of_pieces shape obst kernel sums cut gradient sizes irrational crossing longPath amplify)
    (chain fun σ => ?_)⟩
  fin_cases σ
  exacts [east, north, west, south]

end AlignedRotor.FourSectors
