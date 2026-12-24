/-
`PartBRest` from its statements: twelve of them as they stand, and the two long ones from their steps.
-/
import ArwStacks.RestCut

open MeasureTheory

namespace ArwStacks

namespace Rest

universe u v

/-- The statements which are proved in one file each, for every network. -/
def ShortRows : Prop :=
  (∀ (V : Type u) [Fintype V] [DecidableEq V] (A : V → Type v)
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (net : Net V A) (ν : Measure (Bits V)),
    FreshFutureIID net ∧ ZeroAtZero net ∧ MeanJumpsStationary net ν ∧ AdditionsPreserve net ν ∧
    AdditionCocycle net ν ∧ ForwardBackward net ν ∧ GreatestBackward net ν ∧ FlipOneBit net ∧
    OrdinaryCompose net ν ∧ GevMonoZeroBits net) ∧
  (∀ n : ℕ, LineProb n ∧ LineTree n)

theorem PartBRest_of_rows (rows : ShortRows.{u, v}) (step : PieceRunStep.{u, v})
    (stop : PieceRunEnd.{u, v}) (law : PieceRunLaw.{u, v}) (lf : PieceLetterF.{u, v})
    (lg : PieceLetterG.{u, v}) : PartBRest.{u, v} := by
  have zero : AllZeroAtZero.{u, v} := fun V _ _ A _ _ _ net =>
    (rows.1 V A net (MeasureTheory.Measure.dirac fun _ _ => false)).2.1
  have fresh : AllFreshFutureIID.{u, v} := fun V _ _ A _ _ _ net =>
    (rows.1 V A net (MeasureTheory.Measure.dirac fun _ _ => false)).1
  have adds : AllAdditions.{u, v} := fun V _ _ A _ _ _ net ν =>
    have h := rows.1 V A net ν
    ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.1⟩
  have fr : AllForwardRealizes.{u, v} := law (stop step zero) fresh
  have ml : AllMeanLetterJumps.{u, v} := lg lf adds
  refine ⟨fun V _ _ A _ _ _ => ⟨fun net ν => rows.1 V A net ν, fr V A, ml V A⟩, rows.2⟩

end Rest

end ArwStacks
