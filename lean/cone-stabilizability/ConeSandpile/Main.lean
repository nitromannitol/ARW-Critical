/-
The divisible sandpile on cones: all statements.
-/
import ConeSandpile.Root
import ConeSandpile.Procedure
import ConeSandpile.Parallel
import ConeSandpile.Barrier
import ConeSandpile.Subharm
import ConeSandpile.Parts
import ConeSandpile.Row
import ConeSandpile.Sum
import ConeSandpile.Swap

namespace ConeSandpile

/-- All statements of `Statements.lean`. -/
theorem cone_main :
    SupersolutionCriterion ∧ ParallelCriterion ∧ LegalCriterion ∧ ConeTheorem ∧
      ConeTheoremTwo ∧ PaperConeHalf :=
  cone_of_pieces procedurePiece parallelPiece barrierPiece subharmPiece partsPiece rowPiece
    sumPiece swapPiece

#print axioms cone_main

end ConeSandpile
