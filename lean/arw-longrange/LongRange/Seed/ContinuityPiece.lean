import LongRange.StageBSeed
import LongRange.Seed.ContinuityCore

/-!
# Single seed: from the Laplace transforms to the tails

This is the continuity statement proved in the development of the seeded walk in high dimension
(`HighDimSeeded.Proofs.Continuity`, folder `lean/arw-high-dimension` of the same repository).
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

theorem ContinuityPiece_holds : ContinuityPiece := by
  intro lam hlam a μ hμ n hn h x hx
  refine ArwLongrange.Continuity.ContinuityStmt_holds lam hlam a n hn μ hμ (fun t ht => ?_) x hx
  have e : ∀ (z : ℝ) (X : ℝ≥0∞), ArwLongrange.Continuity.expNeg z X = lapl z X := fun z X => by
    simp only [ArwLongrange.Continuity.expNeg, lapl, neg_mul]
  simp only [e]
  exact h t ht

end StageB
end ArwLongrange
