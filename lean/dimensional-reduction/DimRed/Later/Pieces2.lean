/-
Further intermediate statements. Only `def ... : Prop`.
-/
module

public import DimRed.Later.Statements

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

/-- The final heights of the point source are never negative, at every site, the source included
(a site that topples holds at least four grains and loses four). Used beside `RadFacts` for the
lower bound of the Laplacian of the barrier. -/
def SigNonneg : Prop := ∀ (n : ℕ) (x : Site 2), 0 ≤ sig 2 n x

end DimRed.Later
