import LongRange.StageBLimit
import LongRange.StageBBridge
import LongRange.StageBIdent

/-!
# The long-range walk, second stage: the root

The two theorems from the end statements of the parts. Each part enters as one hypothesis of the
form "premises imply its end statements". Nothing about any part is proved here.

* `BelowOneStatement` belongs to the first stage.
* `ModelEnds`: the model and preliminaries, among them the walk facts.
* `TreeEnds`: the equation on the tree, `A_h`, the single seed at `r_h`, the expansion in `α`.
* `BridgeEnd`, `ReleaseBlock`: the passage from the random stacks on the torus to the threshold
  stabilization, and the expansion of the released particles.
* `ForestEnd`: the forest on the torus.
* `RootEnd`, `SeedIdentEnd`: the identification of the constants, in two parts.
* `TreeNewPiece`, `TreeAllPiece` (equation on the tree), `WindowPiece`, `TreeSecondPiece`,
  `StrongLinkPiece` (identification; the last rests on the statements on the forest): pieces which
  the two parts of the identification take as premises.
* `LimitsEnd`, `TransferEnd`: the limits on the torus and the passage from `r_h` to `ρ_⋆`.
-/

namespace ArwLongrange
namespace StageB

/-- The end statements of the release part, from the bridge and the walk facts. -/
def ReleaseBlock : Prop :=
  BridgeEnd → WalkMassPiece → WalkTorusPiece → ReleaseEnd ∧ FirstReleaseEnd

theorem mainAndScale_of_blocks
    (hbelow : BelowOneStatement)
    (hmodel : ModelEnds) (htree : TreeEnds) (hbridge : BridgeEnd) (hrel : ReleaseBlock)
    (hforest : ForestEnd) (hroot : RootEnd) (hseed : SeedIdentEnd)
    (hnew : TreeNewPiece) (hvert : TreeAllPiece) (hwin : WindowPiece) (hsec : TreeSecondPiece)
    (hlink : StrongLinkPiece) (hlim : LimitsEnd) (htrans : TransferEnd) :
    MainStatement ∧ ScaleStatement := by
  have hmodel' := hmodel
  have htree' := htree
  obtain ⟨⟨-, -, -, -, -, -, hwalk, -⟩, -, -, -, htorus, hbound⟩ := hmodel'
  obtain ⟨hrank, haug, hah, -⟩ := htree'
  obtain ⟨hR, hfirst⟩ := hrel hbridge hwalk htorus
  obtain ⟨hsecond, hdepth⟩ := hroot haug hah hnew hwin hsec hwalk hbound
  have hfirstClause : IdentTorus :=
    hseed haug hah (hforest hrank haug hR) hnew hvert hwin hlink hwalk htorus
  have hId : IdentBound :=
    ⟨hfirstClause,
      fun d hd lam hlam q h hq hqh => hsecond d hd lam hlam h (hq.trans hqh), hdepth⟩
  obtain ⟨hsus, hloc⟩ := hlim hmodel htree hfirst hId hbelow
  obtain ⟨h2, hall, hscale⟩ := htrans hmodel htree hId hloc
  exact ⟨⟨hloc, h2, hall, hbelow, hsus⟩, hscale⟩

end StageB
end ArwLongrange
