/-
The strict lower bound for the density of the driven sandpile (`t:strict`), on every finite set
and in the limit of large cubes, from the proved pieces.
Lines of the text: l.75-80 and l.251 of driven.tex.
-/
import HighDim.Strict.Root
import HighDim.Strict.Rising
import HighDim.Strict.Forbids
import HighDim.Strict.Matching
import HighDim.Strict.Averaging
import HighDim.Strict.Gain
import HighDim.Strict.OneSite
import HighDim.Strict.AllSites
import HighDim.Strict.NegMarks
import HighDim.Strict.LogTwo
import HighDim.Strict.DetCost
import HighDim.Strict.FiniteFrom
import HighDim.Strict.CubeEdges
import HighDim.Strict.Numbers
import HighDim.Strict.LimitStep

namespace ArwHighDim.Strict

/-- The bound on finite sets and the strict bound in the limit, with no hypothesis left. -/
theorem drivenSSMStrict_holds : FiniteBound ∧ DrivenSSMStrict :=
  strict_of Rising_holds Forbids_holds Matching_holds Averaging_holds Gain_holds OneSite_holds
    AllSites_holds NegMarks_holds LogTwo_holds DetCost_holds FiniteFrom_holds CubeEdges_holds
    Numbers_holds LimitStep_holds

end ArwHighDim.Strict
