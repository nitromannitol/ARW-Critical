/-
Theorem `t:main` of `spread.tex` for activated random walk: the root of `Spread/Root.lean` with the
proved statements filled in.

`spreadARW_holds` is `SpreadARW` with no hypothesis. `p:grow` and `p:empty_path` for the walk are
the theorems `ArwPoint.grow_holds` and `ArwPoint.emptyPath_holds`.
-/
import Spread.Root
import Spread.P1
import Spread.P2
import Spread.P3
import Spread.P4
import Spread.P7
import Spread.P8
import Spread.P9
import Spread.P10
import Spread.P11
import Spread.P12
import Spread.P13
import Spread.P14
import Spread.P15
import ArwPoint.TupleBalance
import ArwPoint.SubStab
import ArwPoint.PartA
import ArwPoint.Main
import Thermodynamic.Main

open ArwMonotonicity ArwDensity ArwStacks ArwPoint

namespace ArwSpread

/-- `t:main` for activated random walk, with `p:grow`, `p:empty_path` and the moments of the
odometer as hypotheses. -/
theorem spreadARW_of_open
    (grow : ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ lam : ℝ, 0 < lam → Grow (arwModel d lam))
    (empty : ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ lam : ℝ, 0 < lam → EmptyPath (arwModel d lam))
    (moments : Moments) : SpreadARW :=
  spreadARW_of ArwThermodynamic.densityTheorem rhoEqARW_holds grow empty BallTransfer_holds
    TameAE_holds JumpsMono_holds ShiftCov_holds TupleBalance_holds SubStab_holds Doubling_holds
    ScaleSum_holds BoxTail_holds TailZd_holds moments StableVolume_holds PathBack_holds
    Segment_holds ConfinementAssembly_holds

/-- `t:main` for activated random walk. -/
theorem spreadARW_holds : SpreadARW :=
  spreadARW_of_open grow_holds emptyPath_holds Moments_holds

end ArwSpread
