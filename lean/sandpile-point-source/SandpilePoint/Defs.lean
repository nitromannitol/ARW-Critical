/-
The stochastic sandpile started from a point source, read as activated random walk on woven
instruction lists: at every site the entries number 0, 3, 6, ... are sleep attempts and the other
entries are the directions of the sandpile in order.

Definitions only.
-/
import HighDim.Ident.Theorem
import ArwPoint.Main

open MeasureTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim
open scoped NNReal ENNReal

namespace SandpilePoint

/-- The law of the entry number `i` of a woven list: a sleep attempt if `3` divides `i`, and a jump
in a uniform direction otherwise. -/
noncomputable def stepLaw (d : ℕ) (i : ℕ) : Measure (Instr d) :=
  if i % 3 = 0 then Measure.dirac none else (arrowLaw d).map some

/-- Independent woven lists with uniform directions at every site. -/
noncomputable def wovenMeasure (d : ℕ) : Measure (Site d → ℕ → Instr d) :=
  Measure.infinitePi fun _ : Site d => Measure.infinitePi fun i : ℕ => stepLaw d i

/-- The woven list with parity `0` at every site. -/
def woven {d : ℕ} (a : Site d → ℕ → Fin d × Bool) : Site d → ℕ → Instr d :=
  weave (fun _ => false) a

/-- Activated random walk with the law of the woven lists. The reference law of the occupied sites
is that of the sandpile. -/
noncomputable def wovenModel (d : ℕ) [NeZero d] : Model d where
  α := ℕ → Instr d
  μ := wovenMeasure d
  arrow := (arwModel d 1).arrow
  jumps := (arwModel d 1).jumps
  occ := (arwModel d 1).occ
  nu _ := parityBits

/-- The expected number of jumps from `x` when `V` is stabilized with at most `K` jumps per site. -/
noncomputable def capMW (d : ℕ) (V : Finset (Site d)) (K : ℕ) (h : Site d → ℕ) (x : Site d) : ℝ :=
  ∫ ins, (capJumps d V K (h, ins) x : ℝ) ∂wovenMeasure d

/-- The expected number of particles which stay at `x`. -/
noncomputable def capRW (d : ℕ) (V : Finset (Site d)) (K : ℕ) (h : Site d → ℕ) (x : Site d) : ℝ :=
  ∫ ins, (capRet d V K (h, ins) x : ℝ) ∂wovenMeasure d

/-- Theorem `main` for the stochastic sandpile, `d ≥ 2`, without a premise. -/
def MainSandpile : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    0 < rhoCS d ∧ rhoCS d ≤ 1 ∧
      MainFor d (arrowMeasure d) (sVisited d) (fun n ins => sOdometer d (sSource d n ins)) (rhoCS d)

end SandpilePoint
