/-
The inner statements of the proof of `spread.tex` (SHA256 a1a44142240199b0) for activated random
walk, as definitions and `def ... : Prop`. "l." are line numbers of the text.
-/
import Spread.Statements
import ArwPoint.StatementsInner2
import Thermodynamic.Statements
import ArwDensity.MissPieces

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped NNReal ENNReal Classical

namespace ArwSpread

/-- `u_V(x)` (l.52): the number of jumps from `x` when the finite set `V` is stabilized, `⊤` if
the number of instructions is infinite. It is `(arwModel d lam).jumps V ω.1 ω.2 x` for every
`lam`. -/
noncomputable def jumpsV (d : ℕ) (V : Finset (Site d)) (ω : Stacks d) (x : Site d) : ℕ∞ :=
  if odoV d V ω x = ⊤ then ⊤ else (jumpsOut d ω x (odoV d V ω x).toNat : ℕ∞)

/-- The instruction lists for which every finite stabilization is finite, and every list has
infinitely many jump instructions. It holds almost surely (`TameAE`). -/
def Tame (d : ℕ) (ins : Site d → ℕ → Instr d) : Prop :=
  (∀ y, {j | ins y j ≠ none}.Infinite) ∧
    ∀ (V : Finset (Site d)) (h : Site d → ℕ) (x : Site d), odoV d V (h, ins) x ≠ ⊤

/-- `p:grow` (spread.tex l.321-335) at the density `ρ_c`, from `ArwPoint.Grow`. -/
def GrowAtRhoC : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ lam : ℝ, 0 < lam → GrowFor (arwModel d lam) (rhoC d lam)

/-- `p:empty` (l.390-392) at the density `ρ_c`, from `ArwPoint.EmptyPath`. -/
def EmptyAtRhoC : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ lam : ℝ, 0 < lam → EmptyPathFor (arwModel d lam)

/-- The bound `e:tail` (l.356-358), at every site of every lattice cube. -/
def BoxTailAt (d : ℕ) (lam : ℝ) : Prop :=
  ∀ p : ℝ≥0, p < rhoC d lam → ∃ C c : ℝ, 0 < c ∧
    ∀ V : Finset (Site d), IsCube V → ∀ x : Site d, ∀ R0 : ℕ, 1 ≤ R0 →
      stackMeasure d lam p {ω | ((R0 ^ 2 : ℕ) : ℕ∞) ≤ jumpsV d V ω x}
        ≤ ENNReal.ofReal (C * Real.exp (-c * R0))

end ArwSpread
