/-
The steps of the proof of `spread.tex`, Theorem `t:main`, for the stochastic sandpile. Definitions
of propositions only. A statement with the suffix `Piece` has the form `A → B → X`: it says that `X`
follows from `A` and `B`. Each is proved in the file of its name. "l." are line numbers of the text.

Parts (i) and (ii) are proved for the sandpile itself. For part (iii) the sandpile is read as
activated random walk on the woven instruction lists of `SandpilePoint.Defs`, only to use the bound
on long paths of departures through an empty region.
-/
import SandpileSpread.Statements
import SandpilePoint.Pieces

open MeasureTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim SandpilePoint
open scoped NNReal ENNReal Classical

namespace SandpileSpread

/-- l.363: from the cubes `{0..n-1}^d`, all large `n`, to the stationary law on the boxes
`B_R`, all `R ≥ 1`. -/
def BoxConcPiece : Prop :=
  ∀ (d : ℕ) [NeZero d] (ρ : ℝ), Concentrates d (fun _ => parityBits) ρ → ConcentrationAt d ρ

/-- The bound `e:tail` (l.356-358), at every site of every lattice cube. -/
def BoxTailS (d : ℕ) [NeZero d] : Prop :=
  ∀ p : ℝ≥0, p < rhoCS d → ∃ C c : ℝ, 0 < c ∧
    ∀ V : Finset (Site d), IsCube V → ∀ x : Site d, ∀ R0 : ℕ, 1 ≤ R0 →
      sLaw d p {ω | ((R0 ^ 2 : ℕ) : ℕ∞) ≤ sOdoV d V ω x}
        ≤ ENNReal.ofReal (C * Real.exp (-c * R0))

/-- l.355-358: the iteration over the scales `2^j R0` and the union bound. -/
def BoxTailPiece : Prop :=
  SOdoBasics → SsmTupleC → ∀ (d : ℕ) [NeZero d], 2 ≤ d → GrowFor (ssmModel d) (rhoCS d) → BoxTailS d

/-- l.359, and part (ii): from the cubes to `ℤ^d`. -/
def TailPiece : Prop := SOdoBasics → ∀ (d : ℕ) [NeZero d], BoxTailS d → OdometerTailS d

/-- l.71: the moments. -/
def MomentsPiece : Prop := ∀ (d : ℕ) [NeZero d], OdometerTailS d → OdometerMomentsS d

/-- A site to which a particle jumps uses an instruction of its woven list. -/
def ArriveC : Prop :=
  ∀ (d : ℕ) [NeZero d] (h : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool) (y : Site d) (k : ℕ),
    (k : ℕ∞) < sOdometer d (h, a) y → odometer d (h, woven a) (nbr y (a y k)) ≠ 0

/-- The comparison with the woven lists gives `ArriveC`. -/
def ArrivePiece : Prop := WeavePiece → ArriveC

/-- The deterministic half of part (iii), l.402-403: if a particle which starts in `B_R` leaves
`B_{2R}`, then some site of `B_{3R}` makes at least `R0^2` jumps from the uncut input, or there is a
long path of departures through an empty region, where `H = ⌊R/10⌋` and `R0 ≤ √θ H`. -/
def ConfineDetC : Prop :=
  ∀ (d : ℕ) [NeZero d] (θ : ℝ), 0 < θ → ∀ R R0 : ℕ, 8 ≤ R →
    (R0 : ℝ) ^ 2 ≤ θ * ((R / 10 : ℕ) : ℝ) ^ 2 →
    ∀ ω : SStacks d, SLeaves d (2 * R) (sCut d R ω) →
      (∃ y ∈ box d (3 * R), ((R0 ^ 2 : ℕ) : ℕ∞) ≤ sOdoV d (box d (3 * R)) ω y) ∨
      ∃ x0 ∈ box d ((5 * R + 3) / 4),
        LongEmptyPath (wovenModel d) θ (R / 10) (7 * R / 4 - (5 * R + 3) / 4) x0 (woven ω.2)

/-- l.402-403: the deterministic half of part (iii). -/
def ConfineDetPiece : Prop := WeavePiece → ArriveC → ConfineDetC

/-- l.403-404: the union bound over the starting sites. -/
def ConfinePiece : Prop :=
  WovenMapW → ConfineDetC → ∀ (d : ℕ) [NeZero d], EmptyPathFor (wovenModel d) → BoxTailS d →
    ConfinementS d

end SandpileSpread
