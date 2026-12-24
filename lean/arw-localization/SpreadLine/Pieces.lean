/-
The pieces of spread and localization in every dimension `d ≥ 1`, as `def ... : Prop`. A piece
`A → B → X` is proved by deriving `X` from `A` and `B`. A premise is another open piece; theorems that
are already closed for every `d ≥ 1` are not listed as premises. The forms `...All` are in Forms.lean.

On the line the proof is the one for `d ≥ 2` with other scales: `G_Q(j, j) ≤ m` on an interval of
length `m` replaces `log (2m)`, and (T5) holds for small intervals only.
-/
import SpreadLine.Statements
import SpreadLine.Forms
import SandpileSpread.Pieces

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim
open scoped Topology NNReal ENNReal Classical

namespace SpreadLine

/-! ## 1. The density of a small cube -/

/-- `T5ProbFor` (critical-densities/HighDim/Ident/Pieces.lean) for all small `α`. On the line the cube
has side `⌊α R⌋`, and `p:high` needs `b R^2 ≥ C (α R)^2`. -/
def T5ProbSmall {d : ℕ} [NeZero d] (m : Model d) : Prop :=
  ∀ A M : ℝ, 0 < A → 1 ≤ M → ∀ (p : ℝ≥0) (ρ : ℝ), ρ ∈ Set.Icc (0 : ℝ) 1 →
    Concentrates d m.nu ρ → ∀ b γ : ℝ, 0 < b → 0 < γ → ∃ α0 : ℝ, 0 < α0 ∧
      ∀ α : ℝ, 0 < α → α ≤ α0 →
        ExpSmall (poissonInput m p) fun R => {ω | ∃ t : Tuple d,
          Stabilizes m ⌈A * R⌉₊ M R ω.1 ω.2 t ∧ ¬ T5 ⌈A * R⌉₊ R b γ α ρ t}

/-- The law of the bits is the same on every set: fair parities for the sandpile, independent bits of
mean `λ/(1+λ)` for the walk. `Concentrates` speaks of the cubes with corner `0`, (T5) of all cubes. -/
def SameBits {d : ℕ} (m : Model d) : Prop :=
  (∀ V : Finset (Site d), m.nu V = parityBits) ∨
    ∃ lam : ℝ, 0 < lam ∧ ∀ V : Finset (Site d), m.nu V = iidBits fun _ => lam / (1 + lam)

/-- **L1** (`e:high` on small cubes). As `T5Gen`. -/
def LocalDensity : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ m : Model d, ModelFacts m → SameBits m → HighForAll m →
    T5CoverFor m → T5ProbSmall m

/-! ## 2. The density of the limit

**L2** is `EtaRhoAll`. As `EtaRho`, with `j` so large that the fixed cube holds a small one. -/

/-! ## 3. The gradient of the Green function

**L3a** is `GradGreenAll`. -/

/-- **L3b.** The two bounds on the directions. -/
def DirPiece : Prop := GradGreenAll → DirLpProbAll ∧ DirLpBoundAll

/-- **L3c.** The two bounds on sums over the steps. -/
def StepPiece : Prop := StepDirProbAll ∧ FluctDirProbAll

/-! ## 4 and 5. Visit counts, parities and `p:high` -/

/-- **L4a** is `WalkConcAll`; **L4b**, the parities. -/
def ParityPiece : Prop := WalkConcAll → WalkParityAll

/-- **L4c.** `p:high` for the walk. -/
def HighWalk : Prop :=
  WalkConcAll → ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ lam : ℝ, 0 < lam → HighForAll (arwModel d lam)

/-- **L5a.** `p:high` for the sandpile and for its woven lists. -/
def HighSandpile : Prop :=
  WalkConcAll → WalkParityAll → ∀ (d : ℕ) [NeZero d], 1 ≤ d →
    HighForAll (ssmModel d) ∧ HighForAll (SandpilePoint.wovenModel d)

/-- What the growth argument uses of a model besides `p:high`. -/
structure ModelBase {d : ℕ} [NeZero d] (m : Model d) : Prop where
  facts : ModelFacts m
  meas : EventMeasLocalFor m
  cover : T5CoverFor m

/-- **L5b.** The three models. -/
def BasePiece : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → (∀ lam : ℝ, 0 < lam → ModelBase (arwModel d lam)) ∧
    ModelBase (ssmModel d) ∧ ModelBase (SandpilePoint.wovenModel d)

/-! **L5c** is `SsmTupleAll`. -/

/-! ## 6. The potential of the input, compactness, the limit equation

**L6a** is `PoissonPotAll`. -/

/-- **L6b.** -/
def CompactPiece : Prop := DirLpBoundAll → CompactAll

/-- **L6c.** -/
def PdePiece : Prop := EtaRhoAll → PdeAll

/-! ## 7. Local growth -/

/-- `CondListFor` with (T5) for all large `j`. -/
def CondListLarge {d : ℕ} [NeZero d] (m : Model d) : Prop :=
  ∀ A M : ℝ, 0 < A → 1 ≤ M → ∀ (p : ℝ≥0) (ρ : ℝ), ρ ∈ Set.Icc (0 : ℝ) 1 →
    Concentrates d m.nu ρ →
    ∀ D : Set (E d → ℝ), D.Countable → (∀ φ ∈ D, IsTest A φ) →
    ∃ C6 : ℝ, ∃ T : ℕ → ℕ → Set ((Site d → ℕ) × (Site d → m.α)),
      (∀ i, ExpSmall (poissonInput m p) (T i)) ∧
      ∀ s : Seq m, Tendsto s.R atTop atTop → (∀ k, 1 ≤ s.R k) →
        (∀ k, Stabilizes m ⌈A * s.R k⌉₊ M (s.R k) (s.ν0 k) (s.ω k) (s.t k)) →
        (∀ i, ∀ᶠ k in atTop, (s.ν0 k, s.ω k) ∉ T i (s.R k)) →
        s.Basic A M p ∧ T3cond s A M D ∧ T4cond s A M C6 ∧ T5condLarge s A ρ

/-- **L7a.** As `CondGen`. -/
def CondPiece : Prop :=
  DirLpProbAll → StepDirProbAll → FluctDirProbAll → PoissonPotAll →
    ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ m : Model d, ModelFacts m → T5ProbSmall m → CondListLarge m

/-- **L7b.** As `GrowGen`, with the maximum principle `GrowMaxC` on the line inside. -/
def GrowPiece : Prop :=
  CompactAll → PdeAll → ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ m : Model d, ModelFacts m →
    EventMeasLocalFor m → CondListLarge m → Grow m

/-! ## 8. Empty paths

`WalkConcAll` gives the finiteness of the odometer in a box, as in `BoxFinite`. -/

/-- **L8a.** The walk. -/
def EmptyWalk : Prop :=
  WalkConcAll → ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ lam : ℝ, 0 < lam → Grow (arwModel d lam) →
    EmptyPath (arwModel d lam)

/-- **L8b.** The woven lists. -/
def EmptyWoven : Prop :=
  WalkConcAll → ∀ (d : ℕ) [NeZero d], 1 ≤ d → Grow (SandpilePoint.wovenModel d) →
    EmptyPath (SandpilePoint.wovenModel d)

/-! ## 9. The density and the last block

**L9a** is `RhoEqARWAll`; **L9b** is `BallTransferAll`, `BoxTailAll`, `TailZdAll`, `MomentsAll`,
`ConfinementAssemblyAll`. -/

/-- **L9c.** `SandpileSpread.BoxTailPiece` for every `d ≥ 1`. -/
def BoxTailSAll : Prop :=
  SOdoBasics → SsmTupleAll → ∀ (d : ℕ) [NeZero d], 1 ≤ d →
    GrowFor (ssmModel d) (rhoCS d) → SandpileSpread.BoxTailS d

/-! ## 10. Localization -/

/-- **L10.** -/
def LocalizationPiece : Prop := SpreadARWAll → LocalizationAll

/-! ## All pieces -/

structure LinePieces : Prop where
  localDensity : LocalDensity
  etaRho : EtaRhoAll
  gradGreen : GradGreenAll
  dir : DirPiece
  step : StepPiece
  walkConc : WalkConcAll
  parity : ParityPiece
  highWalk : HighWalk
  highSandpile : HighSandpile
  base : BasePiece
  ssmTuple : SsmTupleAll
  poissonPot : PoissonPotAll
  compact : CompactPiece
  pde : PdePiece
  cond : CondPiece
  grow : GrowPiece
  emptyWalk : EmptyWalk
  emptyWoven : EmptyWoven
  rhoEq : RhoEqARWAll
  ballTransfer : BallTransferAll
  boxTail : BoxTailAll
  tailZd : TailZdAll
  moments : MomentsAll
  confinement : ConfinementAssemblyAll
  boxTailS : BoxTailSAll
  localization : LocalizationPiece

end SpreadLine
