/-
The pieces of the identification for the stochastic sandpile: statements only. Every piece is a
`def ... : Prop`; its premises are conclusions of other pieces or statements proved earlier (for
activated random walk or for the finite chain). They are proved in the other files of this folder,
and Root.lean derives the theorems from them; the pieces are the fields of `IdentPieces`.
Line numbers "l." are those of driven.tex (SHA256 802fbba52fdb).
-/
import HighDim.Ident.Statements
import ArwPoint.PiecesB

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

/-! ### P1. The bridge to activated random walk -/

/-- **P1** (l.143). The sandpile is activated random walk on the woven lists.
Uses `Instr`, `toppleIns`, `odoV` (ArwDensity/Defs.lean) and `StackPattern_holds`
(ArwPoint/StackPattern.lean). -/
def WeavePiece : Prop :=
  ∀ (d : ℕ) [NeZero d] (lam : ℝ), 0 < lam →
    (∀ π : Site d → Bool, Measurable (weave π)) ∧
    (∀ (π : Site d → Bool) (a : Site d → ℕ → Fin d × Bool) (y : Site d) (k : ℕ),
      (arwModel d lam).arrow (weave π a) y k = a y k) ∧
    (∀ (Q : Finset (Site d)) (h : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool) (x : Site d),
      (ssmModel d).jumps Q h a x = (arwModel d lam).jumps Q h (weave (fun _ => false) a) x) ∧
    (∀ (Q : Finset (Site d)) (h : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool),
      (∀ y ∈ Q, (ssmModel d).jumps Q h a y ≠ ⊤) → ∀ x,
      (ssmModel d).occ Q h a x = (arwModel d lam).occ Q h (weave (fun _ => false) a) x)

/-! ### P0. The finite-volume odometer of the sandpile -/

/-- **P0** (l.143, l.199). `SOdoBasics`. Finiteness goes through the woven lists, with `ArrowPush`,
`JumpsLeWalk` (ArwPoint/JumpsLeWalk.lean) and `WalkMgf` (ArwPoint/WalkMgf.lean). The rest is from
`SLegal` (ArwPoint/PointStatements.lean) and the abelian property of the woven lists. -/
def SOdoPiece : Prop := ArrowPush → JumpsLeWalk → WalkMgf → WeavePiece → SOdoBasics

/-! ### P2-P6. The bound on the occupation where the odometer is large (l.208-212, Step 1) -/

/-- **P2** (l.212). Independent sequences with one law at each index, cut at a height read from the
entries below it, leave fresh sequences which are independent of the height. The case of
instruction lists is treated in ArwPoint/FillShift.lean; here the alphabet is arbitrary. -/
def ShiftFresh : Prop :=
  ∀ (ι α : Type) [Countable ι] [MeasurableSpace α] (μ : ι → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)] (U : (ι → ℕ → α) → ι → ℕ) (G : Set (ι → ℕ → α)),
    let P := Measure.infinitePi fun i => Measure.infinitePi fun _ : ℕ => μ i
    Measurable U → MeasurableSet G → (Set.range U).Countable → (∀ᵐ X ∂P, X ∈ G) →
    (∀ X ∈ G, ∀ Y : ι → ℕ → α, (∀ i, ∀ k < U X i, Y i k = X i k) → Y ∈ G ∧ U Y = U X) →
    MeasurePreserving (fun X => (U X, fun i k => X i (U X i + k))) P ((P.map U).prod P)

/-- **P3** (l.124, l.132, second part of (iii)). `ArwPoint.WalkParity` (ArwPoint/StatementsA.lean).
Uses `walkConc_holds` (ArwPoint/PartA.lean) and `StackPattern_holds` (ArwPoint/StackPattern.lean). -/
def ParityPiece : Prop := WalkConc → StackPattern → WalkParity

/-- Filling with `h₁`, then routing `h₂` as walks, leaves one particle at every site of `V`
with the parities of the jumps made, and the rest is the sandpile from there (l.212). -/
def ThreeStage : Prop :=
  ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)) (h1 h2 : Site d → ℕ)
    (a : Site d → ℕ → Fin d × Bool),
    let u1 : Site d → ℕ := fun x => (fillOdo d V (h1, fun y k => some (a y k)) x).toNat
    let ζ : Site d → ℕ := fun x => partCount d (h1, fun y k => some (a y k)) u1 x
    let a1 : Site d → ℕ → Fin d × Bool := fun y k => a y (u1 y + k)
    let u2 : Site d → ℕ := fun x => (walkOdo d V h2 a1 x).toNat
    let a2 : Site d → ℕ → Fin d × Bool := fun y k => a1 y (u2 y + k)
    let π : Site d → Bool := fun y => decide ((u1 y + u2 y) % 2 = 1)
    (∀ x, walkOdo d V (fun y => h1 y + h2 y) a x ≠ ⊤) →
    (∀ x, walkOdo d V (fun _ => 1) a2 x ≠ ⊤) →
    (∀ x ∈ V, ζ x = 1) → ∀ x ∈ V,
      (ssmModel d).jumps V (fun y => h1 y + h2 y) a x
          = ((u1 x + u2 x : ℕ) : ℕ∞) + (arwModel d 1).jumps V (fun _ => 1) (weave π a2) x ∧
      (ssmModel d).occ V (fun y => h1 y + h2 y) a x
          = (arwModel d 1).occ V (fun _ => 1) (weave π a2) x

/-- **P4** (l.212). `FillAbelian_holds` (ArwPoint/FillAbelian.lean) for the filling; P1 and the
abelian property for the rest. -/
def ThreeStagePiece : Prop := FillAbelian → ThreeStage

/-- The parities of `V`, `false` outside. -/
noncomputable def extendBits {d : ℕ} (V : Finset (Site d)) (β : V → Bool) : Site d → Bool :=
  fun y => if h : y ∈ V then β ⟨y, h⟩ else false

/-- One particle per site and independent fair parities stabilize to the stationary law
(l.212, the sampling statement). -/
def TerminalSSM : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ (V : Finset (Site d)) (E : Set (V → Bool)),
    ∑ β : V → Bool, (2⁻¹ : ℝ≥0∞) ^ V.card *
        arrowMeasure d {a | (fun j : V =>
          (arwModel d 1).occ V (fun _ => 1) (weave (extendBits V β) a) j) ∈ E}
      = (gridNet d V).stat parityBits E

/-- **P5** (l.143, l.212). Uses `run_fwd` (ArwStacks/ChainStop.lean, any bits), the argument of
`fwd_law` (ArwStacks/ChainLaw.lean), `mean_run` (ArwStacks/ChainMean.lean) and `blockS10`
(ArwPoint/RootA.lean). -/
def TerminalPiece : Prop := WeavePiece → TerminalSSM

/-- The conclusion of `p:high` (l.208-211) for a model. -/
def HighFor {d : ℕ} [NeZero d] (m : Model d) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C4 C5 : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ (z : Site d) (h : Site d → ℕ),
    let Q := ArwDensity.shift d z (cube d n)
    ∀ (E : Set (Q → Bool)) (k : ℕ),
      C4 * ((n : ℝ) ^ 2 + Real.log (2 * n) * Q.card) ≤ k →
      m.μ {ω | (∀ j : Q, (k : ℕ∞) ≤ m.jumps Q h ω j) ∧ (fun j : Q => m.occ Q h ω j) ∈ E}
        ≤ 3 * (gridNet d Q).stat (m.nu Q) E
          + ENNReal.ofReal (C5 * Q.card * Real.exp (-c * k / Real.log (2 * n)))

def HighSSM : Prop := ∀ (d : ℕ) [NeZero d], 2 ≤ d → HighFor (ssmModel d)

/-- **P6** (l.208-212). The model case is `highARW_holds` (ArwPoint/PartA.lean, proof in
ArwPoint/PieceHigh.lean); here the occupation is read after three stages. -/
def HighPiece : Prop :=
  SOdoBasics → WalkConc → JumpsLeWalk → FillAbelian → WeavePiece → ShiftFresh → WalkParity →
    ThreeStage → TerminalSSM → HighSSM

/-! ### P7. No bounded quadratic odometer off `ρ` (Step 2), for a model -/

/-- What the proof for activated random walk uses of the model. -/
structure ModelFacts {d : ℕ} [NeZero d] (m : Model d) : Prop where
  prob : IsProbabilityMeasure m.μ
  push : MeasurePreserving m.arrow m.μ (arrowMeasure d)
  meas_jumps : ∀ Q h x, Measurable fun ω => m.jumps Q h ω x
  meas_occ : ∀ Q h x, Measurable fun ω => m.occ Q h ω x
  local_h : ∀ (Q : Finset (Site d)) (h h' : Site d → ℕ) (ω : Site d → m.α),
    (∀ y ∈ Q, h y = h' y) → ∀ x ∈ Q,
    m.jumps Q h ω x = m.jumps Q h' ω x ∧ m.occ Q h ω x = m.occ Q h' ω x

/-- `growEvent` for a model. -/
def growEventFor {d : ℕ} (m : Model d) (M : ℝ) (A R : ℕ) (p : ℝ≥0) (ρ : ℝ) :
    Set ((Site d → ℕ) × (Site d → m.α)) :=
  {ω | ∃ t : Tuple d, Stabilizes m (A * R) M R ω.1 ω.2 t ∧ (R : ℝ) ^ 2 ≤ t.u 0 ∧
    (((p : ℝ) < ρ ∧ t.S = ∅) ∨ (ρ < p ∧ ↑(nbox (0 : Site d) (A * R)) ⊆ t.V))}

def EventMeasLocalFor {d : ℕ} (m : Model d) : Prop :=
  ∀ M : ℝ, 1 ≤ M → ∀ A R : ℕ, 2 ≤ A → 1 ≤ R → ∀ (p : ℝ≥0) (ρ : ℝ),
    MeasurableSet (growEventFor m M A R p ρ) ∧
      LocalOn m (nbox (0 : Site d) (A * R + 1)) (growEventFor m M A R p ρ)

def T5CoverFor {d : ℕ} [NeZero d] (m : Model d) : Prop :=
  ∀ M : ℝ, 1 ≤ M → ∀ R s : ℕ, 1 ≤ R → 1 ≤ s → ∀ z : Site d, ∃ F : Finset (Site d → ℕ),
    F.card ≤ (s + 1) ^ (2 * d) * (2 * d * ⌊M * (R : ℝ) ^ 2⌋₊ + 3) ^ (2 * d * s ^ (d - 1)) ∧
    ∀ (N : ℕ) (ν0 : Site d → ℕ) (ω : Site d → m.α) (t : Tuple d),
      Stabilizes m N M R ν0 ω t →
      (∀ x ∈ ArwDensity.shift d z (cube d s), x ∈ nbox (0 : Site d) (N - 1)) →
      (ArwDensity.shift d z (cube d s) : Set (Site d)) ⊆ t.V →
      ∃ w ∈ F, ∀ x ∈ ArwDensity.shift d z (cube d s),
        (t.u x : ℕ∞) = m.jumps (ArwDensity.shift d z (cube d s)) (fun y => ν0 y + w y) ω x ∧
        t.η x = m.occ (ArwDensity.shift d z (cube d s)) (fun y => ν0 y + w y) ω x

def T5ProbFor {d : ℕ} [NeZero d] (m : Model d) : Prop :=
  ∀ A M : ℝ, 0 < A → 1 ≤ M → ∀ (p : ℝ≥0) (ρ : ℝ), ρ ∈ Set.Icc (0 : ℝ) 1 →
    Concentrates d m.nu ρ → ∀ b γ α : ℝ, 0 < b → 0 < γ → 0 < α →
    ExpSmall (poissonInput m p) fun R => {ω | ∃ t : Tuple d,
      Stabilizes m ⌈A * R⌉₊ M R ω.1 ω.2 t ∧ ¬ T5 ⌈A * R⌉₊ R b γ α ρ t}

def CondListFor {d : ℕ} [NeZero d] (m : Model d) : Prop :=
  ∀ A M : ℝ, 0 < A → 1 ≤ M → ∀ (p : ℝ≥0) (ρ : ℝ), ρ ∈ Set.Icc (0 : ℝ) 1 →
    Concentrates d m.nu ρ →
    ∀ D : Set (E d → ℝ), D.Countable → (∀ φ ∈ D, IsTest A φ) →
    ∃ C6 : ℝ, ∃ T : ℕ → ℕ → Set ((Site d → ℕ) × (Site d → m.α)),
      (∀ i, ExpSmall (poissonInput m p) (T i)) ∧
      ∀ s : Seq m, Tendsto s.R atTop atTop → (∀ k, 1 ≤ s.R k) →
        (∀ k, Stabilizes m ⌈A * s.R k⌉₊ M (s.R k) (s.ν0 k) (s.ω k) (s.t k)) →
        (∀ i, ∀ᶠ k in atTop, (s.ν0 k, s.ω k) ∉ T i (s.R k)) →
        s.Basic A M p ∧ T3cond s A M D ∧ T4cond s A M C6 ∧ T5cond s A ρ

def SsmFacts : Prop := ∀ (d : ℕ) [NeZero d], 2 ≤ d → ModelFacts (ssmModel d)

/-- **P7a** (l.214-218). From `SOdoBasics` (measurability) and the definition of `ssmModel`
(ArwPoint/StatementsInner2.lean). -/
def SsmFactsPiece : Prop := SOdoBasics → SsmFacts

/-- **P7b** (l.214-218). Events and covers carried over along the woven lists:
`EventMeasLocal_holds` (ArwPoint/EventMeasLocal.lean), `T5Cover_holds` (ArwPoint/T5Cover.lean). -/
def SsmTransfer : Prop :=
  WeavePiece → EventMeasLocal → T5Cover →
    ∀ (d : ℕ) [NeZero d], 2 ≤ d → EventMeasLocalFor (ssmModel d) ∧ T5CoverFor (ssmModel d)

/-- **P7c** (l.214-218). The argument of `T5Prob_holds` (ArwPoint/T5Prob.lean) with `arwModel d lam`
replaced by `m`. The premise on `m.nu`: `Concentrates` speaks of the cubes with corner `0` only, and (T5)
is tested on translated cubes; the bit law of the sandpile is the same everywhere. -/
def T5Gen : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ m : Model d, ModelFacts m →
    (∀ V : Finset (Site d), m.nu V = parityBits) → HighFor m → T5CoverFor m → T5ProbFor m

/-- **P7d** (l.214-218). The argument of `CondList_holds` (ArwPoint/CondList.lean) for `m`, with
`ModelFacts.push` in place of `ArrowPush`. -/
def CondGen : Prop :=
  DirLpProb → StepDirProb → FluctDirProb → PoissonPotC →
    ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ m : Model d, ModelFacts m → T5ProbFor m → CondListFor m

/-- **P7e** (l.214-218). The argument of `GrowAsm_holds` (ArwPoint/GrowAsm.lean) for `m`; it uses the
model only through its premises. -/
def GrowGen : Prop :=
  InterpProps → DiagExtract → CompactC → PdeC → LimitDataC → FacesCover → GrowMaxC →
    ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ m : Model d, ModelFacts m → EventMeasLocalFor m →
      CondListFor m → Grow m

/-! ### P8. Below `ρ` (Step 3) -/

/-- The stabilization of a cube of the sandpile is a tuple with (L1)-(L3). -/
def SsmTupleC : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ W : Finset (Site d), IsCube W →
    ∀ (h : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool), (∀ x, sOdoV d W (h, a) x ≠ ⊤) →
    ∀ (N R : ℕ) (M : ℝ),
      (∀ x ∈ nbox (0 : Site d) (N + 1), ((sOdoV d W (h, a) x).toNat : ℝ) ≤ M * (R : ℝ) ^ 2) →
      Stabilizes (ssmModel d) N M R h a
        ⟨↑W, ∅, fun x => (sOdoV d W (h, a) x).toNat, fun x => (ssmModel d).occ W h a x⟩

/-- **P8a** (l.220). `KilledTuple_holds` (ArwPoint/KilledTuple.lean) on the woven lists. -/
def SsmTuple : Prop := WeavePiece → KilledTupleC → SsmTupleC

def SubC : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ ρ : ℝ, GrowFor (ssmModel d) ρ →
    ∀ r : ℝ≥0, (r : ℝ) < ρ → SFixates d r

/-- **P8b** (l.220). Chain of scales and union bound; `ShiftInv_holds` (ArwPoint/ShiftInv.lean) is
the model case of the translation. -/
def SubPiece : Prop := SOdoBasics → SsmTupleC → SubC

/-! ### P9-P11. Above `ρ` (Step 3) -/

/-- With two particles at every site of a box, some site of it makes `r / d` jumps. -/
def ExitC : Prop :=
  ∀ (d : ℕ) [NeZero d] (r : ℕ), 1 ≤ r → ∀ (h : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool),
    (∀ x ∈ nbox (0 : Site d) r, 2 ≤ h x) → (∀ x, sOdoV d (nbox 0 r) (h, a) x ≠ ⊤) →
    ∃ x ∈ nbox (0 : Site d) r, (r : ℕ∞) ≤ d * sOdoV d (nbox 0 r) (h, a) x

/-- **P9a** (l.220). Count the particles in the box: `SOdoFacts.balance`. -/
def ExitPiece : Prop := SOdoBasics → ExitC

/-- The chain of scales, run inside the box of radius `n`. -/
def ChainC : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ (A R0 r n : ℕ), 2 ≤ A → 1 ≤ R0 →
    ∀ (ν0 : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool),
    let h := ArwPoint.input ν0 (nbox (0 : Site d) r)
    (∀ x, sOdoV d (nbox 0 n) (h, a) x ≠ ⊤) →
    (∃ x ∈ nbox (0 : Site d) r, (R0 : ℕ∞) ^ 2 ≤ sOdoV d (nbox 0 n) (h, a) x) →
    (∀ j : ℕ, ∀ x ∈ nbox (0 : Site d) (r + (A + 1) * (2 ^ j * R0)), ∀ t : Tuple d,
      Stabilizes (ssmModel d) (A * (2 ^ j * R0)) 4 (2 ^ j * R0) (shiftCfg x ν0) (shiftCfg x a) t →
      ((2 ^ j * R0 : ℕ) : ℝ) ^ 2 ≤ t.u 0 →
      ↑(nbox (0 : Site d) (A * (2 ^ j * R0))) ⊆ t.V → False) →
    ∃ y ∈ nbox (0 : Site d) n,
      ((n - r - 1 : ℕ) : ℝ) ^ 2 / (2 * A + 1) ^ 2 ≤ ((sOdoV d (nbox 0 n) (h, a) y).toNat : ℝ)

/-- **P9b** (l.220). `SOdoFacts.restrict`, `.translate`, `.mono_set`. -/
def ChainPiece : Prop := SOdoBasics → SsmTupleC → ChainC

/-- Jumps from `x` when the box of radius `n` holds the field and two more particles on the box of
radius `k`. -/
noncomputable def addedOdo (d k n : ℕ) (ω : SStacks d) (x : Site d) : ℕ :=
  (sOdoV d (nbox 0 n) (ArwPoint.input ω.1 (nbox 0 k), ω.2) x).toNat

/-- The Poisson field of mean `p` and the directions. -/
noncomputable def sLaw (d : ℕ) [NeZero d] (p : ℝ≥0) : Measure (SStacks d) :=
  (Measure.infinitePi fun _ : Site d => poissonMeasure p).prod (arrowMeasure d)

/-- If the sandpile fixates at `p`, then with the added particles the truncated average of the
odometer at scale `n²` vanishes and its maximum is at most of order `n²`. -/
def SuperProbC : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ p : ℝ≥0, 0 < p → SFixates d p → ∀ k : ℕ,
    Tendsto (fun n : ℕ => ∫⁻ ω, (∑ x ∈ nbox (0 : Site d) n,
        min 1 (ENNReal.ofReal ((addedOdo d k n ω x : ℝ) / (n : ℝ) ^ 2)))
          / (nbox (0 : Site d) n).card ∂sLaw d p) atTop (𝓝 0) ∧
    ∃ M : ℝ, 1 ≤ M ∧ Tendsto (fun n : ℕ =>
      sLaw d p {ω | ∃ x ∈ nbox (0 : Site d) n, M * (n : ℝ) ^ 2 < addedOdo d k n ω x}) atTop (𝓝 0)

/-- **P10** (l.220). Absolute continuity of the Poisson field, translation invariance, and the
maximum bound by walks: `walkConc_holds` (ArwPoint/PartA.lean), `JumpsLeWalk_holds`
(ArwPoint/JumpsLeWalk.lean), `GreenBasic_holds` (ArwStacks/GreenBasic.lean). -/
def SuperProb : Prop := WalkConc → JumpsLeWalk → GreenBasic → WeavePiece → SOdoBasics → SuperProbC

/-- Under the two conclusions of `SuperProbC` the maximum is not of order `n²` with probability
bounded from below. -/
def SuperLimitC : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ (p : ℝ≥0) (k : ℕ),
    Tendsto (fun n : ℕ => ∫⁻ ω, (∑ x ∈ nbox (0 : Site d) n,
        min 1 (ENNReal.ofReal ((addedOdo d k n ω x : ℝ) / (n : ℝ) ^ 2)))
          / (nbox (0 : Site d) n).card ∂sLaw d p) atTop (𝓝 0) →
    (∃ M : ℝ, 1 ≤ M ∧ Tendsto (fun n : ℕ =>
      sLaw d p {ω | ∃ x ∈ nbox (0 : Site d) n, M * (n : ℝ) ^ 2 < addedOdo d k n ω x}) atTop (𝓝 0)) →
    ∀ c : ℝ, 0 < c → ∀ δ : ℝ≥0∞, 0 < δ → ¬ ∀ᶠ n : ℕ in atTop,
      δ ≤ sLaw d p {ω | ∃ y ∈ nbox (0 : Site d) n, c * (n : ℝ) ^ 2 ≤ addedOdo d k n ω y}

/-- **P11** (l.220). Compactness without the equation: `blockCompact` (ArwPoint/RootB.lean),
`PoissonPot_holds` (ArwPoint/PoissonPot.lean). -/
def SuperLimit : Prop :=
  SOdoBasics → SsmTupleC → DirLpProb → PoissonPotC → CompactC → SuperLimitC

def SuperC : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ ρ : ℝ, 0 ≤ ρ → GrowFor (ssmModel d) ρ →
    ∀ r : ℝ≥0, ρ < (r : ℝ) → ¬ SFixates d r

/-- **P12** (l.220). Assembly of P9-P11. -/
def SuperAsm : Prop := SOdoBasics → ExitC → ChainC → SuperProbC → SuperLimitC → SuperC

end ArwHighDim
