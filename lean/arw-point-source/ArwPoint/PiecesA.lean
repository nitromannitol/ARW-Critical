/-
The pieces of the blocks on walks, instruction lists, local stationarity (`p:high`), direction noise
and the density bridge.

Statements only; no proof is in this file. A piece is a `def ... : Prop`; a piece which uses other pieces or other results
takes them as hypotheses of its statement. `RootA.lean` derives the block statements from the pieces.

Line numbers "l." are those of results/06-point-source-shape/source.tex at commit 3a349ca743da.
-/
import ArwPoint.StatementsA
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

/-! ## Visit counts (l.232-251) -/

/-- W3. The exponential moments of the visit counts (l.242-250). -/
def WalkMgf : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ (V : Finset (Site d)) (h : Site d → ℕ) (j : V) (θ : ℝ),
    (greenAt d V j j - 1) * (Real.exp θ - 1) < 1 →
      (∀ᵐ a ∂arrowMeasure d, walkOdo d V h a j ≠ ⊤) ∧
      ∫⁻ a, ENNReal.ofReal (Real.exp (θ * ((walkOdo d V h a j).toNat : ℝ))) ∂arrowMeasure d
        ≤ ENNReal.ofReal (Real.exp
            ((Real.exp θ - 1) / (1 - (greenAt d V j j - 1) * (Real.exp θ - 1))
              * meanVisits d V h j))

/-- W4. Lemma `walk` from the exponential moments. -/
def PieceWalkConc : Prop := WalkMgf → GreenBasic → WalkConc

/-! ## `p:high` (l.667-688) -/

/-- The law of the final occupation when one particle starts at each site of `V` is `π_V`
(l.688, the sampling statement for the instruction lists). -/
def StackPattern : Prop :=
  ∀ (d : ℕ) [NeZero d] (lam : ℝ), 0 < lam → ∀ (V : Finset (Site d)) (E : Set (V → Bool)),
    instrMeasure d lam {ins | (fun j : V => finalOcc d V (fun _ => 1, ins) j) ∈ E}
      = ∑ x ∈ Finset.univ.filter (fun x : V → Bool => x ∈ E), ENNReal.ofReal (wired d lam V x)

/-- The number of instructions used at `x` when only sites of `V` holding at least two particles
are used: the filling of Step 1 (l.686). -/
noncomputable def fillOdo (d : ℕ) (V : Finset (Site d)) (ω : Stacks d) (x : Site d) : ℕ∞ :=
  ⨆ (l : List (Site d)) (_ : ∀ (k : ℕ) (hk : k < l.length),
      l[k] ∈ V ∧ 2 ≤ actives ((runList d ω (l.take k)).1 l[k])), (l.count x : ℕ∞)

/-- The instruction lists with the first `u y` instructions of every `y` removed. -/
def shiftIns (d : ℕ) (u : Site d → ℕ) (ins : Site d → ℕ → Instr d) : Site d → ℕ → Instr d :=
  fun y k => ins y (u y + k)

/-- Abelian property of the filling followed by the rest of the stabilization (l.684-688). -/
def FillAbelian : Prop :=
  ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)) (h : Site d → ℕ) (ins : Site d → ℕ → Instr d),
    (∀ y, {j | ins y j ≠ none}.Infinite) → (∀ x, odoV d V (h, ins) x ≠ ⊤) →
    let u := fun x => (fillOdo d V (h, ins) x).toNat
    let ζ := fun x => if x ∈ V then partCount d (h, ins) u x else 0
    let arr := fun (i : Site d → ℕ → Instr d) (y : Site d) (k : ℕ) =>
      (i y (Nat.nth (fun j => i y j ≠ none) k)).getD (0, true)
    (∀ x, fillOdo d V (h, ins) x ≠ ⊤) ∧
    (∀ x ∈ V, ζ x ≤ 1) ∧
    (∀ x ∈ V, finalOcc d V (h, ins) x = finalOcc d V (ζ, shiftIns d u ins) x) ∧
    (∀ x ∈ V, walkOdo d V h (arr ins) x
        = (jumpsOut d (h, ins) x (u x) : ℕ∞) + walkOdo d V ζ (arr (shiftIns d u ins)) x) ∧
    (∀ x ∈ V, ζ x = 0 → jumpsOut d (h, ins) x (u x) = 0)

/-- The instructions left after the filling have the law of fresh instructions (l.686-688). -/
def FillShift : Prop :=
  ∀ (d : ℕ) [NeZero d] (lam : ℝ), 0 < lam → ∀ (V : Finset (Site d)) (h : Site d → ℕ),
    (∀ᵐ ins ∂instrMeasure d lam, ∀ x, odoV d V (h, ins) x ≠ ⊤) →
    MeasurePreserving (fun ins => shiftIns d (fun y => (fillOdo d V (h, ins) y).toNat) ins)
      (instrMeasure d lam) (instrMeasure d lam)

/-- The assembly of Proposition `high` (l.677-688). -/
def PieceHigh : Prop :=
  WalkConc → WalkMgf → ArrowPush → JumpsLeWalk → FillAbelian → FillShift → StackPattern →
    GreenBasic → (∀ (d : ℕ) [NeZero d] (V : Finset (Site d)), TerminalLawARW (gridNet d V)) →
    GridNetWalk → HighARW

/-! ## Direction noise (l.722-815) -/

/-- Maximal Hoeffding inequality at one site, forward and backward from a fixed index
(l.755, l.815). -/
def ArrowMax : Prop :=
  ∀ (d : ℕ) [NeZero d] (y : Site d) (e : Fin d × Bool) (m n : ℕ) (t : ℝ), 1 ≤ n → 0 < t →
    arrowMeasure d {a | ∃ l : ℕ, l ≤ m + n ∧ m ≤ l + n ∧ t ≤ |disc a y e l - disc a y e m|}
      ≤ ENNReal.ofReal (4 * Real.exp (-2 * t ^ 2 / n))

def PiecePhi : Prop := ArrowMax → PhiTail

def PieceDirLp : Prop := PhiTail → DirLpProb

/-- The one-dimensional free kernel of the continuous time walk of rate one. This is the formula of
`LatticeProb.lineKernel`. -/
noncomputable def freeLine (s : ℝ) (k : ℤ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ θ in (-Real.pi)..Real.pi, Real.exp (-s * (1 - Real.cos θ)) * Real.cos (k * θ)

/-- G1. The free kernel: size at the origin and `ℓ¹` norm of the first differences (l.729-732). -/
def FreeLine : Prop :=
  ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
    (∀ k, 0 ≤ freeLine t k) ∧ HasSum (freeLine t) 1 ∧ freeLine t 0 ≤ C / Real.sqrt (1 + t) ∧
    Summable (fun k => |freeLine t (k + 1) - freeLine t k|) ∧
    ∑' k, |freeLine t (k + 1) - freeLine t k| ≤ C / Real.sqrt (1 + t)

/-- The step matrix of the walk on `{0, ..., s - 1}` killed outside. -/
noncomputable def lineWalk (s : ℕ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun x y => if (x : ℕ) + 1 = y ∨ (y : ℕ) + 1 = x then 1 / 2 else 0

/-- The killed kernel `p_t(x, y)` in one dimension, `0` for `y` outside `{0, ..., s - 1}`. -/
noncomputable def killedLine (s : ℕ) (t : ℝ) (x : Fin s) (y : ℤ) : ℝ :=
  if h : 0 ≤ y ∧ y.toNat < s then NormedSpace.exp (t • (lineWalk s - 1)) x ⟨y.toNat, h.2⟩ else 0

/-- The bounds for the killed kernel in one dimension (l.733-743). -/
def KilledLineBounds : Prop :=
  ∃ C : ℝ, ∀ (s : ℕ) (t : ℝ), 1 ≤ s → 0 ≤ t → ∀ x : Fin s,
    (∀ y, 0 ≤ killedLine s t x y ∧ killedLine s t x y ≤ C / Real.sqrt (1 + t)) ∧
    ∑ y ∈ Finset.Ico (0 : ℤ) s, killedLine s t x y ≤ 1 ∧
    ∑ y ∈ Finset.Icc (-1 : ℤ) s, |killedLine s t x (y + 1) - killedLine s t x y|
      ≤ C / Real.sqrt (1 + t) ∧
    ∑ y ∈ Finset.Icc (-1 : ℤ) s, (killedLine s t x (y + 1) - killedLine s t x y) ^ 2
      ≤ C / (1 + t) ^ ((3 : ℝ) / 2)

/-- G2. Reflection, and the energy inequality for the squares. -/
def PieceKilledLine : Prop := FreeLine → KilledLineBounds

/-- G3. The survival factor (`e:surv`, l.152). -/
def LineSurvival : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ (s : ℕ) (t : ℝ), 1 ≤ s → 0 ≤ t → ∀ x : Fin s,
    ∑ y ∈ Finset.Ico (0 : ℤ) s, killedLine s t x y ≤ C * Real.exp (-c * t / (s : ℝ) ^ 2)

/-- The kernel of the killed walk on the cube `z + [0, s)^d`: the coordinates are independent. -/
noncomputable def cubeKernel (d s : ℕ) (z : Site d) (t : ℝ) (x y : Site d) : ℝ :=
  ∏ i, if h : (x i - z i).toNat < s then
    killedLine s (t / d) ⟨(x i - z i).toNat, h⟩ (y i - z i) else 0

/-- G4. The killed Green function is the integral of the product kernel (l.748). -/
def ProductGreen : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (s : ℕ), 1 ≤ s → ∀ z : Site d,
    ∀ x ∈ ArwDensity.shift d z (cube d s), ∀ y : Site d,
      IntegrableOn (fun t => cubeKernel d s z t x y) (Set.Ioi 0) ∧
      greenAt d (ArwDensity.shift d z (cube d s)) x y = ∫ t in Set.Ioi 0, cubeKernel d s z t x y

/-- G5. Lemma `grad_green`: interpolation and integration (l.743-748). -/
def PieceGradGreen : Prop := KilledLineBounds → LineSurvival → ProductGreen → GradGreen

def PieceDirBound : Prop := GradGreen → DirLpBound

def PieceFluct : Prop := ArrowMax → FluctDirProb

/-! ## The density is the fixation threshold (l.930-932) -/

/-- Proposition `rho_eq` for activated random walk, from the density theorem. -/
def PieceRhoEq : Prop :=
  (∀ (d : ℕ) [NeZero d] (V : Finset (Site d)), TerminalLawARW (gridNet d V)) → GridNetWalk →
    (∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam →
      Tendsto (fun w => meanDens d lam (cube d w)) atTop (𝓝 (rhoC d lam : ℝ))) →
    RhoEqARW

end ArwPoint
