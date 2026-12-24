/-
The definitions of the module `ArwPoint/PointStatements.lean` of arw-point-source that the statement of the challenge
uses, restated under their library names. The code is copied from that module,
and the comparator rejects the solution if a definition used by the statement differs.

Line numbers "l." are those of results/06-point-source-shape/source.tex.
-/
import SandpileSpreadAudit.Vocabulary.PointSource

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

variable (d : ℕ)

/-! ### Ball, radius and profile (l.55-66) -/

/-- The lattice Euclidean ball of radius `s` (l.55). -/
def latticeBall (s : ℝ) : Set (Site d) := {y | ‖toE d y‖ ≤ s}

/-- `rad = (ω_d ρ)^(-1/d)`. It is `0` for `ρ = 0`; the theorem asserts `0 < ρ`. -/
noncomputable def critRad (ρ : ℝ) : ℝ := (ballVol d * ρ) ^ (-(d : ℝ)⁻¹)

/-- `F`. The value at `x = 0` has no meaning: the integral diverges there. It is used only on
compact sets which do not contain `0`. -/
noncomputable def profile (ρ : ℝ) (x : E d) : ℝ :=
  if ‖x‖ < critRad d ρ then
    2 / ballVol d *
      ∫ t in ‖x‖..critRad d ρ, (t ^ ((1 : ℤ) - d) - t * (critRad d ρ ^ d)⁻¹)
  else 0

/-- `⌊n^(1/d) x⌋`, coordinate by coordinate. -/
noncomputable def latticePt (n : ℕ) (x : E d) : Site d := fun i => ⌊(n : ℝ) ^ ((d : ℝ)⁻¹) * x i⌋

/-! ### What the theorem says (l.67-84) -/

/-- The statement for a model with instruction law `μ`, visited set `V n`, jump odometer `u n`
and critical density `ρ`. The first part is "stabilizes with finite range". The odometer is read
as a natural number; by the first part the value `⊤` has probability zero. -/
def MainFor {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (V : ℕ → Ω → Set (Site d))
    (u : ℕ → Ω → Site d → ℕ∞) (ρ : ℝ) : Prop :=
  (∀ n : ℕ, ∀ᵐ ω ∂μ, (V n ω).Finite ∧ ∀ x, u n ω x ≠ ⊤) ∧
  (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    μ {ω | ¬ (latticeBall d ((n : ℝ) ^ ((d : ℝ)⁻¹) * critRad d ρ * (1 - ε) ^ ((d : ℝ)⁻¹)) ⊆ V n ω ∧
        V n ω ⊆ latticeBall d ((n : ℝ) ^ ((d : ℝ)⁻¹) * critRad d ρ * (1 + ε) ^ ((d : ℝ)⁻¹)))}
      ≤ ENNReal.ofReal (C * Real.exp (-c * (n : ℝ) ^ ((d : ℝ)⁻¹)))) ∧
  (∀ K : Set (E d), IsCompact K → (0 : E d) ∉ K → ∀ δ : ℝ, 0 < δ →
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      μ {ω | ∃ x ∈ K, δ < |((u n ω (latticePt d n x)).toNat : ℝ) / (n : ℝ) ^ ((2 : ℝ) / d)
          - profile d ρ x|}
        ≤ ENNReal.ofReal (C * Real.exp (-c * (n : ℝ) ^ ((d : ℝ)⁻¹))))

/-! ### The stochastic sandpile -/

/-- Particles at every site and, at every site, a sequence of jump directions. -/
abbrev SStacks := (Site d → ℕ) × (Site d → ℕ → Fin d × Bool)

/-- A uniform direction. -/
noncomputable def arrowLaw : Measure (Fin d × Bool) :=
  ∑ p : Fin d × Bool, ENNReal.ofReal (1 / (2 * d)) • Measure.dirac p

/-- Independent uniform directions at every site. -/
noncomputable def arrowMeasure : Measure (Site d → ℕ → Fin d × Bool) :=
  Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => arrowLaw d

/-- Topple `x`: two particles leave along its next two directions. The state is the configuration
and the number of jumps made from each site. -/
def sTopple (ins : Site d → ℕ → Fin d × Bool) (s : (Site d → ℕ) × (Site d → ℕ)) (x : Site d) :
    (Site d → ℕ) × (Site d → ℕ) :=
  let a := nbr x (ins x (s.2 x))
  let b := nbr x (ins x (s.2 x + 1))
  let η₁ := Function.update s.1 x (s.1 x - 2)
  let η₂ := Function.update η₁ a (η₁ a + 1)
  (Function.update η₂ b (η₂ b + 1), Function.update s.2 x (s.2 x + 2))

/-- Topple the sites of `l` in order. -/
def sRun (ω : SStacks d) (l : List (Site d)) : (Site d → ℕ) × (Site d → ℕ) :=
  l.foldl (sTopple d ω.2) (ω.1, fun _ => 0)

/-- Every site of `l` is in `V` and holds two particles when its turn comes. -/
def SLegal (V : Finset (Site d)) (ω : SStacks d) (l : List (Site d)) : Prop :=
  ∀ (k : ℕ) (h : k < l.length), l[k] ∈ V ∧ 2 ≤ (sRun d ω (l.take k)).1 l[k]

/-- Jumps made from `x` when `V` is stabilized. -/
noncomputable def sOdoV (V : Finset (Site d)) (ω : SStacks d) (x : Site d) : ℕ∞ :=
  ⨆ (l : List (Site d)) (_ : SLegal d V ω l), 2 * (l.count x : ℕ∞)

/-- The jump odometer of `ℤ^d`. -/
noncomputable def sOdometer (ω : SStacks d) (x : Site d) : ℕ∞ :=
  ⨆ V : Finset (Site d), sOdoV d V ω x

/-- `n` particles at the origin. -/
def sSource (n : ℕ) (ins : Site d → ℕ → Fin d × Bool) : SStacks d := (Pi.single 0 n, ins)

/-- The origin and every site to which a particle jumps. -/
def sVisited (n : ℕ) (ins : Site d → ℕ → Fin d × Bool) : Set (Site d) :=
  {x | x = 0 ∨ ∃ y, ∃ k : ℕ, (k : ℕ∞) < sOdometer d (sSource d n ins) y ∧ nbr y (ins y k) = x}

/-- Fixation at Poisson mean `r`. -/
def SFixates (r : ℝ≥0) : Prop :=
  ∀ᵐ ω ∂((Measure.infinitePi fun _ : Site d => poissonMeasure r).prod (arrowMeasure d)),
    sOdometer d ω 0 ≠ ⊤

/-- `ρ_c` of the sandpile. It is `0` if the set is unbounded. -/
noncomputable def rhoCS : ℝ≥0 := sSup {r | SFixates d r}

end ArwPoint
