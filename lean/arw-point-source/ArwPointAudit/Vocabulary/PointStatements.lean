/-
The definitions of the module `ArwPoint/PointStatements.lean` (this library) that the statement of the challenge
uses, restated under their library names. The code is copied from that module, and the comparator rejects the
solution if a definition used by the statement differs.
-/
import ArwPointAudit.Vocabulary.PointSource

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

variable (d : ℕ) (lam : ℝ)

/-! ### Ball, radius and profile -/

/-- The lattice Euclidean ball of radius `s`. -/
def latticeBall (s : ℝ) : Set (Site d) := {y | ‖toE d y‖ ≤ s}

/-- `rad = (ω_d ρ)^(-1/d)`. It is `0` for `ρ = 0`; the statements assert `0 < ρ`. -/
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

/-! ### The theorem for one model -/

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


/-- `u_n` of the text: the number of jumps made from `x`, not counting sleep instructions. -/
noncomputable def jumps (n : ℕ) (ins : Site d → ℕ → Instr d) (x : Site d) : ℕ∞ :=
  if odometer d (source d n ins) x = ⊤ then ⊤
  else (jumpsOut d (source d n ins) x (odometer d (source d n ins) x).toNat : ℕ∞)

end ArwPoint
