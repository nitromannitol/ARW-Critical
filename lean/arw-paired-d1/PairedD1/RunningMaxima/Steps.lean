/-
Two steps of section 8, each cut into two halves: the statements of the halves, and how the halves
give the steps.
-/

import PairedD1.RunningMaxima.Statements

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.RunningMaxima

/-! ### `records:le:along`, lines 1357 to 1391 -/

/-- First half, lines 1370 to 1376: along a path on `(0, T]`, `dyad j <= T`, whose positions at the
nodes `dyad i`, `i >= j`, are within `d` input units of the line, the derivatives and the chord
slopes at those nodes are close to the derivative at the common end. It holds at every `ω`: only
the two-sided bounds of the path and the regularity are used. -/
def AlongNodesPiece : Prop :=
  ForUnits fun Ω _ _ F G q => ∀ K : ℝ, 0 < K → ∀ C₀ : ℝ, ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ (ω : Ω) (α β : ℝ) (j : ℕ), Regular F G q K α β C₀ j ω →
    ∀ (T : ℚ) (a c : ℝ) (p p' : ℝ → ℝ), dyad j ≤ T → IsPath F G ω 0 T a c p p' →
    ∀ d : ℝ, 0 ≤ d →
      (∀ i : ℕ, j ≤ i → |p (dyad i) - (α + β * dyad i)| ≤ d * Dq q (dyad j)) →
      ∀ i : ℕ, j ≤ i →
        |p' (dyad i) - p' 0| ≤ C₁ * q (dyad j) * (1 + Real.log (2 + d)) ∧
        |(p (dyad i) - p 0) / dyad i - p' 0| ≤ C₁ * q (dyad j) * (1 + Real.log (2 + d))

/-- Second half, lines 1376 to 1385: the absorption of the logarithm, the bound on the whole
interval, the two tangent estimates, and `records:eq:loss` by gluing. -/
def AlongClosePiece : Prop := AlongNodesPiece → AlongPiece

theorem alongPiece_of_halves (h₁ : AlongNodesPiece) (h₂ : AlongClosePiece) : AlongPiece := h₂ h₁

/-! ### The repeated trials, lines 1547 to 1549 -/

/-- At one scale, almost surely: the tail condition and the slope `h0` are measurable functions of
the map of the farther portion `(dyad j, T]`, and the success event at any slope is a measurable
function of the slope and of the maps of the two pieces below `dyad j`. -/
def CountRepStmt : Prop :=
  ForUnits fun _ _ P F G q => ∀ (A₀ c₀ C₄ C₆ C₇ W M θ : ℝ) (L j : ℕ) (r T : ℚ),
    2 ≤ L → 0 < r → r ≤ dyad j / 4 → dyad j < T → ∀ s b : ℝ,
    ∃ (Tl : Set MapData) (H : MapData → ℝ) (Su : Set (ℝ × MapData × MapData)),
      MeasurableSet Tl ∧ Measurable H ∧ MeasurableSet Su ∧
      ∀ᵐ ω ∂P,
        (TailCond F q A₀ c₀ C₄ (dyad j) T s b ω ↔ dataOf F G (dyad j) T ω ∈ Tl) ∧
        h0 F q A₀ (dyad j) T s b ω = H (dataOf F G (dyad j) T ω) ∧
        ∀ h : ℝ, Success F G q C₆ C₇ W M θ L j r h s ω ↔
          (h, dataOf F G (cut1 L j) (cut1 L j + r) ω,
            dataOf F G (cut1 L j + r) (dyad j) ω) ∈ Su

/-- First half: measurability. The universal quantifiers over real inputs become rational ones by
continuity from below. -/
def CountRepPiece : Prop := EvMeasurableStmt → DataStmt → CrossStmt → CountRepStmt

/-- Second half: the residue classes, the independence of the maps of disjoint portions, and the
conditional probability of success at each trial in turn. The conclusion is that of
`CountPiece`. -/
def CountTrialPiece : Prop :=
  CountRepStmt → DataStmt → ForUnits fun _ _ P F G q =>
    ∀ A₀ c₀ C₄ C₆ C₇ W M θ p : ℝ,
    0 < θ → θ ≤ 1 / 4 → 0 < p → p ≤ 1 →
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ (J : Finset ℕ), J ⊆ scales L →
    ∀ (r : ℕ → ℚ), (∀ j ∈ J, 0 < r j ∧ r j ≤ dyad j / 4) →
    ∀ (T : ℚ) (s b : ℝ), (∀ j ∈ J, dyad j < T) →
    (∀ j ∈ J, ∀ h : ℝ,
      ENNReal.ofReal p ≤ P {ω | Success F G q C₆ C₇ W M θ L j (r j) h s ω}) →
    ∀ n : ℕ, P {ω | n ≤ {j : ℕ | j ∈ J ∧ TailCond F q A₀ c₀ C₄ (dyad j) T s b ω}.ncard ∧
        ∀ j ∈ J, TailCond F q A₀ c₀ C₄ (dyad j) T s b ω →
          ¬ Success F G q C₆ C₇ W M θ L j (r j) (h0 F q A₀ (dyad j) T s b ω) s ω}
      ≤ ENNReal.ofReal (classes L * (1 - p) ^ ((n : ℝ) / classes L))

theorem countPiece_of_halves (h₁ : CountRepPiece) (h₂ : CountTrialPiece) : CountPiece :=
  fun hE hD hC => h₂ (h₁ hE hD hC) hD

end ArwHyper.RunningMaxima
