/-
Activated random walk: lower bounds on number fluctuations.

STATEMENTS ONLY: definitions and `def ... : Prop`. Nothing here is proved.

Text: results/04-hyperuniformity-fails-in-high-dimensions/lower.tex, SHA256
2adb6dc18377441d6d8ac13fdc106680c002bbdd1daa55d56c676c39622832c6. Line numbers are lines of that file.

The model, the wired laws and the infinite-volume limit are those of the libraries
`ArwMonotonicity` and `ArwDensity`.
-/
import ArwHyperuniformityAudit.Vocabulary.Wired

open MeasureTheory ArwMonotonicity ArwDensity ProbabilityTheory

namespace ArwLower

/-- Line 51: the cube `[1, L]^d`. -/
def cube (d L : ℕ) : Finset (Site d) :=
  Finset.Icc (fun _ => (1 : ℤ)) (fun _ => (L : ℤ))

/-- Line 49: the number of particles in `B`, as a real function of the occupation field. -/
def count {d : ℕ} (B : Finset (Site d)) (ω : Site d → Bool) : ℝ :=
  ∑ x ∈ B, if ω x then 1 else 0

/-- Lines 631-638: `L` for `d = 3`, `log (2 L)` for `d = 4`, `1` for `d ≥ 5`.
The values for `d ≤ 2` are not used. -/
noncomputable def loss (d L : ℕ) : ℝ :=
  if d = 3 then (L : ℝ) else if d = 4 then Real.log (2 * L) else 1

/-- Theorem 1.1 (lines 55-57, `intro:limit`). The text takes every exhaustion by finite sets;
`IsWiredLimit` takes the limit along all finite sets ordered by inclusion, which gives it.
This is `ArwMonotonicity.wiredLimit`, already proved. -/
def LimitExists : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam →
    ∃ μ : Measure (Site d → Bool), IsWiredLimit d lam μ

/-- Theorem 1.2 (lines 59-69, `th:lower`). The three cases of the display are one inequality
with `loss`: `L^3 / L = L^2`, `L^4 / log (2 L)`, `L^d`. For `L ≥ 2` the logarithm is positive.
The limit law is quantified over all `μ`; `LimitExists` shows that there is one, so the
statement is not empty. `variance` is Mathlib's; the count is bounded, so it is the usual one. -/
def VarianceLowerBound : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ lam : ℝ, 0 < lam → ∃ c : ℝ, 0 < c ∧
    ∀ μ : Measure (Site d → Bool), IsWiredLimit d lam μ → ∀ L : ℕ, 2 ≤ L →
      c * (L : ℝ) ^ d / loss d L ≤ variance (count (cube d L)) μ

/-- Lines 53 and 71: in dimensions four and up no bound `C L^α` with `α < d` holds for all
`L ≥ 2`. This is the negative answer to the power-bound form of hyperuniformity; it says
nothing about `d = 3`, and for `d = 4` it does not say that `variance / L^4` stays away
from zero. -/
def NotHyperuniform : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ lam : ℝ, 0 < lam →
    ∀ μ : Measure (Site d → Bool), IsWiredLimit d lam μ →
      ∀ α : ℝ, α < d → ∀ C : ℝ, ∃ L : ℕ, 2 ≤ L ∧
        C * (L : ℝ) ^ α < variance (count (cube d L)) μ

/-- Line 71: in dimensions five and up, `variance / L^d` does not tend to zero. -/
def NotLittleO : Prop :=
  ∀ d : ℕ, 5 ≤ d → ∀ lam : ℝ, 0 < lam →
    ∀ μ : Measure (Site d → Bool), IsWiredLimit d lam μ →
      ¬ Filter.Tendsto (fun L : ℕ => variance (count (cube d L)) μ / (L : ℝ) ^ d)
          Filter.atTop (nhds 0)

end ArwLower
