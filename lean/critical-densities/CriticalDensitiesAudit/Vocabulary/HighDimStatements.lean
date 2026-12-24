/-
The definitions of `HighDim/Statements.lean` and `HighDim/Ident/Statements.lean`, in this library, that the statements
use. Line numbers "l." are
those of driven.tex (SHA256 802fbba52fdb).
-/
import CriticalDensitiesAudit.Vocabulary.PointStatements

open MeasureTheory Filter ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal

namespace ArwHighDim

/-- `f d` has the expansion `∑ a_k (2d)^(-k)` to every finite order as `d → ∞`. -/
def HasExpansion (f : ℕ → ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ J : ℕ, ∃ C : ℝ, ∀ᶠ d : ℕ in atTop,
    |f d - ∑ k ∈ Finset.range (J + 1), a k / (2 * (d : ℝ)) ^ k| ≤ C / (2 * (d : ℝ)) ^ (J + 1)

/-- The coefficients `1/2, 1/2, 1/2` of l.67. The later ones are not named. -/
def CoeffSSM (a : ℕ → ℝ) : Prop := a 0 = 1 / 2 ∧ a 1 = 1 / 2 ∧ a 2 = 1 / 2

/-- The coefficients `s, su, su(2+u²)` of l.68, with `s = lam/(1+lam)` and `u = 1 - s`. -/
def CoeffARW (lam : ℝ) (a : ℕ → ℝ) : Prop :=
  let s := lam / (1 + lam)
  a 0 = s ∧ a 1 = s * (1 - s) ∧ a 2 = s * (1 - s) * (2 + (1 - s) ^ 2)

/-- `t:main` (l.64-71) for activated random walk. -/
def MainARWExpansion : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ a : ℕ → ℝ, CoeffARW lam a ∧ HasExpansion (fun d => (rhoC d lam : ℝ)) a

/-- `t:main` (l.64-71) for the stochastic sandpile. -/
def MainSSMExpansion : Prop :=
  ∃ a : ℕ → ℝ, CoeffSSM a ∧ HasExpansion (fun d => (rhoCS d : ℝ)) a

/-- The excess `(3/4 - log 2)/(36 d)` over `1/2` (l.78). -/
noncomputable def lowerBound (d : ℕ) : ℝ := 1 / 2 + (3 / 4 - Real.log 2) / (36 * d)

/-- `t:strict` for the density of the driven sandpile, `d ≥ 2`. -/
def DrivenSSMStrict : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ ρ ∈ Set.Icc (0 : ℝ) 1,
    Concentrates d (fun _ => parityBits) ρ → lowerBound d ≤ ρ

/-- `StrictFixation` for `d ≥ 2`. -/
def StrictFixationTwo : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ r : ℝ≥0, (r : ℝ) < lowerBound d → SFixates d r

/-- `StrictBound` for `d ≥ 2`. -/
def StrictBoundTwo : Prop := ∀ d : ℕ, 2 ≤ d → lowerBound d ≤ (rhoCS d : ℝ)

/-- `t:strict` (l.75-80). -/
def StrictBound : Prop := ∀ d : ℕ, 1 ≤ d → lowerBound d ≤ (rhoCS d : ℝ)

/-- `t:strict` without the supremum: fixation at every Poisson mean below the bound. -/
def StrictFixation : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ r : ℝ≥0, (r : ℝ) < lowerBound d → SFixates d r

end ArwHighDim
