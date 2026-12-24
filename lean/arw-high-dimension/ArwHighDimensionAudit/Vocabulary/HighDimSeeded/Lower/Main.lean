import ArwHighDimensionAudit.Vocabulary.ArwDensity.Defs
import ArwHighDimensionAudit.Vocabulary.HighDimSeeded.Lower.Statements
import ArwHighDimensionAudit.Vocabulary.HighDimSeeded.Model
import ArwHighDimensionAudit.Vocabulary.HighDimSeeded.Shared

/-
The definitions of the module `HighDimSeeded/Lower/Main.lean` (this library) that the statements of
the challenge use, restated under their library names. The code is copied from that module, and the
comparator rejects the solution if a definition used by a statement differs.
-/

open ArwThreshold

namespace ArwHighDim.Seeded.Lower

/-- `t:main` (o.58-66). One sequence `c`, which depends on `lam` alone, gives the expansion of `r_h`
to order `q` for every lookback depth `h ≥ 2q`, and the expansion of `ρ_⋆` to every order; and `ρ_⋆`
is within `C D^{-q}` of `r_h`. In this sense the expansion of `ρ_⋆` agrees with that of `r_h`.
Both are asymptotic expansions along `τ = 1/(2d)`; that `r_h` is analytic is not claimed. -/
def SameExpansionStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ c : ℕ → ℝ, c 0 = sOf lam ∧ c 1 = sOf lam * uOf lam ∧
    c 2 = sOf lam * uOf lam * (2 + uOf lam - 2 * sOf lam * uOf lam) ∧
    (∀ q h : ℕ, 1 ≤ q → 4 ≤ h → 2 * q ≤ h → ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      |rh d lam h - ∑ j ∈ Finset.range (q + 1), c j * tauOf d ^ j| ≤ C * tauOf d ^ (q + 1)) ∧
    (∀ q h : ℕ, 4 ≤ q → 2 * q ≤ h → ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      |rhoStar d lam - rh d lam h| ≤ C * tauOf d ^ q) ∧
    ∀ q : ℕ, ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      |rhoStar d lam - ∑ j ∈ Finset.range (q + 1), c j * tauOf d ^ j| ≤ C * tauOf d ^ (q + 1)

end ArwHighDim.Seeded.Lower
