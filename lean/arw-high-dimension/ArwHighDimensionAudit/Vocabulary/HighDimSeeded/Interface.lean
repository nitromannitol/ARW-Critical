import ArwHighDimensionAudit.Vocabulary.HighDimSeeded.Model

/-
The definitions of the module `HighDimSeeded/Interface.lean` (this library) that the statements of
the challenge use, restated under their library names. The code is copied from that module, and the
comparator rejects the solution if a definition used by a statement differs.
-/

open MeasureTheory ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

/-- `1/D` with `D = 2d`. -/
noncomputable def tauOf (d : ℕ) : ℝ := 1 / (2 * d)

/-- The value of a polynomial in `(r, p, τ)`. -/
noncomputable def ev (P : MvPolynomial (Fin 3) ℝ) (r p τ : ℝ) : ℝ := MvPolynomial.eval ![r, p, τ] P

/-- `T_h` and `J_h` are rational in `(r, p, 1/D)` with a common denominator `Δ`, which vanishes at
`(r_h, 1, 1/D)`. At `1/D = 0` every visit is new. -/
def ModelRationalStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 4 ≤ h → ∃ Δ NT NJ : MvPolynomial (Fin 3) ℝ,
    (∀ r p : ℝ, ev Δ r p 0 = 1 - p * (uOf lam + r)) ∧ (∀ r p : ℝ, ev NT r p 0 = 1) ∧
    (∀ r p : ℝ, ev NJ r p 0 = uOf lam + r) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      (rh d lam h ∈ Set.Icc (sOf lam - δ) (sOf lam + δ) ∧ ev Δ (rh d lam h) 1 (tauOf d) = 0) ∧
      ∀ r ∈ Set.Icc (sOf lam - δ) (sOf lam + δ), ∀ p ∈ Set.Icc (0 : ℝ) 1,
        (newMean d lam h r p < ⊤ ↔ 0 < ev Δ r p (tauOf d)) ∧
        (0 < ev Δ r p (tauOf d) →
          newMean d lam h r p = ENNReal.ofReal (ev NT r p (tauOf d) / ev Δ r p (tauOf d)) ∧
          jumpMean d lam h r p = ENNReal.ofReal (ev NJ r p (tauOf d) / ev Δ r p (tauOf d)))

/-- One sequence of coefficients, depending on `lam` alone, gives the expansion of `r_h` through
order `q` for every `h ≥ 2q`. -/
def RhExpansionStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ c : ℕ → ℝ,
    c 0 = sOf lam ∧ c 1 = sOf lam * uOf lam ∧
    c 2 = sOf lam * uOf lam * (2 + uOf lam - 2 * sOf lam * uOf lam) ∧
    ∀ q h : ℕ, 1 ≤ q → 4 ≤ h → 2 * q ≤ h → ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      |rh d lam h - ∑ j ∈ Finset.range (q + 1), c j * tauOf d ^ j| ≤ C * tauOf d ^ (q + 1)

end ArwHighDim.Seeded
