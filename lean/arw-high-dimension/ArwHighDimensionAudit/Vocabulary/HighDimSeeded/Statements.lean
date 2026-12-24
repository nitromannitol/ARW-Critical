import ArwHighDimensionAudit.Vocabulary.HighDimSeeded.Interface

/-
The definitions of the module `HighDimSeeded/Statements.lean` (this library) that the statements of
the challenge use, restated under their library names. The code is copied from that module, and the
comparator rejects the solution if a definition used by a statement differs.
-/

open MeasureTheory Filter ArwMonotonicity ArwThreshold
open scoped ENNReal Topology

namespace ArwHighDim.Seeded

/-- `θ(r_h + ε) ~ ε / s` whenever `ε → 0` with `ε ≥ D^{-k}`. -/
def SurvivalStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ k h : ℕ, 3 ≤ k → 4 ∣ h → 1000 * (k + 3) ≤ h →
    ∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) → (∀ᶠ d in atTop, tauOf d ^ k ≤ ε d) →
      Tendsto (fun d => theta d lam (rh d lam h + ε d) / ε d) atTop (𝓝 (1 / sOf lam))

/-- The limit of `√n · P(X ≥ x n)`. -/
noncomputable def tailLimit (lam a x : ℝ) : ℝ :=
  max a 0 / sOf lam + Real.sqrt (uOf lam / sOf lam) / (2 * Real.sqrt Real.pi) *
    ∫ y in Set.Ioi x, y ^ (-(3 / 2) : ℝ) * Real.exp (-(a ^ 2 * y) / (4 * sOf lam * uOf lam))

/-- The tail laws of the number of jumps and of the range, on the scales `n ≤ D^{2k}`. -/
def TailStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ k h : ℕ, 3 ≤ k → 4 ∣ h → 1000 * (k + 3) ≤ h →
    ∀ (n : ℕ → ℕ), Tendsto n atTop atTop → (∀ᶠ d in atTop, (n d : ℝ) ≤ (2 * d : ℝ) ^ (2 * k)) →
    ∀ (r : ℕ → ℝ) (a : ℝ), Tendsto (fun d => Real.sqrt (n d) * (r d - rh d lam h)) atTop (𝓝 a) →
    ∀ x : ℝ, 0 < x →
      Tendsto (fun d => Real.sqrt (n d) *
          (law d lam (r d)).real {ω | ENNReal.ofReal (x * n d) ≤ (J ω : ℝ≥0∞)})
        atTop (𝓝 (tailLimit lam a x)) ∧
      Tendsto (fun d => Real.sqrt (n d) *
          (law d lam (r d)).real {ω | ENNReal.ofReal (x * n d) ≤ (R ω : ℝ≥0∞)})
        atTop (𝓝 (tailLimit lam a x))

/-- The survival threshold is at most `r_h + C D^{-q}`. -/
def UpperBoundStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q h : ℕ, 4 ≤ q → 2 * q ≤ h → ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    rhoStar d lam ≤ rh d lam h + C * tauOf d ^ q

/-- The upper part as a whole. -/
def UpperStatement : Prop :=
  RhExpansionStatement ∧ SurvivalStatement ∧ TailStatement ∧ UpperBoundStatement

end ArwHighDim.Seeded
