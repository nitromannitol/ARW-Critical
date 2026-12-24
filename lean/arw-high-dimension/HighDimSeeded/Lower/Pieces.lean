/-
Lower half of the seeded theorem, every order: the statements of the pieces. `def ... : Prop`
only. Module `HighDimSeeded.Lower.Pieces`. "o." is orders.tex (SHA256 173b5ae64274).
-/
import HighDimSeeded.Lower.Defs

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower

/-- o.298-303 (`rel:lem:sign`): the signed error of the first truncated release. -/
def SignPiece : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ b₀ : ℕ, 2 ≤ b₀ → ∀ p₀ : ℝ, 0 < p₀ → ∃ d₀ : ℕ, ∀ d, d₀ ≤ d →
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 →
      ∀ (α : Torus d n →₀ ℕ) (j : Torus d n),
        let r := sOf lam + z * tauOf d
        let err := ∫ κ, ind (visT α {j} j) κ *
          (ind (occT α ∅ j) κ - ind (occHat α b₀ ∅ j j) κ) ∂lawT d n lam r p
        sOf lam / 2 * Zj lam r p α b₀ j j ≤ err ∧ err ≤ Zj lam r p α b₀ j j

/-- o.375-397 (`ord:prop:joint`): the expansion of the number of occupied sites in ordinary joint
visit probabilities, with its kernel bound and the adjacent coefficient. -/
def JointPiece : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q : ℕ, 4 ≤ q →
    ∃ (A₀ : MvPolynomial (Fin 3) ℝ) (Ps : List (Pattern × MvPolynomial (Fin 3) ℝ)) (L₀ : ℕ),
      ∀ p₀ : ℝ, 0 < p₀ → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ d₀ : ℕ, ∀ d, d₀ ≤ d →
        ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 →
          ∀ α : Torus d n →₀ ℕ,
            let τ := tauOf d
            let r := sOf lam + z * τ
            let E := Usum lam r p α - (ev A₀ r p τ * Tsum lam r p α +
              bCoef lam p z * τ ^ 3 * Bsum lam r p α + patSum lam r p τ α Ps)
            c * Zbar lam r p α (2 * q) - C * τ ^ q * Tsum lam r p α ≤ E ∧
            E ≤ C * Zbar lam r p α (2 * q) + C * τ ^ q * Tsum lam r p α ∧
            ∀ v w : Torus d n, v ≠ w →
              patKer r p τ Ps v w ≤ C * τ ^ 3 * ∑ ℓ ∈ Finset.Icc 1 L₀, (walkT d n ^ ℓ) v w

end ArwHighDim.Seeded.Lower
