/-
The definitions that the statements about growth matrices use, written out here. This file imports only Mathlib and
nothing from the library of the proof.

A height is an integer function on `ℤ × ℤ`. A symmetric real matrix is the triple `(a₁₁, a₁₂, a₂₂)` of its upper
triangular entries.
-/
import Mathlib

set_option autoImplicit false

namespace Audit.Growth

/-- At every site the sum over the four neighbours of the differences is at most zero. -/
def Capped (u : ℤ × ℤ → ℤ) : Prop :=
  ∀ z : ℤ × ℤ, u (z.1+1,z.2) + u (z.1-1,z.2) + u (z.1,z.2+1) + u (z.1,z.2-1) - 4*u z ≤ 0

/-- `u(z) = z · B z / 2 + o(|z|²)`. -/
def HasGrowth (u : ℤ × ℤ → ℤ) (B : ℝ × ℝ × ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ z : ℤ × ℤ, R ≤ (z.1 : ℝ)^2 + (z.2 : ℝ)^2 →
    |(u z : ℝ) - (B.1 * (z.1 : ℝ)^2 + 2 * B.2.1 * z.1 * z.2 + B.2.2 * (z.2 : ℝ)^2) / 2|
      ≤ ε * ((z.1 : ℝ)^2 + (z.2 : ℝ)^2)

/-- The set `Γ` of the matrices that are the growth of some capped height. -/
def Gamma : Set (ℝ × ℝ × ℝ) := {B | ∃ u, Capped u ∧ HasGrowth u B}

/-- The matrix `B` sends every nonzero integer vector outside `ℚ²`. -/
def IrrationalImage (B : ℝ × ℝ × ℝ) : Prop :=
  ∀ z : ℤ × ℤ, z ≠ 0 → Irrational (B.1 * z.1 + B.2.1 * z.2) ∨ Irrational (B.2.1 * z.1 + B.2.2 * z.2)

/-- Every capped height with growth `B` can be lowered at any chosen site by any positive integer, staying capped and
changing at finitely many sites only. -/
def LowersByAnyAmount (B : ℝ × ℝ × ℝ) : Prop :=
  ∀ u, Capped u → HasGrowth u B → ∀ o : ℤ × ℤ, ∀ N : ℤ, 1 ≤ N →
    ∃ v, Capped v ∧ (∀ z, v z ≤ u z) ∧ {z | v z ≠ u z}.Finite ∧ v o = u o - N

/-- A capped height with no capped height strictly below it that differs at finitely many sites only. -/
def Physical (u : ℤ × ℤ → ℤ) : Prop :=
  Capped u ∧ ¬ ∃ v, Capped v ∧ (∀ z, v z ≤ u z) ∧ v ≠ u ∧ {z | v z ≠ u z}.Finite

/-- The line `ℝ n` contains no nonzero integer point. -/
def FreeLine (n : ℝ × ℝ) : Prop := ∀ z : ℤ × ℤ, n.1 * z.2 = n.2 * z.1 → z = 0

/-- The matrix `-r n nᵀ`. -/
def rankOne (n : ℝ × ℝ) (r : ℝ) : ℝ × ℝ × ℝ := (-r * n.1^2, -r * n.1 * n.2, -r * n.2^2)

/-- For every unit vector `n` with a free line and every `0 < r < 1`, the matrix `-r n nᵀ` is on the boundary of `Γ`,
has irrational image, lets every capped height of its growth be lowered by any amount, and is the growth of no physical
height. -/
def Family : Prop :=
  ∀ n : ℝ × ℝ, n.1^2 + n.2^2 = 1 → FreeLine n → ∀ r : ℝ, 0 < r → r < 1 →
    rankOne n r ∈ Gamma ∧ rankOne n r ∈ frontier Gamma ∧ IrrationalImage (rankOne n r) ∧
      LowersByAnyAmount (rankOne n r) ∧ ¬ ∃ u, HasGrowth u (rankOne n r) ∧ Physical u

/-- The boundary statement holds for every unit vector `n`. -/
def AllUnitBoundary : Prop :=
  ∀ n : ℝ × ℝ, n.1^2 + n.2^2 = 1 → ∀ r : ℝ, 0 < r → r < 1 →
    rankOne n r ∈ Gamma ∧ rankOne n r ∈ frontier Gamma

/-- The example `-(1/6) (1, √2) (1, √2)ᵀ`, with a segment of the boundary through it. -/
def Example : Prop :=
  let A : ℝ × ℝ × ℝ := (-1/6, -Real.sqrt 2/6, -1/3)
  A ∈ Gamma ∧ A ∈ frontier Gamma ∧
    (∀ t : ℝ, |t| < 1/6 → A + (t, t * Real.sqrt 2, t * 2) ∈ frontier Gamma) ∧
    IrrationalImage A ∧ LowersByAnyAmount A

end Audit.Growth
