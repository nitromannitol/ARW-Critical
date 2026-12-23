/-
Symmetry in final rotors: the squares that admit a disk and the subdisk of a requested type
(the good periods lemma, choosing successive types). Only definitions and `def ... : Prop`.
-/
import FinalRotors.G9b

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex MeasureTheory
open scoped ENNReal

/-- The level of the square of index `j`: its side is `64 L*² 2^{-2j} = 2^{-(2j - 2D - 6)}`. The scales
used have `j ≥ D + 3`, so the subtraction is not cut off. -/
def sqLevel (D j : ℕ) : ℕ := 2 * j - (2 * D + 6)

/-- `lam` is in the central half, in both coordinates, of its dyadic square of level `n`. -/
def Central (n : ℕ) (lam : ℂ) : Prop :=
  Int.fract ((2 : ℝ) ^ n * lam.re) ∈ Set.Ico (1 / 4 : ℝ) (3 / 4) ∧
    Int.fract ((2 : ℝ) ^ n * lam.im) ∈ Set.Ico (1 / 4 : ℝ) (3 / 4)

/-- For a square `a` of index `j` there is a primitive fraction `m / q̄`, the centre of a disk of radius
`4 / Q²`, with `2^j / L* ≤ Q ≤ 2^{j+1}`, for which the Diophantine condition holds. -/
def HasDisk (D j : ℕ) (a : Z2) : Prop :=
  ∃ q m : Z2, (2 : ℝ) ^ j / 2 ^ D ≤ ‖toC q‖ ∧ ‖toC q‖ ≤ 2 ^ (j + 1) ∧
    IsCoprime (gi m) (star (gi q)) ∧ Dioph ((2 : ℝ) ^ (-(4 * (D : ℤ)))) q m ∧
    Metric.closedBall (toC m / (starRingEnd ℂ) (toC q)) (4 / ‖toC q‖ ^ 2) ⊆ dyad (sqLevel D j) a

open Classical in
/-- The central events use disjoint pairs of binary digits, so at least `m / 8` of
`m` indices are central except on a set of exponentially small area. -/
def centralMany : Prop :=
  ∀ n0 m : ℕ,
    volume {lam ∈ usq | 8 * ((Finset.range m).filter fun k => Central (n0 + 2 * k) lam).card < m}
      ≤ ENNReal.ofReal (Real.exp (-((m : ℝ) / 64)))

/-- At a central point of a scale that is not witnessed, the approximation of
`pigeonholeApprox` with `K = 2^j` gives such a disk (`badScaleWitness` and the margins
`4 / Q²` against `16 / Q²`). -/
def diskFromCentral : Prop :=
  ∀ D j : ℕ, 8 ≤ D → D + 3 ≤ j → ∀ lam : ℂ, Central (sqLevel D j) lam → ¬ Witnessed D j lam →
    HasDisk D j (dyadOf (sqLevel D j) lam)

/-- In the disk about `m / q̄` there is a subdisk of radius `σ⁵ / (10 Q²)` on which
the first condition of `Approx` holds, for either type. `M` has coefficient `q̄² (λ - m / q̄)`, so the
centre is where it is `3σ³/2` (case II) or `3σ³ i / 2` (case I). The bound `σ ≤ 1/2` is an added assumption. -/
def subdisk : Prop :=
  ∀ (one : Bool) (σ : ℝ), 0 < σ → σ ≤ 1 / 2 → ∀ q m : Z2, 0 < ‖toC q‖ →
    ∃ z : ℂ,
      Metric.closedBall z (σ ^ 5 / (10 * ‖toC q‖ ^ 2))
          ⊆ Metric.closedBall (toC m / (starRingEnd ℂ) (toC q)) (4 / ‖toC q‖ ^ 2) ∧
        ∀ lam ∈ Metric.closedBall z (σ ^ 5 / (10 * ‖toC q‖ ^ 2)),
          σ ^ 3 ≤ epsOf lam q m ∧ epsOf lam q m ≤ 2 * σ ^ 3 ∧ OffDiag one σ lam q m

end FinalRotors
