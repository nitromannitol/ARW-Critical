/-
The spatial limit: the statements that need no model.

This file has definitions and statements only.
-/
import Mathlib
import ArwInterface.Limit

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace ArwInterface

/-- Linearity in the node values, and the interpolation of a linear function. -/
def InterpLinearity : Prop :=
  ∀ (n : ℕ) (v w : ℕ → ℝ) (c : ℝ) (x : I),
    interp n (fun i => v i + c * w i) x = interp n v x + c * interp n w x ∧
    interp n (fun i => (i : ℝ) / ((n : ℝ) + 1) * c) x = c * x

/-- The bounds for the maximum, the Lipschitz constant and the Hölder seminorm. -/
def InterpBounds : Prop :=
  ∀ (n : ℕ) (v : ℕ → ℝ) (M : ℝ),
    ((∀ i ≤ n + 1, |v i| ≤ M) → ∀ x : I, |interp n v x| ≤ M) ∧
    ((∀ i ≤ n, |v (i + 1) - v i| ≤ M) → ∀ x y : I,
      |interp n v x - interp n v y| ≤ ((n : ℝ) + 1) * M * |(x : ℝ) - y|) ∧
    ((∀ i ≤ n + 1, |v i| ≤ M) → ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ x y : I,
      |interp n v x - interp n v y| ≤ 2 * ((n : ℝ) + 1) ^ γ * M * |(x : ℝ) - y| ^ γ)

/-- A bound for the `L^p` increments at the nodes gives one for all increments. -/
def InterpIncrement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (v : ℕ → Ω → ℝ) (n : ℕ) (p C : ℝ), 1 ≤ p → 0 ≤ C → (∀ i, Measurable (v i)) →
    (∀ k l : ℕ, k < l → l ≤ n + 1 →
      eLpNorm (fun ω => v l ω - v k ω) (ENNReal.ofReal p) P
        ≤ ENNReal.ofReal (C * (((l : ℝ) - k) / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ))) →
    ∀ x y : I,
      eLpNorm (fun ω => interp n (fun i => v i ω) x - interp n (fun i => v i ω) y)
          (ENNReal.ofReal p) P
        ≤ ENNReal.ofReal (3 * C * |(x : ℝ) - y| ^ (1 / 2 : ℝ))

/-- The moments of a centred sum of independent indicators of one probability. -/
def BinomialMoment : Prop :=
  ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : ℕ) (A : Fin N → Set Ω) (q : ℝ), (∀ r, MeasurableSet (A r)) → iIndepSet A P →
      (∀ r, P.real (A r) = q) →
      ∫ ω, |∑ r, ((A r).indicator (fun _ => (1 : ℝ)) ω - q)| ^ p ∂P
        ≤ C * (max 1 ((N : ℝ) * q)) ^ (p / 2)

/-- Interpolation between the supremum and a Hölder seminorm. -/
def HolderInterpolation : Prop :=
  ∀ (f h : I → ℝ) (γ γ₁ K e : ℝ), 0 < γ → γ < γ₁ → γ₁ ≤ 1 → 0 ≤ K → 0 ≤ e →
    (∀ x y : I, |f x - f y| ≤ K * |(x : ℝ) - y| ^ γ₁) →
    (∀ x y : I, |h x - h y| ≤ K * |(x : ℝ) - y| ^ γ₁) →
    (∀ x : I, |f x - h x| ≤ e) →
    ∀ x y : I, |(f x - h x) - (f y - h y)|
      ≤ (2 * K) ^ (γ / γ₁) * (2 * e) ^ (1 - γ / γ₁) * |(x : ℝ) - y| ^ γ

/-- Moment bounds for the increments give a bound in probability on the Hölder seminorm, uniform
over all processes with that bound. -/
def HolderTight : Prop :=
  ∀ p γ C ε : ℝ, 2 < p → 0 < γ → γ < 1 / 2 - 1 / p → 0 ≤ C → 0 < ε → ∃ K : ℝ, 0 ≤ K ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : I → Ω → ℝ),
      (∀ x, Measurable (Z x)) → (∀ ω, Continuous fun x => Z x ω) →
      (∀ x y : I, ∫⁻ ω, ENNReal.ofReal (|Z x ω - Z y ω| ^ p) ∂P
        ≤ ENNReal.ofReal (C * |(x : ℝ) - y| ^ (p / 2))) →
      P {ω | ∃ x y : I, K * |(x : ℝ) - y| ^ γ < |Z x ω - Z y ω|} ≤ ENNReal.ofReal ε

end ArwInterface
