/-
Statements of the variance computation and of the central limit theorem that need no model.

This file has definitions and statements only.

Sites are the integers `1, ..., n`, and `L = n + 1`. The deterministic kernels are real valued and
are meant for `1 ≤ i ≤ n` and `1 ≤ j ≤ n`; outside this range their values have no meaning.
-/
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace ArwInterface

/-! ### The deterministic kernels -/

/-- `m_i = i (L - i)`, the mean of the odometer. -/
def meanOdo (n i : ℕ) : ℝ := (i : ℝ) * ((n : ℝ) + 1 - i)

/-- `s_i = min(i, L - i)`, the distance to the sinks. -/
def sinkDist (n i : ℕ) : ℝ := min (i : ℝ) ((n : ℝ) + 1 - i)

/-- `G_ij = 2 min(i, j) (L - max(i, j)) / L`. -/
noncomputable def greenK (n i j : ℕ) : ℝ :=
  2 * min (i : ℝ) j * ((n : ℝ) + 1 - max (i : ℝ) j) / ((n : ℝ) + 1)

/-- `a_ij = 2 · 1{j < i} + 1{j = i} - 2 i / L`. -/
noncomputable def signCoef (n i j : ℕ) : ℝ :=
  (if j < i then 2 else 0) + (if j = i then 1 else 0) - 2 * (i : ℝ) / ((n : ℝ) + 1)

/-- `v_i = (4 / L - 1 / n) m_i ^ 2 - m_i`, the variance of the two main noise terms. -/
noncomputable def varMain (n i : ℕ) : ℝ :=
  (4 / ((n : ℝ) + 1) - 1 / (n : ℝ)) * meanOdo n i ^ 2 - meanOdo n i

/-- `A_i = ∑_j G_ij (H_j - 1)`, where `H_j` is the number of additions at `j`. -/
noncomputable def inputA {Ω : Type*} (n i : ℕ) (X : Fin n → Ω → ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n,
    greenK n i j * (((Finset.univ.filter fun r => X r ω = j).card : ℝ) - 1)

/-! ### The statements -/

/-- The three sums of the variance computation. -/
def VarSums : Prop :=
  ∀ n i : ℕ, 1 ≤ i → i ≤ n →
    ∑ j ∈ Finset.Icc 1 n, greenK n i j = meanOdo n i ∧
    ∑ j ∈ Finset.Icc 1 n, greenK n i j ^ 2
      = (4 * meanOdo n i ^ 2 + 2 * meanOdo n i) / (3 * ((n : ℝ) + 1)) ∧
    ∑ j ∈ Finset.Icc 1 n, signCoef n i j ^ 2 * meanOdo n j
      = 8 * meanOdo n i ^ 2 / (3 * ((n : ℝ) + 1))
        - 2 * meanOdo n i / (3 * ((n : ℝ) + 1)) - meanOdo n i

/-- The sizes of the kernels and of the variance. The lower bound for the variance
starts at `n = 2`: at `n = 1` the variance is `0`. -/
def VarBounds : Prop :=
  ∀ n i : ℕ, 1 ≤ i → i ≤ n →
    (n : ℝ) ≤ meanOdo n i ∧
    sinkDist n i * ((n : ℝ) + 1) / 2 ≤ meanOdo n i ∧
    meanOdo n i ≤ sinkDist n i * ((n : ℝ) + 1) ∧
    (∀ j ∈ Finset.Icc 1 n, |greenK n i j| ≤ 2 * sinkDist n i) ∧
    (∀ j ∈ Finset.Icc 1 n, |signCoef n i j| ≤ 2) ∧
    varMain n i ≤ 3 * meanOdo n i ^ 2 / n ∧
    (2 ≤ n →
      2 / 3 * meanOdo n i ^ 2 / n ≤ varMain n i ∧
      ∑ j ∈ Finset.Icc 1 n, signCoef n i j ^ 2 * meanOdo n j ≤ 4 * varMain n i)

/-- The input term: for independent uniform addition sites it is a sum of `n`
independent terms, one for each addition; it is centred and its second moment is explicit. -/
def InputVar : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n i : ℕ) (X : Fin n → Ω → ℕ), 1 ≤ i → i ≤ n →
    (∀ r, Measurable (X r)) → iIndepFun X P →
    (∀ r, ∀ j ∈ Finset.Icc 1 n, P.real {ω | X r ω = j} = 1 / (n : ℝ)) →
    (∀ ω, (∀ r, X r ω ∈ Finset.Icc 1 n) →
      inputA n i X ω = ∑ r, (greenK n i (X r ω) - meanOdo n i / n)) ∧
    ∫ ω, inputA n i X ω ∂P = 0 ∧
    ∫ ω, inputA n i X ω ^ 2 ∂P
      = ∑ j ∈ Finset.Icc 1 n, greenK n i j ^ 2 - meanOdo n i ^ 2 / n

/-- The central limit theorem for arrays of uniformly small independent variables.
The `n`-th row of the array lives on its own probability space. The limit of the total variance may be any
`v ≥ 0`; for `v = 0` the limit is the point mass at `0`. -/
def BoundedCLT : Prop :=
  ∀ (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (K : ℕ → Type) [∀ n, Fintype (K n)]
    (Z : ∀ n, K n → Ω n → ℝ) (b : ℕ → ℝ) (v : ℝ≥0),
    (∀ n k, Measurable (Z n k)) →
    (∀ n, iIndepFun (Z n) (P n)) →
    (∀ n k, ∫ ω, Z n k ω ∂(P n) = 0) →
    (∀ n k, ∀ᵐ ω ∂(P n), |Z n k ω| ≤ b n) →
    Tendsto b atTop (𝓝 0) →
    Tendsto (fun n => ∑ k, ∫ ω, Z n k ω ^ 2 ∂(P n)) atTop (𝓝 (v : ℝ)) →
    TendstoInDistribution (fun n ω => ∑ k, Z n k ω) atTop id P (gaussianReal 0 v)

end ArwInterface
