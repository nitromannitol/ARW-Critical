/-
Activated random walk in dimension one, the driven odometer: Theorem `t:main` without the limit of
the whole profile, and Theorem `t:rem` without the first formula of `eq:der` and without its last
sentence.

This file has definitions and statements only.

The two omitted sentences of `t:rem` are the only ones which use a theorem from the literature.
The only input is `ArwHyper.Fluctuations`. Where `δ = 1/2 - β` with `β` from that
theorem, the statement holds for every `β` for which the conclusions of that theorem hold
(`Exponent`); the theorem says that there is one.
-/
import ArwInterface.Facts
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace ArwInterface

open Process

/-- `E u_i = m_i`, also at the two sinks. -/
def MeanStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ n i : ℕ, i ≤ n + 1 →
    Integrable (fun ω => (modelU n i ω : ℝ)) (sampleLaw lam n) ∧
      ∫ ω, (modelU n i ω : ℝ) ∂sampleLaw lam n = m n i

/-- `eq:var`: `Var u_i = (4/L - 1/n) m_i^2 - m_i + O((m_i^2/n) n^(-δ))`, uniformly in
`1 ≤ i ≤ n`. One constant for all `n ≥ 1`. -/
def VarStatement : Prop :=
  ∀ lam β : ℝ, 0 < lam → Exponent lam β → ∃ C : ℝ, ∀ n : ℕ, ∀ i ∈ Finset.Icc 1 n,
    MemLp (fun ω => (modelU n i ω : ℝ)) 2 (sampleLaw lam n) ∧
      |variance (fun ω => (modelU n i ω : ℝ)) (sampleLaw lam n)
          - ((4 / ((n : ℝ) + 1) - 1 / n) * m n i ^ 2 - m n i)|
        ≤ C * (m n i ^ 2 / n) * (n : ℝ) ^ (-(1 / 2 - β))

/-- The normalized odometer `Y_i / √(Var u_i)`; `0` if the variance is `0`, which can happen for
finitely many `n` only. -/
noncomputable def normalized (lam : ℝ) (n i : ℕ) (ω : Sample n) : ℝ :=
  ((modelU n i ω : ℝ) - m n i)
    / Real.sqrt (variance (fun ω => (modelU n i ω : ℝ)) (sampleLaw lam n))

/-- The central limit theorem: for every sequence of sites `1 ≤ i(n) ≤ n` the normalized
odometer converges in distribution to a standard normal variable. The value of `i` at `n = 0` is
free. -/
def CLTStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ i : ℕ → ℕ, (∀ n, 1 ≤ n → i n ∈ Finset.Icc 1 n) →
    ∃ h : ∀ n, IsProbabilityMeasure (sampleLaw lam n),
      haveI := h
      TendstoInDistribution (fun n => normalized lam n (i n)) atTop (fun x : ℝ => x)
        (fun n => sampleLaw lam n) (gaussianReal 0 1)

/-- At a fixed distance from the left sink, `Var u_i ~ (3 i^2 - i) n`. The factor
`3 i^2 - i` is positive for `i ≥ 1`. -/
def FixedSiteStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ i : ℕ, 1 ≤ i →
    Tendsto (fun n : ℕ => variance (fun ω => (modelU n i ω : ℝ)) (sampleLaw lam n) / n) atTop
      (𝓝 (3 * (i : ℝ) ^ 2 - i))

/-- Theorem `t:rem`, the second formula of `eq:der` and the bound of `R_i`. The
interval `I = {k+1, ..., l}` has `l - k` sites. -/
def RemStatement : Prop :=
  ∀ lam β : ℝ, 0 < lam → Exponent lam β → ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, ∀ n : ℕ,
    (∀ k l : ℕ, k < l → l ≤ n →
      MemLp (fun ω => (modelProcess lam).D n l ω - (modelProcess lam).D n k ω)
          (ENNReal.ofReal p) (sampleLaw lam n) ∧
        eLpNorm (fun ω => (modelProcess lam).D n l ω - (modelProcess lam).D n k ω)
            (ENNReal.ofReal p) (sampleLaw lam n)
          ≤ ENNReal.ofReal (C * ((l : ℝ) - k) ^ β)) ∧
    ∀ i ∈ Finset.Icc 1 n,
      MemLp (fun ω => (modelProcess lam).R n i ω) (ENNReal.ofReal p) (sampleLaw lam n) ∧
        eLpNorm (fun ω => (modelProcess lam).R n i ω) (ENNReal.ofReal p) (sampleLaw lam n)
          ≤ ENNReal.ofReal (C * s n i * (n : ℝ) ^ β)

/-- All of the above. -/
def ScalarStatement : Prop :=
  MeanStatement ∧ VarStatement ∧ CLTStatement ∧ FixedSiteStatement ∧ RemStatement

end ArwInterface
