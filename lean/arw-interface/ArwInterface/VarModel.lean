/-
Activated random walk in dimension one, the driven odometer: the statements on variances which use the model.

This file has definitions and statements only.

The statements are made for a `Process`, with the facts which they use as premises. A conclusion
which another statement uses has its own name (`Exact`, `VarError`, `AbsDev`, `FixedSite`,
`SignsClose`, `ScalarLimit`), so that the statements compose. Sites are `1 ≤ i ≤ n`; one constant
serves all `n` and `i`.
-/
import ArwInterface.Statements
import ArwInterface.VarPieces
import ArwInterface.Shared
import ArwInterface.Fresh

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace ArwInterface

namespace Process

variable (Φ : Process) (n : ℕ)

/-- `A_i = ∑_j G_ij (H_j - 1)`, the part of `Y_i` made by the additions. -/
noncomputable def A (i : ℕ) (ω : Φ.Ω n) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n, G n i j * ((Φ.H n j ω : ℝ) - 1)

/-- `J_i = ∑_j a_ij M_j`, the part of `Y_i` made by the signs. -/
noncomputable def J (i : ℕ) (ω : Φ.Ω n) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n, a n i j * (Φ.M n j ω : ℝ)

end Process

open Process

/-! ### The mean and the variance of `A_i + J_i` -/

/-- `E (A_i + J_i) = 0` and `E (A_i + J_i)^2 = (4/L - 1/n) m_i^2 - m_i`. -/
def Exact (Φ : Process) : Prop :=
  ∀ n i : ℕ, i ∈ Finset.Icc 1 n →
    MemLp (fun ω => Φ.A n i ω + Φ.J n i ω) 2 (Φ.P n) ∧
      ∫ ω, (Φ.A n i ω + Φ.J n i ω) ∂Φ.P n = 0 ∧
      ∫ ω, (Φ.A n i ω + Φ.J n i ω) ^ 2 ∂Φ.P n = varMain n i

/-- The exact mean and second moment. The cross term vanishes because `A_i` is a function of the additions. -/
def ExactVar : Prop :=
  VarSums → InputVar → ∀ Φ : Process, Basic Φ → Centered Φ → SignMoments Φ → Independence Φ →
    Exact Φ

/-! ### The asymptotics of the variance -/

/-- `eq:var` for a process. -/
def VarError (Φ : Process) (β : ℝ) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ i ∈ Finset.Icc 1 n,
    MemLp (fun ω => (Φ.u n i ω : ℝ)) 2 (Φ.P n) ∧
      |variance (fun ω => (Φ.u n i ω : ℝ)) (Φ.P n) - varMain n i|
        ≤ C * (m n i ^ 2 / n) * (n : ℝ) ^ (-(1 / 2 - β))

/-- `E |u_i - m_i| ≤ C m_i / √n`. -/
def AbsDev (Φ : Process) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ i ∈ Finset.Icc 1 n,
    Integrable (fun ω => |(Φ.u n i ω : ℝ) - m n i|) (Φ.P n) ∧
      ∫ ω, |(Φ.u n i ω : ℝ) - m n i| ∂Φ.P n ≤ C * (m n i / Real.sqrt n)

/-- `Var u_i / n → 3 i^2 - i` at a fixed site. -/
def FixedSite (Φ : Process) : Prop :=
  ∀ i : ℕ, 1 ≤ i →
    Tendsto (fun n : ℕ => variance (fun ω => (Φ.u n i ω : ℝ)) (Φ.P n) / n) atTop
      (𝓝 (3 * (i : ℝ) ^ 2 - i))

/-- The variance at a fixed site. -/
def VarAsymp : Prop :=
  VarBounds → ∀ Φ : Process, ∀ β : ℝ, 0 < β → β < 1 / 2 → Basic Φ → Centered Φ → LpBounds Φ β →
    Exact Φ → VarError Φ β ∧ AbsDev Φ ∧ FixedSite Φ

/-! ### The signs -/

/-- `eq:replacement`: the model has F7. -/
def SignReplace : Prop :=
  FreshSigns → UncurryLaw → SignMean → ReadOrder → ∀ lam : ℝ, 0 < lam →
    Basic (modelProcess lam) →
    (∀ n : ℕ, ∀ j ∈ Finset.Icc 1 n,
      Integrable (fun ω => (modelU n j ω : ℝ)) (sampleLaw lam n)) →
    Replacement (modelProcess lam)

/-- `∑ b_j M_j` and `∑ b_j M*_j` are close in `L^2`. -/
def SignsClose (Φ : Process) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ b : ℕ → ℝ,
    Integrable (fun ω =>
      (∑ j ∈ Finset.Icc 1 n, b j * ((Φ.M n j ω : ℝ) - Φ.Mstar n j ω)) ^ 2) (Φ.P n) ∧
    ∫ ω, (∑ j ∈ Finset.Icc 1 n, b j * ((Φ.M n j ω : ℝ) - Φ.Mstar n j ω)) ^ 2 ∂Φ.P n
      ≤ C / Real.sqrt n * ∑ j ∈ Finset.Icc 1 n, b j ^ 2 * m n j

/-- The two sums of signs are close. -/
def SignReplaceSmall : Prop :=
  ∀ Φ : Process, Replacement Φ → AbsDev Φ → SignsClose Φ

/-- The model has F6. -/
def SignsIndep : Prop :=
  ∀ lam : ℝ, 0 < lam → Basic (modelProcess lam) → Independence (modelProcess lam)

/-! ### The central limit theorem -/

/-- `(u_i - m_i) / √(Var u_i)` converges in distribution to a standard normal variable, for
every sequence of sites. -/
def ScalarLimit (Φ : Process) : Prop :=
  ∀ i : ℕ → ℕ, (∀ n, 1 ≤ n → i n ∈ Finset.Icc 1 n) →
    ∃ h : ∀ n, IsProbabilityMeasure (Φ.P n),
      haveI := h
      TendstoInDistribution
        (fun n ω => ((Φ.u n (i n) ω : ℝ) - m n (i n))
          / Real.sqrt (variance (fun ω => (Φ.u n (i n) ω : ℝ)) (Φ.P n)))
        atTop (fun x : ℝ => x) Φ.P (gaussianReal 0 1)

/-- The central limit theorem at one site. -/
def ScalarCLT : Prop :=
  VarSums → VarBounds → InputVar → BoundedCLT → SlutskyAcross →
    ∀ Φ : Process, ∀ β : ℝ, 0 < β → β < 1 / 2 → Basic Φ → Centered Φ → Independence Φ →
      LpBounds Φ β → VarError Φ β → SignsClose Φ → ScalarLimit Φ

end ArwInterface
