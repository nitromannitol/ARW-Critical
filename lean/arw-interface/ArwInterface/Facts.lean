/-
Activated random walk in dimension one, the driven odometer: the facts about the model which the
rest may use, and the identity `eq:replacement`.

This file has definitions and statements only.

Every fact is stated for a `Process`: for each `n` a probability space with the variables
`u_j`, `X_r`, `σ_j(k)`, `ξ_j`, `η_j`. So a later part of the proof can take facts as premises
without the construction. `modelProcess lam` is the model, and `ModelFacts` says that it has
them. All integer variables; sites are numbered `1, ..., n`, the sinks are `0` and `n + 1`.
-/
import ArwInterface.Model
import Mathlib.Probability.Independence.Basic

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwInterface

/-- For each `n` a space and the variables of the model on it. -/
structure Process where
  Ω : ℕ → Type
  mΩ : ∀ n, MeasurableSpace (Ω n)
  P : ∀ n, Measure (Ω n)
  /-- `u_j`: the number of jumps emitted from `j`. -/
  u : ∀ n, ℕ → Ω n → ℕ
  /-- The site of the addition number `r < n`. -/
  X : ∀ n, ℕ → Ω n → ℕ
  /-- `σ_j(k)`: the sign number `k` of the direction stack at `j`, counted from `0`. -/
  sig : ∀ n, ℕ → ℕ → Ω n → ℤ
  /-- The first stable state. -/
  xi : ∀ n, ℕ → Ω n → ℕ
  /-- The final stable state. -/
  eta : ∀ n, ℕ → Ω n → ℕ

attribute [instance] Process.mΩ

/-- The model as a process. -/
noncomputable def modelProcess (lam : ℝ) : Process where
  Ω := Sample
  mΩ := fun _ => inferInstance
  P := sampleLaw lam
  u := modelU
  X := modelX
  sig := modelSig
  xi := modelXi
  eta := modelEta

/-! ### Numbers which depend on `n` and the site only -/

/-- `m_i = i (n + 1 - i)` as a natural number (`i ≤ n + 1`). -/
def mNat (n i : ℕ) : ℕ := i * (n + 1 - i)

/-- `m_i = i (L - i)`, `L = n + 1`. -/
def m (n i : ℕ) : ℝ := (i : ℝ) * ((n : ℝ) + 1 - i)

/-- `s_i = min (i, L - i)`. -/
def s (n i : ℕ) : ℝ := min (i : ℝ) ((n : ℝ) + 1 - i)

/-- `G_ij = 2 min (i,j) (L - max (i,j)) / L`. -/
noncomputable def G (n i j : ℕ) : ℝ :=
  2 * min (i : ℝ) j * ((n : ℝ) + 1 - max (i : ℝ) j) / ((n : ℝ) + 1)

/-- `a_ij = 2·1{j<i} + 1{j=i} - 2i/L`. -/
noncomputable def a (n i j : ℕ) : ℝ :=
  2 * (if j < i then 1 else 0) + (if j = i then 1 else 0) - 2 * (i : ℝ) / ((n : ℝ) + 1)

/-! ### The variables made from a process -/

namespace Process

variable (Φ : Process) (n : ℕ)

/-- `H_j`: the number of additions at `j`. -/
def H (j : ℕ) (ω : Φ.Ω n) : ℕ := ((Finset.range n).filter fun r => Φ.X n r ω = j).card

/-- `M_j`: the sum of the first `u_j` signs at `j`, that is, jumps to the right minus jumps to
the left. -/
def M (j : ℕ) (ω : Φ.Ω n) : ℤ := ∑ k ∈ Finset.range (Φ.u n j ω), Φ.sig n j k ω

/-- `M*_j`: the sum of the first `m_j` signs at `j`. -/
def Mstar (j : ℕ) (ω : Φ.Ω n) : ℤ := ∑ k ∈ Finset.range (mNat n j), Φ.sig n j k ω

/-- `Y_i = u_i - m_i`. -/
def Y (i : ℕ) (ω : Φ.Ω n) : ℝ := (Φ.u n i ω : ℝ) - m n i

/-- The remainder `R_i` of `eq:rem`. -/
noncomputable def R (i : ℕ) (ω : Φ.Ω n) : ℝ :=
  Φ.Y n i ω - ∑ j ∈ Finset.Icc 1 n, G n i j * ((Φ.H n j ω : ℝ) - 1)
    - ∑ j ∈ Finset.Icc 1 n, a n i j * (Φ.M n j ω : ℝ)

/-- The slope `D_k = R_{k+1} - R_k`, for `k ≤ n`. -/
noncomputable def D (k : ℕ) (ω : Φ.Ω n) : ℝ := Φ.R n (k + 1) ω - Φ.R n k ω

end Process

/-! ### The facts -/

open Process

/-- F0. Probability spaces, measurable variables, and their ranges. -/
def Basic (Φ : Process) : Prop :=
  ∀ n : ℕ, IsProbabilityMeasure (Φ.P n) ∧
    (∀ i, Measurable (Φ.u n i) ∧ Measurable (Φ.X n i) ∧ Measurable (Φ.xi n i) ∧
      Measurable (Φ.eta n i)) ∧
    (∀ j k, Measurable (Φ.sig n j k)) ∧
    ∀ᵐ ω ∂Φ.P n,
      (∀ i, i ∉ Finset.Icc 1 n → Φ.u n i ω = 0 ∧ Φ.xi n i ω = 0 ∧ Φ.eta n i ω = 0) ∧
      (∀ i, Φ.xi n i ω ≤ 1 ∧ Φ.eta n i ω ≤ 1) ∧
      (∀ r < n, Φ.X n r ω ∈ Finset.Icc 1 n) ∧
      ∀ j ∈ Finset.Icc 1 n, ∀ k, Φ.sig n j k ω = 1 ∨ Φ.sig n j k ω = -1

/-- F1. Mass conservation `eq:balance`, the formula for `R_i` and for the
increments of the slopes. The sinks enter through `u = 0` there and, for `M`, through
`M = 0` there, which is `M_j` with `u_j = 0`. -/
def Balance (Φ : Process) : Prop :=
  ∀ n : ℕ, ∀ᵐ ω ∂Φ.P n,
    (∀ i ∈ Finset.Icc 1 n,
      -(1 / 2 : ℝ) * ((Φ.u n (i + 1) ω : ℝ) + Φ.u n (i - 1) ω - 2 * Φ.u n i ω)
        = (Φ.H n i ω : ℝ) + Φ.xi n i ω - Φ.eta n i ω
          + (1 / 2) * ((Φ.M n (i - 1) ω : ℝ) - Φ.M n (i + 1) ω)) ∧
    (∀ i ≤ n + 1,
      Φ.R n i ω = ∑ j ∈ Finset.Icc 1 n, G n i j * ((Φ.xi n j ω : ℝ) - Φ.eta n j ω)) ∧
    ∀ k l : ℕ, k < l → l ≤ n →
      Φ.D n l ω - Φ.D n k ω
        = -2 * (∑ j ∈ Finset.Ioc k l, (Φ.xi n j ω : ℝ)
            - ∑ j ∈ Finset.Ioc k l, (Φ.eta n j ω : ℝ))

/-- F2. The first and the final state both have the stationary law `π_n`. -/
def LawStates (lam : ℝ) (Φ : Process) : Prop :=
  ∀ n : ℕ, ∀ y : dom n → Bool,
    Φ.P n {ω | ∀ x : dom n, Φ.xi n (((x : Site 1) 0).toNat) ω = if y x then 1 else 0}
        = ENNReal.ofReal (wired 1 lam (dom n) y) ∧
    Φ.P n {ω | ∀ x : dom n, Φ.eta n (((x : Site 1) 0).toNat) ω = if y x then 1 else 0}
        = ENNReal.ofReal (wired 1 lam (dom n) y)

/-- F3. `eq:walk`: `‖u_j‖_p ≤ C_p n s_j`. -/
def MomentsU (Φ : Process) : Prop :=
  ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, ∀ n : ℕ, ∀ j ∈ Finset.Icc 1 n,
    MemLp (fun ω => (Φ.u n j ω : ℝ)) (ENNReal.ofReal p) (Φ.P n) ∧
      eLpNorm (fun ω => (Φ.u n j ω : ℝ)) (ENNReal.ofReal p) (Φ.P n)
        ≤ ENNReal.ofReal (C * n * s n j)

/-- F4. `E u_j = m_j` and `E[M_j | H, ξ] = 0`, the second in the form: `M_j` is
orthogonal to every function of the addition sites and the first state. The addition sites carry
more than `H`. -/
def Centered (Φ : Process) : Prop :=
  ∀ n : ℕ,
    (∀ j ∈ Finset.Icc 1 n,
      Integrable (fun ω => (Φ.u n j ω : ℝ)) (Φ.P n) ∧
        ∫ ω, (Φ.u n j ω : ℝ) ∂Φ.P n = m n j ∧
        Integrable (fun ω => (Φ.M n j ω : ℝ)) (Φ.P n)) ∧
    ∀ f : (Fin n → ℕ) → (Fin n → ℕ) → ℝ, ∀ j ∈ Finset.Icc 1 n,
      ∫ ω, f (fun r => Φ.X n r ω) (fun k => Φ.xi n (k + 1) ω) * (Φ.M n j ω : ℝ) ∂Φ.P n = 0

/-- F5. `eq:sign`: the second moment is exact, the moments of order `p ≥ 2` are bounded
by the same sum. -/
def SignMoments (Φ : Process) : Prop :=
  (∀ n : ℕ, ∀ b : ℕ → ℝ,
    Integrable (fun ω => (∑ j ∈ Finset.Icc 1 n, b j * (Φ.M n j ω : ℝ)) ^ 2) (Φ.P n) ∧
      ∫ ω, (∑ j ∈ Finset.Icc 1 n, b j * (Φ.M n j ω : ℝ)) ^ 2 ∂Φ.P n
        = ∑ j ∈ Finset.Icc 1 n, b j ^ 2 * m n j) ∧
  ∀ p : ℝ, 2 ≤ p → ∃ C : ℝ, ∀ n : ℕ, ∀ b : ℕ → ℝ,
    MemLp (fun ω => ∑ j ∈ Finset.Icc 1 n, b j * (Φ.M n j ω : ℝ)) (ENNReal.ofReal p) (Φ.P n) ∧
      eLpNorm (fun ω => ∑ j ∈ Finset.Icc 1 n, b j * (Φ.M n j ω : ℝ)) (ENNReal.ofReal p) (Φ.P n)
        ≤ ENNReal.ofReal (C * Real.sqrt (∑ j ∈ Finset.Icc 1 n, b j ^ 2 * m n j))

/-- The index set of the independent variables of F6: the `n` additions, and the first `m_j`
signs of each site `j = 1, ..., n`. -/
abbrev Indep (n : ℕ) := Fin n ⊕ (Σ j : Fin n, Fin (mNat n (j + 1)))

/-- The variables of F6. -/
def indepVar (Φ : Process) (n : ℕ) : Indep n → Φ.Ω n → ℤ
  | .inl r => fun ω => (Φ.X n r ω : ℤ)
  | .inr q => Φ.sig n (q.1 + 1) q.2

/-- F6. The additions and the first `m_j` signs of all sites are independent, the
additions uniform and the signs fair. So `(M*_j)` are independent sums of `m_j` fair signs,
independent of `H`. -/
def Independence (Φ : Process) : Prop :=
  ∀ n : ℕ,
    iIndepFun (indepVar Φ n) (Φ.P n) ∧
    (∀ r < n, ∀ j ∈ Finset.Icc 1 n, Φ.P n {ω | Φ.X n r ω = j} = (n : ℝ≥0∞)⁻¹) ∧
    ∀ j ∈ Finset.Icc 1 n, ∀ k < mNat n j,
      Φ.P n {ω | Φ.sig n j k ω = 1} = 2⁻¹ ∧ Φ.P n {ω | Φ.sig n j k ω = -1} = 2⁻¹

/-- F7. The identity of `eq:replacement`. The inequality which follows from it
uses `eq:var` and is not a fact about the model alone. -/
def Replacement (Φ : Process) : Prop :=
  ∀ n : ℕ, ∀ b : ℕ → ℝ,
    Integrable (fun ω =>
      (∑ j ∈ Finset.Icc 1 n, b j * ((Φ.M n j ω : ℝ) - Φ.Mstar n j ω)) ^ 2) (Φ.P n) ∧
    ∫ ω, (∑ j ∈ Finset.Icc 1 n, b j * ((Φ.M n j ω : ℝ) - Φ.Mstar n j ω)) ^ 2 ∂Φ.P n
      = ∑ j ∈ Finset.Icc 1 n, b j ^ 2 * ∫ ω, |(Φ.u n j ω : ℝ) - m n j| ∂Φ.P n

/-- F8. The bounds of Theorem `t:rem` and of `D_k`, for the exponent
`β`. -/
def LpBounds (Φ : Process) (β : ℝ) : Prop :=
  ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, ∀ n : ℕ,
    (∀ k l : ℕ, k < l → l ≤ n →
      MemLp (fun ω => Φ.D n l ω - Φ.D n k ω) (ENNReal.ofReal p) (Φ.P n) ∧
        eLpNorm (fun ω => Φ.D n l ω - Φ.D n k ω) (ENNReal.ofReal p) (Φ.P n)
          ≤ ENNReal.ofReal (C * ((l : ℝ) - k) ^ β)) ∧
    (∀ k ≤ n,
      MemLp (Φ.D n k) (ENNReal.ofReal p) (Φ.P n) ∧
        eLpNorm (Φ.D n k) (ENNReal.ofReal p) (Φ.P n) ≤ ENNReal.ofReal (C * (n : ℝ) ^ β)) ∧
    ∀ i ∈ Finset.Icc 1 n,
      MemLp (Φ.R n i) (ENNReal.ofReal p) (Φ.P n) ∧
        eLpNorm (Φ.R n i) (ENNReal.ofReal p) (Φ.P n)
          ≤ ENNReal.ofReal (C * s n i * (n : ℝ) ^ β)

/-! ### The exponent of the number fluctuations, and the facts of the model -/

/-- `β` is an exponent of Theorem `intro:variance` at the sleep rate `lam`. The conditions are
those inside `ArwHyper.Fluctuations`, which says that such a `β` exists for every `lam > 0`. -/
def Exponent (lam β : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < β ∧ β < 1 / 2 ∧ 0 < c ∧ 0 < C ∧
    ArwHyper.TailAt lam β c C ∧
    (∀ (V : Finset (Site 1)) (x : ℤ) (n : ℕ), 1 ≤ n → ArwHyper.seg x n ⊆ V →
      ArwHyper.varV lam V (ArwHyper.seg x n) ≤ C * (n : ℝ) ^ (2 * β)) ∧
    ∀ μ : Measure (Site 1 → Bool), IsWiredLimit 1 lam μ → ∀ (x : ℤ) (n : ℕ), 1 ≤ n →
      ArwHyper.varZ μ (ArwHyper.seg x n) ≤ C * (n : ℝ) ^ (2 * β)

/-- The stabilizations end, and the model has F0 to F7. -/
def ModelFacts : Prop :=
  Terminates ∧ ∀ lam : ℝ, 0 < lam →
    Basic (modelProcess lam) ∧ Balance (modelProcess lam) ∧ LawStates lam (modelProcess lam) ∧
      MomentsU (modelProcess lam) ∧ Centered (modelProcess lam) ∧
      SignMoments (modelProcess lam) ∧ Independence (modelProcess lam) ∧
      Replacement (modelProcess lam)

/-- F8 follows from F0, F1, F2 and the number fluctuations. -/
def LpBoundsOfFacts : Prop :=
  ∀ lam β : ℝ, 0 < lam → Exponent lam β → ∀ Φ : Process, Basic Φ → Balance Φ →
    LawStates lam Φ → LpBounds Φ β

end ArwInterface
