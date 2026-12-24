/-
The inputs of the proof of the limiting family, as named statements.
-/

import PairedD1.Common.Limit

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- The largest absolute residual of the sites `u+1, ..., u+m` at the integer inputs `a`, `c`,
lines 738-746. The affine term is divided by `m+1`. -/
noncomputable def resAt (lam : Model) (θ : ℝ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) : ℝ :=
  bigger ((resp lam θ ω u m a c).1 - ((a : ℝ) - c) / (m + 1),
    (resp lam θ ω u m a c).2 - ((c : ℝ) - a) / (m + 1))

/-- Scales up to the length `n`, lines 771-777: the two ratio bounds and `d_m <= Q m`. -/
structure ScalesUpTo (lam : Model) (b B : ℝ) (Q : ℕ → ℝ) (n : ℕ) : Prop where
  pos : ∀ m, 1 ≤ m → m ≤ n → 0 < Q m
  ratio : ∀ k m : ℕ, 1 ≤ k → k ≤ m → m ≤ n →
    ((k : ℝ) / m) ^ B ≤ Q k / Q m ∧ Q k / Q m ≤ ((k : ℝ) / m) ^ b
  moment : ∀ m, 1 ≤ m → m ≤ n → ∀ θ : ℝ,
    ∫⁻ ω, ENNReal.ofReal (Real.exp (errZero lam θ ω m / Q m)) ∂lawLeft lam ≤ 2

/-- Input 1, `critical:le:box`, lines 778-783. `C` may depend on `lam` here. -/
def BoxBound (𝓜 : Set Model) : Prop :=
  ∀ (lam : Model) (b B : ℝ), lam ∈ 𝓜 → 0 < b → b ≤ B → B < 1 → ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H →
    ∃ Q0 : ℝ, ∀ (n : ℕ) (Q : ℕ → ℝ), 1 ≤ n → ScalesUpTo lam b B Q n → Q0 ≤ Q 1 →
      ∀ θ t p₁ p₂ : ℝ, 1 ≤ t →
        |p₁| ≤ H * t * ((n + 1) * Q n) → |p₂| ≤ H * t * ((n + 1) * Q n) →
        lawLeft lam {ω | ∃ a c : ℤ, |(a : ℝ) - p₁| ≤ H * t * ((n + 1) * Q n) ∧
            |(c : ℝ) - p₂| ≤ H * t * ((n + 1) * Q n) ∧
            C * (t + Real.log (2 + H)) * Q n < resAt lam θ ω 0 n a c}
          ≤ ENNReal.ofReal (Real.exp (-t))

/-- Input 2, `critical:le:UI`, lines 854-875. The source states it along its record lengths; this
form, uniform over scales, is what the second use needs. -/
def UniformMoment (𝓜 : Set Model) : Prop :=
  ∀ (lam : Model) (b B P : ℝ), lam ∈ 𝓜 → 0 < b → b ≤ B → B < 1 → 0 ≤ P →
    ∃ (C Q0 : ℝ) (m0 : ℕ), ∀ (n : ℕ) (Q : ℕ → ℝ), ScalesUpTo lam b B Q n → Q0 ≤ Q 1 →
      ∀ m : ℕ, m0 ≤ m → 1 ≤ m → m ≤ n → ∀ θ : ℝ,
        ∫⁻ ω, ENNReal.ofReal (Real.exp (P * errZero lam θ ω m / Q m)) ∂lawLeft lam
          ≤ ENNReal.ofReal C

/-- Input 3, `scale:le:shift`, lines 418-431, with a balanced source (line 785). `ω` is the copy
sampled first, `T ω` the other one. -/
def ChangeOrigins (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (θ : ℝ) (d j : ℤ),
    ∃ (T : LineEnv → LineEnv) (Δ : LineEnv → ℤ),
      MeasurePreserving T (lawLeft lam) (lawLeft lam) ∧ Measurable Δ ∧
      (∀ᵐ ω ∂lawLeft lam, ∀ a c : ℤ,
        resp lam θ ω 0 n (a + d - j) (c + Δ ω)
          = resp lam θ (T ω) 0 n a c + (-(j : ℝ), (j : ℝ))) ∧
      ∀ t : ℝ, 1 ≤ t →
        lawLeft lam {ω | C * (Real.sqrt (n * t * (|(d : ℝ)| + n * |(j : ℝ)|)) + n * t)
            < |(Δ ω : ℝ) - d - n * j|} ≤ ENNReal.ofReal (2 * Real.exp (-t))

/-- Input 4, `critical:eq:shoot` with `j = 0`, lines 809-825, as used to change the phase
(line 934): on every subinterval at once, and the displacements are `O_P(n)`. -/
def PhaseChange (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ (n : ℕ), 1 ≤ n → ∀ θ θ' : ℝ,
    ∃ (T : LineEnv → LineEnv) (δ : ℕ → LineEnv → ℤ) (k : ℕ → ℤ),
      MeasurePreserving T (lawLeft lam) (lawLeft lam) ∧ (∀ i, Measurable (δ i)) ∧
      (∀ i, |k i| ≤ 2) ∧
      (∀ᵐ ω ∂lawLeft lam, ∀ u m : ℕ, 1 ≤ m → u + m ≤ n → ∀ a c : ℤ,
        resp lam θ' ω u m (a + δ (u + 1) ω - k (u + 1)) (c + δ (u + m + 1) ω)
          = resp lam θ (T ω) u m a c + (-(k (u + 1) : ℝ), (k (u + m + 1) : ℝ))) ∧
      lawLeft lam {ω | ∃ i : ℕ, i ≤ n + 1 ∧ M * n < |(δ i ω : ℝ)|} ≤ ENNReal.ofReal ε

/-- At the line: the four facts on least solutions. -/
def LeastOnLine (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ m : ℕ,
    LeastExists (lineZ m) (lam.all _) ∧ LeastSolves (lineZ m) ∧
      LeastMonotone (lineZ m) ∧ LeastRestrict (lineZ m)

/-- What the first step of this paper is to prove. -/
def LimitRoot (𝓜 : Set Model) : Prop :=
  LeastOnLine 𝓜 → BoxBound 𝓜 → UniformMoment 𝓜 → ChangeOrigins 𝓜 → PhaseChange 𝓜 → LimitFamily 𝓜

end ArwHyper
