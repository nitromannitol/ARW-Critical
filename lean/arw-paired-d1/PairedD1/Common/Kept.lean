/-
Statements of the proof of the limiting family that later steps use besides the family itself: the
shift of origin, the increase bound, the oscillation bound and the comparison of two lengths with the
same limit.
-/

import PairedD1.Common.Inputs

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- The input unit `D_m = (m+1) Q_m` of line 776. -/
noncomputable def bigD (Q : ℕ → ℝ) (m : ℕ) : ℝ := ((m : ℝ) + 1) * Q m

/-- The hypotheses on the constants that every discrete piece has. -/
def Consts (𝓜 : Set Model) (lam : Model) (b B : ℝ) : Prop := lam ∈ 𝓜 ∧ 0 < b ∧ b ≤ B ∧ B < 1

/-- The environment seen from the site `u`. -/
def trans (u : ℤ) (ω : LineEnv) : LineEnv :=
  (fun i k => ω.1 (i + u) k, fun i k => ω.2 (i + u) k)

/-- Measurability, the shift of origin and the phase that goes with it. -/
def LineShiftStmt (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 →
    (∀ (θ : ℝ) (u : ℤ) (m : ℕ) (a c : ℤ), Measurable fun ω => resp lam θ ω u m a c) ∧
    (∀ u : ℤ, MeasurePreserving (trans u) (lawLeft lam) (lawLeft lam)) ∧
    ∀ (θ : ℝ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ),
      resp lam θ ω u m a c
        = resp lam (θ + u * lam.rho) (trans u ω) 0 m a c

/-- `critical:eq:up`, lines 907-913. -/
def IncreaseStmt (𝓜 : Set Model) : Prop :=
  ∀ (lam : Model) (b B : ℝ), Consts 𝓜 lam b B → ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∃ CL : ℝ, 0 < CL ∧
    ∀ γ : ℝ, 0 < γ → γ < 1 / 4 → ∃ (Q0 : ℝ) (m0 : ℕ), ∀ (n : ℕ) (Q : ℕ → ℝ),
      ScalesUpTo lam b B Q n → Q0 ≤ Q 1 → ∀ m : ℕ, m0 ≤ m → 1 ≤ m → m ≤ n → ∀ θ t : ℝ, 1 ≤ t →
        lawLeft lam {ω | ∃ a c a' c' : ℤ,
          |(a : ℝ)| ≤ L * bigD Q m ∧ |(c : ℝ)| ≤ L * bigD Q m ∧
          |(a' : ℝ)| ≤ L * bigD Q m ∧ |(c' : ℝ)| ≤ L * bigD Q m ∧ a ≤ a' ∧ c ≤ c' ∧
          CL * (max ((a' : ℝ) - a) ((c' : ℝ) - c) / (γ * bigD Q m)
              + γ ^ b * (t + Real.log (2 / γ))) * Q m
            < max ((resp lam θ ω 0 m a' c').1 - (resp lam θ ω 0 m a c).1)
                ((resp lam θ ω 0 m a' c').2 - (resp lam θ ω 0 m a c).2)}
          ≤ ENNReal.ofReal (C * Real.exp (-t))

/-- `critical:eq:osc`, lines 915-920, in probability, uniformly in the phase. -/
def OscStmt (𝓜 : Set Model) : Prop :=
  ∀ (lam : Model) (b B : ℝ), Consts 𝓜 lam b B → ∀ α γ ε : ℝ, 0 < ε →
    ∃ (δ Q0 : ℝ) (m0 : ℕ), 0 < δ ∧ ∀ (n : ℕ) (Q : ℕ → ℝ), ScalesUpTo lam b B Q n → Q0 ≤ Q 1 →
      ∀ m : ℕ, m0 ≤ m → 1 ≤ m → m ≤ n → ∀ θ : ℝ,
        lawLeft lam {ω | ∃ a c a' c' : ℤ,
          |(a : ℝ) - α * bigD Q m| ≤ δ * bigD Q m ∧ |(c : ℝ) - γ * bigD Q m| ≤ δ * bigD Q m ∧
          |(a' : ℝ) - α * bigD Q m| ≤ δ * bigD Q m ∧ |(c' : ℝ) - γ * bigD Q m| ≤ δ * bigD Q m ∧
          ε * Q m < bigger (resp lam θ ω 0 m a c - resp lam θ ω 0 m a' c')}
          ≤ ENNReal.ofReal ε

/-- Changing an interval by `o(n)` sites at either end changes the normalized responses
by `o_P(1)`. This contains the conclusion `endSite` (line 936, one site). -/
def StretchStmt (𝓜 : Set Model) : Prop :=
  ∀ (lam : Model) (b B κ : ℝ) (q : ℝ → ℝ) (S : Scales), ScaleHyp 𝓜 lam b B κ q S →
    ∀ (α γ : ℝ) (u u' : ℕ → ℤ) (m m' : ℕ → ℕ) (l : ℝ), 0 < l →
    Tendsto (fun j => (m j : ℝ) / S.n j) atTop (𝓝 l) →
    Tendsto (fun j => ((u' j - u j : ℤ) : ℝ) / S.n j) atTop (𝓝 0) →
    Tendsto (fun j => ((m' j : ℝ) - m j) / S.n j) atTop (𝓝 0) → ∀ (θ : ℕ → ℝ) (ε : ℝ), 0 < ε →
    Tendsto (fun j => lawLeft lam {ω | ε < bigger
      (resp lam (θ j) ω (u' j) (m' j) ⌊S.inUnit j * α⌋ ⌊S.inUnit j * γ⌋
        - resp lam (θ j) ω (u j) (m j) ⌊S.inUnit j * α⌋ ⌊S.inUnit j * γ⌋) / S.unit j})
      atTop (𝓝 0)

end ArwHyper
