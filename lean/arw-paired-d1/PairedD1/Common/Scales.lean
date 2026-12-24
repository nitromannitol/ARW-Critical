/-
Activated random walk in dimension one: the scales along record lengths (lines 843-852).

Definitions and statements.
-/

import PairedD1.Common.Limit

open Filter MeasureTheory
open scoped Topology ENNReal

namespace ArwHyper

/-- `d_n` of lines 745-749: the largest norm of the residual at zero input over the phases. The
phase runs over `ℝ`, which gives the same values as `[0, 1)`. -/
noncomputable def dNorm (lam : Model) (n : ℕ) : ℝ :=
  ⨆ θ : ℝ, normExp (lawLeft lam) fun ω => errZero lam θ ω n

/-- `sup_n d_n / n ^ β < ∞` (lines 753-754), written with the exponential moment, so that no
infimum is presupposed to be attained. -/
def HasBound (lam : Model) (β : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ∀ θ : ℝ,
    ∫⁻ ω, ENNReal.ofReal (Real.exp (errZero lam θ ω n / (K * (n : ℝ) ^ β))) ∂lawLeft lam ≤ 2

/-- The record lengths `N = S.n j` with their exponents `ε j` (`critical:eq:record`). `S.θ j` is a
phase at which `d_N` is attained. The source takes `ε < 1/4`; a smaller bound may be chosen
there, and `ε < 1/8` keeps the upper exponent below `2/3`. -/
structure RecordScales (𝓜 : Set Model) (lam : Model) (ε : ℕ → ℝ) (S : Scales) : Prop where
  lam_mem : lam ∈ 𝓜
  eps_pos : ∀ j, 0 < ε j
  eps_lt : ∀ j, ε j < 1 / 8
  eps_zero : Tendsto ε atTop (𝓝 0)
  n_pos : ∀ j, 1 ≤ S.n j
  n_top : Tendsto S.n atTop atTop
  d_pos : ∀ j, 0 < dNorm lam (S.n j)
  Q_eq : ∀ j m : ℕ, S.Q j m
    = dNorm lam (S.n j) * ((m : ℝ) / S.n j) ^ (if m ≤ S.n j then 1 / 2 - ε j else 1 / 2 + ε j)
  d_le : ∀ j m : ℕ, 1 ≤ m → dNorm lam m ≤ S.Q j m
  /-- `Q_1 = A` tends to infinity. -/
  low_top : Tendsto (fun j => S.Q j 1) atTop atTop
  attained : ∀ j, normExp (lawLeft lam) (fun ω => errZero lam (S.θ j) ω (S.n j))
    = dNorm lam (S.n j)

/-- Such scales exist when no exponent below one half bounds `d_n` (lines 843 and 852). -/
def RecordsExist (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → (∀ β : ℝ, β < 1 / 2 → ¬ HasBound lam β) →
    ∃ (ε : ℕ → ℝ) (S : Scales), RecordScales 𝓜 lam ε S

/-- They satisfy the hypotheses of the limiting family with `q = sqrt` and `κ = 1`. The source
states the exponents `b = 1/4`, `B = 3/4`; the narrower pair below implies that one. -/
def RecordsScaleHyp (𝓜 : Set Model) : Prop :=
  ∀ (lam : Model) (ε : ℕ → ℝ) (S : Scales), RecordScales 𝓜 lam ε S →
    ScaleHyp 𝓜 lam (3 / 8) (5 / 8) 1 Real.sqrt S

/-- The response unit at the record length is `n ^ (1/2 + o(1))` (lines 852 and 1227). -/
def RateHyp (S : Scales) : Prop := ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, (S.n j : ℝ) ^ (1 / 2 - δ) ≤ S.unit j ∧ S.unit j ≤ (S.n j : ℝ) ^ (1 / 2 + δ)

/-- The record scales have this rate. -/
def RecordsRate (𝓜 : Set Model) : Prop := ∀ (lam : Model) (ε : ℕ → ℝ) (S : Scales), RecordScales 𝓜 lam ε S → RateHyp S

end ArwHyper
