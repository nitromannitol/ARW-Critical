import HyperuniformD1.LimitFamily.Statements

/-!
The scales along record lengths.

Definitions and statements.
-/

open Filter MeasureTheory
open scoped Topology ENNReal

namespace ArwHyper

/--
`d_n`: the largest norm of the residual at zero input over the phases. The phase runs over `ℝ`,
which gives the same values as `[0, 1)`.
-/
noncomputable def dNorm (lam : ℝ) (n : ℕ) : ℝ :=
  ⨆ θ : ℝ, normExp (lawLeft lam) fun ω => errZero lam θ ω n

/--
`sup_n d_n / n ^ β < ∞`, written with the exponential moment, so that no infimum is presupposed to
be attained.
-/
def HasBound (lam β : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ∀ θ : ℝ,
    ∫⁻ ω, ENNReal.ofReal (Real.exp (errZero lam θ ω n / (K * (n : ℝ) ^ β))) ∂lawLeft lam ≤ 2

/--
The record lengths `N = S.n j` with their exponents `ε j`. `S.θ j` is a phase at which `d_N` is
attained. The bound `ε < 1/8` keeps the upper exponent below `2/3`.
-/
structure RecordScales (lam : ℝ) (ε : ℕ → ℝ) (S : Scales) : Prop where
  lam_pos : 0 < lam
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

/-- Such scales exist when no exponent below one half bounds `d_n`. -/
def RecordsExist : Prop :=
  ∀ lam : ℝ, 0 < lam → (∀ β : ℝ, β < 1 / 2 → ¬ HasBound lam β) →
    ∃ (ε : ℕ → ℝ) (S : Scales), RecordScales lam ε S

/--
They satisfy the hypotheses of the limiting family with `q = sqrt` and `κ = 1`. The exponents of
this pair are narrower than `b = 1/4`, `B = 3/4`, which they imply.
-/
def RecordsScaleHyp : Prop :=
  ∀ (lam : ℝ) (ε : ℕ → ℝ) (S : Scales), RecordScales lam ε S →
    ScaleHyp lam (3 / 8) (5 / 8) 1 Real.sqrt S

/-- The response unit at the record length is `n ^ (1/2 + o(1))`. -/
def RateHyp (S : Scales) : Prop := ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
    (S.n j : ℝ) ^ (1 / 2 - δ) ≤ S.unit j ∧ S.unit j ≤ (S.n j : ℝ) ^ (1 / 2 + δ)

/-- The record scales have this rate. -/
def RecordsRate : Prop := ∀ (lam : ℝ) (ε : ℕ → ℝ) (S : Scales), RecordScales lam ε S → RateHyp S

end ArwHyper
