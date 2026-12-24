/-
The end statements of the part on the tree: the rank identities, the linear system and `A_h`, the
series of the critical density `r_h`, and the single seed at `r_h`: tails, survival, and the bound
of the threshold by `r_h`. Definitions and statements only.

Line numbers are those of the text. `r_h` is `rCrit d lam α h`.
-/
import LongRange.StageBTree
import LongRange.Walk

open MeasureTheory ArwMonotonicity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

/-! ## `eq:rank`, `eq:aug`, `eq:A` -/

/-- **`eq:rank`** (lines 105-112), with `ν F = 1`. -/
def RankEnd : Prop := OperatorPiece ∧ RankPiece

/-- **`l:linear`** (lines 114-123): `eq:aug` has a unique bounded solution with its bound, and for
data polynomial in `p` the solution is close to Laurent polynomials in `p`. -/
def AugEnd : Prop := SystemPiece ∧ LaurentPiece

/-- **`A_h`** (lines 125-132 and 295): `eq:A`, the root `r_h` as the zero of `A_h` at `p = 1`,
the identity at strong killing and the limit along the tori. -/
def AhEnd : Prop :=
  ExpansionPiece ∧ DerivativePiece ∧ RootPiece ∧ StrongKillingPiece ∧ TorusLimitPiece ∧ CritPiece

/-! ## The series of `r_h` in `α` -/

/-- **`r_h` has an expansion in powers of `α` to every order** (lines 316-333). -/
def RootSeries : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 1 ≤ h → ∃ c : ℕ → ℝ, ∀ q : ℕ, 1 ≤ q →
    ∃ α₀ C : ℝ, 0 < α₀ ∧ 0 < C ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      |rCrit d lam α h - ∑ k ∈ Finset.range q, c k * α ^ k| ≤ C * α ^ q

/-! ## The single seed at `r_h`

`k ≥ 2` is the exponent with `n ≤ ε^(-2 k)` and `δ ≥ ε^k`, and `h > 10 (B + k + 1)` with
`B = seedB d k` (line 139). -/

/-- The scaling window of the tails: `α → 0`, `n → ∞`, `n ≤ ε ^ (-2 k)`,
`√n (r - r_h) → a`. -/
structure Window (d : ℕ) (lam : ℝ) (k h : ℕ) (a : ℝ) (α : ℕ → ℝ) (n : ℕ → ℕ) (r : ℕ → ℝ) :
    Prop where
  alpha : Tendsto α atTop (𝓝[>] 0)
  size : Tendsto n atTop atTop
  bound : ∀ m, (n m : ℝ) ≤ (eps d (α m))⁻¹ ^ (2 * k)
  density : ∀ m, r m ∈ Set.Icc (0 : ℝ) 1
  near : Tendsto (fun m => Real.sqrt (n m) * (r m - rCrit d lam (α m) h)) atTop (𝓝 a)

/-- **The scaling at `r_h`: `eq:tail`** for `J` and `R` (line 159). -/
def TailAtRoot : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ k h : ℕ, 2 ≤ k → 10 * (seedB d k + k + 1) < h →
    ∀ (a : ℝ) (α : ℕ → ℝ) (n : ℕ → ℕ) (r : ℕ → ℝ), Window d lam k h a α n r →
      ∀ x : ℝ, 0 < x →
        Tendsto (fun m => Real.sqrt (n m) *
            (law d lam (α m) (r m)).real {ω | ENNReal.ofReal (x * n m) ≤ (J ω : ℝ≥0∞)})
          atTop (𝓝 (tailLimit lam a x)) ∧
        Tendsto (fun m => Real.sqrt (n m) *
            (law d lam (α m) (r m)).real {ω | ENNReal.ofReal (x * n m) ≤ (R ω : ℝ≥0∞)})
          atTop (𝓝 (tailLimit lam a x))

/-- **Survival at `r_h + δ` is at least `(1 - o(1)) δ / s`**, `δ ≥ ε^k` (line 175). -/
def SurvivalLower : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ k h : ℕ, 2 ≤ k → 10 * (seedB d k + k + 1) < h →
    ∀ η : ℝ, 0 < η → ∃ α₀ δ₁ : ℝ, 0 < α₀ ∧ 0 < δ₁ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      ∀ δ ∈ Set.Icc (eps d α ^ k) δ₁,
        (1 - η) * δ / sOf lam ≤ theta d lam α (rCrit d lam α h + δ)

/-- **Survival at `r_h + δ` is at most `(1 + o(1)) δ / s`**, `δ ≥ ε^k` (line 159, last
sentence). -/
def SurvivalUpper : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ k h : ℕ, 2 ≤ k → 10 * (seedB d k + k + 1) < h →
    ∀ η : ℝ, 0 < η → ∃ α₀ δ₁ : ℝ, 0 < α₀ ∧ 0 < δ₁ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      ∀ δ ∈ Set.Icc (eps d α ^ k) δ₁,
        theta d lam α (rCrit d lam α h + δ) ≤ (1 + η) * δ / sOf lam

/-- **`r_c ≤ r_h + ε^k`** (lines 136 and 175). -/
def ThresholdUpper : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ k h : ℕ, 2 ≤ k → 10 * (seedB d k + k + 1) < h →
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      rhoStar d lam α ≤ rCrit d lam α h + eps d α ^ k

/-- All end statements of the part on the tree. -/
def TreeEnds : Prop :=
  RankEnd ∧ AugEnd ∧ AhEnd ∧ RootSeries ∧ TailAtRoot ∧ SurvivalLower ∧ SurvivalUpper ∧
    ThresholdUpper

end StageB
end ArwLongrange
