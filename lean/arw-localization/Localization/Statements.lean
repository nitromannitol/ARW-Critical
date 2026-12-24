/-
Theorem `t:main` of `localization.tex` (SHA256 3d5cf250b5cdba45, l.66-79) for activated random
walk: definitions and `def LocalizationARW : Prop`, which `Main.lean` proves.

Differences from the text:
* `d ≥ 2`; the text says `d ≥ 1`.
* `rhoC` is `ArwDensity.rhoC`.
* `u(x)` is `ArwSpread.jumpsInf` and `u_V(x)` is `ArwSpread.jumpsV`, read as real numbers with
  `ENat.toNat`; that `u(x)` is almost surely finite is part of the statement.
* convergence in law is tested on bounded continuous functions.
-/
import Spread.StatementsInner

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped NNReal ENNReal Classical BoundedContinuousFunction Topology

namespace ArwLocalization

/-- `u(x)`, the number of jumps from `x`, as a real number (`0` on the null set where infinite). -/
noncomputable def uInf (d : ℕ) (ω : Stacks d) (x : Site d) : ℝ :=
  ((ArwSpread.jumpsInf d ω x).toNat : ℝ)

/-- `u_{B_R(x)}(x)`. -/
noncomputable def uBox (d R : ℕ) (ω : Stacks d) (x : Site d) : ℝ :=
  ((ArwSpread.jumpsV d (ArwDensity.shift d x (box d R)) ω x).toNat : ℝ)

/-- `|B_R|^{-1/2} ∑_{x ∈ B_R} (u(x) - E u(x))`. -/
noncomputable def normSum (d : ℕ) (lam : ℝ) (p : ℝ≥0) (R : ℕ) (ω : Stacks d) : ℝ :=
  (∑ x ∈ box d R, (uInf d ω x - ∫ ω', uInf d ω' x ∂stackMeasure d lam p))
    / Real.sqrt ((box d R).card : ℝ)

/-- The conclusions of the theorem at one density, with exponent `β`. -/
structure Conclusions (d : ℕ) (lam : ℝ) (p : ℝ≥0) (β : ℝ) : Prop where
  /-- `u(x)` is finite. -/
  finite : ∀ᵐ ω ∂stackMeasure d lam p, ∀ x, ArwSpread.jumpsInf d ω x ≠ ⊤
  /-- `u(x)` is square integrable. -/
  memLp : ∀ x, MemLp (fun ω => uInf d ω x) 2 (stackMeasure d lam p)
  /-- `e:local`, l.68-70. -/
  local_approx : ∃ C c : ℝ, 0 < c ∧ ∀ (x : Site d) (R : ℕ), 1 ≤ R →
    eLpNorm (fun ω => uInf d ω x - uBox d R ω x) 2 (stackMeasure d lam p)
      ≤ ENNReal.ofReal (C * Real.exp (-c * (R : ℝ) ^ β))
  /-- l.71-78: the variance series, the normalized variances and the Gaussian limit. -/
  clt : ∃ σ2 : ℝ≥0, 0 < σ2 ∧
    Summable (fun z : Site d =>
      |cov[fun ω => uInf d ω 0, fun ω => uInf d ω z; stackMeasure d lam p]|) ∧
    (σ2 : ℝ) = ∑' z : Site d,
      cov[fun ω => uInf d ω 0, fun ω => uInf d ω z; stackMeasure d lam p] ∧
    Filter.Tendsto (fun R : ℕ =>
        variance (fun ω => ∑ x ∈ box d R, uInf d ω x) (stackMeasure d lam p)
          / ((box d R).card : ℝ)) Filter.atTop (𝓝 (σ2 : ℝ)) ∧
    ∀ f : ℝ →ᵇ ℝ, Filter.Tendsto
      (fun R : ℕ => ∫ ω, f (normSum d lam p R ω) ∂stackMeasure d lam p) Filter.atTop
      (𝓝 (∫ y, f y ∂gaussianReal 0 σ2))

/-- **Theorem `t:main`** of `localization.tex` for activated random walk, `d ≥ 2`. -/
def LocalizationARW : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ β : ℝ, 0 < β ∧
    ∀ (lam : ℝ), 0 < lam → ∀ p : ℝ≥0, 0 < p → p < rhoC d lam → Conclusions d lam p β

end ArwLocalization
