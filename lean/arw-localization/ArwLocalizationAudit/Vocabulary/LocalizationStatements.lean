/-
The definitions of the module `Localization/Statements.lean` (this library) that the statement of the challenge
uses, restated under their library names. The code is copied from that module, and the comparator rejects the
solution if a definition used by the statement differs.
Line numbers "l." are those of results/07-subcritical-behavior/localization.tex.
-/
import ArwLocalizationAudit.Vocabulary.SpreadStatementsInner

/-! `ArwDensity.shift` is copied from `ArwDensity/Defs.lean` in `arw-density`. -/

namespace ArwDensity

open ArwMonotonicity

/-- The translate `V + z`. -/
def shift (d : ℕ) (z : Site d) (V : Finset (Site d)) : Finset (Site d) :=
  V.map (Equiv.addRight z).toEmbedding

end ArwDensity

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

end ArwLocalization
