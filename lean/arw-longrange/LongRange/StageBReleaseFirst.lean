/-
The first release alone (lines 305-313), for densities between `s - 2 eps` and `s`:
`FirstReleaseAsmPiece` of `StageBReleasePair` cut into two rows, the bound at one root in any
finite network, and the sum over the roots on the torus.

STATEMENTS ONLY: `def ... : Prop`. No row is proved here. The theorem at the end only applies the
rows to each other.
-/
import LongRange.StageBReleasePair

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

/-- **The first release at one root** (lines 307-311). The `D` of the root is at least the error
of the first release, plus the leading coefficient of the empty set times `Q(v)`, up to the error
of `eq:first` and, for each released site `i`, the cost of releasing `i` weighted by `P(v,i)^2`.

The term `err` stays as it is: its sign and size (Step 1) enter only in the sum over the roots.
The text writes `C P(i-v) T_i + Z_iv` for one release of `i`; here the cost has `(P + eps^2) Q(i)`
and both `bigZ i {v} v` and `bigZ i {v} i`, as in `LowBound`. The sum is over all `i`; the term
`i = v` has weight `P(v,v)^2 = 0`. -/
def FirstRoot : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q : ℕ, 4 ≤ q → ∀ c : ℝ, 1 ≤ c → ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε p r : ℝ)
      (β : V → ℕ),
    Kernel P ε c → Sup3 P ε c → Net P p lam → p ∈ Set.Ico (1 / 16 : ℝ) 1 →
    r ∈ Set.Icc (0 : ℝ) 1 → |r - sOf lam| ≤ 2 * ε → r ≤ sOf lam → ∀ v : V,
      err P p lam r (2 * q) β (∅, ∅, {v})
          + lead (sOf lam) p r P v ∅ * reach (StepOne.chain P p lam) r β {v}
          - C * (ε ^ 3 * reach (StepOne.chain P p lam) r β {v} +
              ∑ i, P v i ^ 2 * ((P v i + ε ^ 2) * reach (StepOne.chain P p lam) r β {i} +
                bigZ P p lam (2 * q) r β i {v} v + bigZ P p lam (2 * q) r β i {v} i))
        ≤ bigD (StepOne.chain P p lam) r β ∅ ∅ {v}

/-- The bound at one root from `eq:first` in coefficient norm, the measure after one release, the
last-release bound, rule (3) and the cost of releasing one more site. -/
def FirstRootPiece : Prop :=
  FactOne → LevelOnePiece → DBoundPiece → RuleThreePiece → LowBound → FirstRoot

/-- **The sum over the roots on the torus** (lines 307-313): the errors of the single roots are
absorbed by the signed error of the first release. -/
def FirstReleaseSumPiece : Prop :=
  FirstRoot → InterpPiece → FirstErrPiece → StepOne.HeldLe.{0} → FirstErrorTorus →
    LateNearbyTorus → ReleaseModelEnd → KernelPiece → Sup3TorusPiece → FirstReleasePiece

/-- The two rows give `FirstReleaseAsmPiece`. -/
theorem firstReleaseAsm_of_rows (h1 : FirstRootPiece) (h2 : FirstReleaseSumPiece) :
    FirstReleaseAsmPiece :=
  fun hlow hfact hlevel hinterp hfirst hdbound hrule hheld herr hlate hmodel hkernel hsup =>
    h2 (h1 hfact hlevel hdbound hrule hlow) hinterp hfirst hheld herr hlate hmodel hkernel hsup

end Release
end StageB
end ArwLongrange
