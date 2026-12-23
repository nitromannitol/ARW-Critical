module

public import Mathlib
public import DimRed.Later.Closed
public import DimRed.Later.LineClosed
public import DimRed.Later.PointSourceFinite
public import DimRedAudit.PointSource.SolutionBasic
public import DimRedAudit.Support.PointSourceBridge

@[expose] public section

/-!
# Solution: PointSource

`DimRedAudit/PointSource/Challenge.lean` imports only Mathlib and states the theorems with one
intentional `sorry` each. This solution imports the repository and the copy of the challenge's
vocabulary, and proves the same statements from the theorems of `DimRed/Later/` through the bridges
in `DimRedAudit/Support/PointSourceBridge.lean`.
-/

namespace DimRed.StatementAudit.PointSource

/-- The two facts that give `sig` and `rad` their meaning, for the line and the plane
(Fey, Levine and Peres). -/
theorem point_source_finite :
    ∀ d : ℕ, d = 1 ∨ d = 2 → ∀ n : ℕ,
      Stabilizable (source d n) ∧ {x : Site d | sig d n x ≠ 2 * (d : ℤ) - 2}.Finite := by
  rw [Bridge.stabilizable_eq, Bridge.source_eq, Bridge.sig_eq]
  exact DimRed.Later.pointSourceFinite_holds

/-- The radius is unbounded, so "all sufficiently large radii" is not empty. The source of the
conjecture states that the radius has order `n^{1/d}`. -/
theorem radius_unbounded :
    ∀ R : ℕ, ∃ n : ℕ, R ≤ rad 2 n := by
  rw [Bridge.rad_eq]
  exact DimRed.Later.radUnbounded_closed

/-- For all `n` with large enough radius, on the outer part of the axis the height is `3`, except
possibly at one pair of opposite sites. "Sufficiently large radii" is read over all `n` with
`rad 2 n ≥ R0`. -/
theorem outer_axis :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ R0 : ℕ, ∀ n : ℕ, R0 ≤ rad 2 n →
      ∃ p : ℤ, ∀ x : ℤ, (1 - ε) * (rad 2 n : ℝ) < |(x : ℝ)| → |x| ≤ (rad 2 n : ℤ) →
        x ≠ p → x ≠ -p → sig 2 n ![x, 0] = 3 := by
  rw [Bridge.rad_eq, Bridge.sig_eq]
  exact DimRed.Later.outerAxis_closed

/-- The conjecture for `d = 2`: a `λ < 1` such that for every `n ≥ 1` some `m ≥ 1` makes all but
`O(rad^{d-2}) = O(1)` sites of `A_λ = (Q_rad ∖ Q_{λ rad}) ∩ ℤ` exact matches. `0 < λ` is asked as
well. The counted set lies in `[-rad, rad]`, so `ncard` counts it. -/
theorem planar_dimensional_reduction :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧
      {x : ℤ | |x| ≤ (rad 2 n : ℤ) ∧ lam * (rad 2 n : ℝ) < |(x : ℝ)| ∧
        sig 2 n ![x, 0] ≠ 2 + sig 1 m (fun _ => x)}.ncard ≤ C := by
  rw [Bridge.rad_eq, Bridge.sig_eq]
  exact DimRed.Later.dimReductionBookTwo_closed

end DimRed.StatementAudit.PointSource
