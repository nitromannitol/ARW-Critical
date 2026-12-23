module

public import Mathlib
public import DimRed.Later.BoundedDataClosed
public import DimRedAudit.BoundedData.SolutionBasic
public import DimRedAudit.Support.BoundedDataBridge

@[expose] public section

/-!
# Solution: BoundedData

`DimRedAudit/BoundedData/Challenge.lean` imports only Mathlib and states the theorems with one
intentional `sorry` each. This solution imports the repository and the copy of the challenge's
vocabulary, and proves the same statements from the theorems of `DimRed/Later/` through the bridges
in `DimRedAudit/Support/BoundedDataBridge.lean`.
-/

namespace DimRed.StatementAudit.BoundedData

/-- Both inequalities, with the natural logarithm. Finiteness is stated with them, since `termOdo`
is `0` at an infinite value. `Fin 2` index `0` is `e₁`.
The case `s₀ ≡ 4` of Problem 1.4 is not addressed and stays open. -/
theorem bounded_data_diff :
    ∀ L : ℕ, 2 ≤ L → ∀ b : ℕ,
      (∀ p : Site 2, odoInf 2 (2 * L - 1) (cornerData b) p ≠ ⊤) ∧
      Real.log L / 16 - (b : ℝ) / 2
        ≤ (secondDiff (termOdo 2 (2 * L - 1) (cornerData b)) mid 0 : ℝ) ∧
      (secondDiff (termOdo 2 (2 * L - 1) (cornerData b)) mid 1 : ℝ)
        ≤ -(Real.log L / 16) + (3 - (b : ℝ)) / 2 := by
  rw [Bridge.odoInf_eq, Bridge.termOdo_eq]
  exact DimRed.Later.boundedDataDiff_closed

/-- At finite times too, at the centre and for restrictions of one initial configuration, no bound
is uniform in the size and the time. -/
theorem second_diff_unbounded :
    ∀ b : ℕ, ∀ C : ℝ, ∃ L : ℕ, 2 ≤ L ∧ ∃ t : ℕ,
      C < |(secondDiff (odo 2 (2 * L - 1) (cornerData b) t) mid 0 : ℝ)| := by
  rw [Bridge.odo_eq]
  exact DimRed.Later.secondDiffUnbounded_closed

/-- The negation of Problem 1.4 of the paper, in the plane: it is false that for every bound
`B` on the initial heights there is a bound `C` on the second differences of the odometer,
uniform in the side, the time, the data and the site. -/
theorem bounded_second_diff_false :
    ¬ ∀ B : ℕ, ∃ C : ℤ, ∀ (N t : ℕ) (s₀ : Site 2 → ℤ), (∀ p, 0 ≤ s₀ p ∧ s₀ p ≤ (B : ℤ)) →
      ∀ p : Site 2, inCube 2 N p → ∀ i : Fin 2, |secondDiff (odo 2 N s₀ t) p i| ≤ C := by
  rw [Bridge.odo_eq]
  exact DimRed.Later.boundedSecondDiffFalse_closed

end DimRed.StatementAudit.BoundedData
