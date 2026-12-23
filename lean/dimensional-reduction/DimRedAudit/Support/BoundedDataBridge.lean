module

public import Mathlib
public import DimRed.Later.BoundedDataClosed
public import DimRedAudit.BoundedData.SolutionBasic

@[expose] public section

/-!
# Bridges for `BoundedData`: Mathlib-only vocabulary to the repository

The vocabulary of `DimRedAudit/BoundedData/SolutionBasic.lean` copies the repository definitions.
The definitions that are not recursive agree with their counterparts by unfolding. The odometer is
defined by recursion on time, so its equality is proved by induction, and the definitions built on
it follow by rewriting. It is imported by the solution of this pair only.
-/

namespace DimRed.StatementAudit.Bridge

/-- The two odometers agree at every time, by induction on the time. -/
theorem odo_eq : @StatementAudit.odo = @DimRed.odo := by
  funext d N s₀ t
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x
    rw [StatementAudit.odo, DimRed.odo, ih]
    rfl

theorem odoInf_eq : @StatementAudit.odoInf = @DimRed.odoInf := by
  funext d N s₀ x
  simp only [StatementAudit.odoInf, DimRed.odoInf, odo_eq]

theorem termOdo_eq : @StatementAudit.termOdo = @DimRed.Later.termOdo := by
  funext d N s₀ p
  simp only [StatementAudit.termOdo, DimRed.Later.termOdo, odoInf_eq]

end DimRed.StatementAudit.Bridge
