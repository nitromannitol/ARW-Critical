module

public import Mathlib
public import DimRed.Later.Closed
public import DimRedAudit.CodimensionZero.SolutionBasic

@[expose] public section

/-!
# Bridges for `CodimensionZero`: Mathlib-only vocabulary to the repository

The vocabulary of `DimRedAudit/CodimensionZero/SolutionBasic.lean` copies the repository
definitions. The definitions that are not recursive agree with their counterparts by unfolding. The
odometer is defined by recursion on time, so its equality is proved by induction, and the
definitions built on it follow by rewriting. It is imported by the solution of this pair only.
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

theorem odoUnif_eq : @StatementAudit.odoUnif = @DimRed.odoUnif := by
  funext d N t x
  simp only [StatementAudit.odoUnif, DimRed.odoUnif, odo_eq]

theorem sandpUnif_eq : @StatementAudit.sandpUnif = @DimRed.sandpUnif := by
  funext d N t x
  simp only [StatementAudit.sandpUnif, StatementAudit.sandp, DimRed.sandpUnif, DimRed.sandp, odo_eq]
  rfl

theorem odoInf_eq : @StatementAudit.odoInf = @DimRed.odoInf := by
  funext d N s₀ x
  simp only [StatementAudit.odoInf, DimRed.odoInf, odo_eq]

theorem odoInfUnif_eq : @StatementAudit.odoInfUnif = @DimRed.odoInfUnif := by
  funext d N x
  simp only [StatementAudit.odoInfUnif, DimRed.odoInfUnif, odoInf_eq]

theorem sandpInfUnif_eq : @StatementAudit.sandpInfUnif = @DimRed.sandpInfUnif := by
  funext d N x
  simp only [StatementAudit.sandpInfUnif, DimRed.sandpInfUnif, odoInfUnif_eq]
  rfl

theorem lineOdo_eq : @StatementAudit.lineOdo = @DimRed.Later.lineOdo := by
  funext N t i
  simp only [StatementAudit.lineOdo, DimRed.Later.lineOdo, odoUnif_eq]
  rfl

end DimRed.StatementAudit.Bridge
