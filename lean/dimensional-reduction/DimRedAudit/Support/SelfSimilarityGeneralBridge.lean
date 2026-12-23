module

public import Mathlib
public import DimRed.Later.SelfSimilarityClosed
public import DimRedAudit.SelfSimilarityGeneral.SolutionBasic

@[expose] public section

/-!
# Bridges for `SelfSimilarityGeneral`: Mathlib-only vocabulary to the repository

The vocabulary of `DimRedAudit/SelfSimilarityGeneral/SolutionBasic.lean` copies the repository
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

theorem tau_eq : @StatementAudit.tau = @DimRed.Later.tau := by
  funext d j k
  simp only [StatementAudit.tau, DimRed.Later.tau, odo_eq]
  rfl

end DimRed.StatementAudit.Bridge
