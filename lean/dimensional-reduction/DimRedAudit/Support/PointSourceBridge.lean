module

public import Mathlib
public import DimRed.Later.Closed
public import DimRed.Later.LineClosed
public import DimRed.Later.PointSourceFinite
public import DimRedAudit.PointSource.SolutionBasic

@[expose] public section

/-!
# Bridges for `PointSource`: Mathlib-only vocabulary to the repository

The vocabulary of `DimRedAudit/PointSource/SolutionBasic.lean` copies the repository definitions.
The definitions that are not recursive agree with their counterparts by unfolding. The odometer is
defined by recursion on time, so its equality is proved by induction, and the definitions built on
it follow by rewriting. It is imported by the solution of this pair only.
-/

namespace DimRed.StatementAudit.Bridge

theorem lap_eq {d : ℕ} (u : StatementAudit.Site d → ℤ) (x : StatementAudit.Site d) :
    StatementAudit.lap u x = LatticeProb.Sandpile.lap u x := by
  simp only [StatementAudit.lap, StatementAudit.nbrSum, StatementAudit.unit,
    LatticeProb.Sandpile.lap, LatticeProb.Sandpile.nbrSumZ, LatticeProb.unit]
  ring

/-- The two odometers on `ℤ^d` agree at every time, by induction on the time. -/
theorem podo_eq : @StatementAudit.podo = @LatticeProb.Sandpile.podo := by
  funext d s₀ t
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x
    rw [StatementAudit.podo, LatticeProb.Sandpile.podo, ih]
    simp only [lap_eq]

theorem pconf_eq : @StatementAudit.pconf = @LatticeProb.Sandpile.pconf := by
  funext d s₀ t x
  simp only [StatementAudit.pconf, LatticeProb.Sandpile.pconf, podo_eq, lap_eq]

theorem stabilizable_eq : @StatementAudit.Stabilizable = @LatticeProb.Sandpile.Stabilizable := by
  funext d s₀
  simp only [StatementAudit.Stabilizable, LatticeProb.Sandpile.Stabilizable, podo_eq]

theorem source_eq : @StatementAudit.source = @DimRed.Later.source := rfl

theorem finalConf_eq : @StatementAudit.finalConf = @DimRed.Later.finalConf := by
  funext d s₀
  simp only [StatementAudit.finalConf, DimRed.Later.finalConf, podo_eq, pconf_eq]

theorem sig_eq : @StatementAudit.sig = @DimRed.Later.sig := by
  funext d n
  simp only [StatementAudit.sig, DimRed.Later.sig, finalConf_eq, source_eq]

theorem rad_eq : @StatementAudit.rad = @DimRed.Later.rad := by
  funext d n
  simp only [StatementAudit.rad, DimRed.Later.rad, sig_eq]

end DimRed.StatementAudit.Bridge
