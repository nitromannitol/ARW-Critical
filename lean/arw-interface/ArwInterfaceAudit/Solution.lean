import ArwInterface.Closed

/-
The statement of `Challenge.lean`, proved from the library.
-/

namespace ArwInterfaceAudit

/-- The statements on the driven odometer on a line. -/
theorem driven_odometer :
    ArwInterface.FinalStatement := by
  exact ArwInterface.finalStatement

end ArwInterfaceAudit
