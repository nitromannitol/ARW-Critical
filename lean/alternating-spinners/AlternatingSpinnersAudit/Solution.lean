import AlternatingSpinners

namespace AlternatingSpinnersAudit

theorem separation : Alternating.Separation := by
  exact Alternating.Separation_holds

theorem no_extension : Alternating.NoExtension := by
  exact Alternating.NoExtension_holds

theorem HV : Alternating.HVStatement := by
  exact Alternating.HVStatement_holds

theorem AB : Alternating.ABStatement := by
  exact Alternating.ABStatement_holds

end AlternatingSpinnersAudit
