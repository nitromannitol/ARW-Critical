import RotorReversal

namespace RotorReversalAudit

theorem opposite_backward : Rotor.Reversal.opposite_backward_statement := by
  exact Rotor.Reversal.opposite_backward_statement_holds

theorem one_round : Rotor.Reversal.one_round_statement := by
  exact Rotor.Reversal.one_round_statement_holds

theorem iterate : Rotor.Reversal.iterate_statement := by
  exact Rotor.Reversal.iterate_statement_holds

theorem reach_iff : Rotor.Reversal.reach_iff_statement := by
  exact Rotor.Reversal.reach_iff_statement_holds

theorem union_property : Rotor.Reversal.union_property_statement := by
  exact Rotor.Reversal.union_property_statement_holds

theorem passage : Rotor.Reversal.passage_statement := by
  exact Rotor.Reversal.passage_statement_holds

theorem passage_backward : Rotor.Reversal.passage_backward_statement := by
  exact Rotor.Reversal.passage_backward_statement_holds

end RotorReversalAudit
