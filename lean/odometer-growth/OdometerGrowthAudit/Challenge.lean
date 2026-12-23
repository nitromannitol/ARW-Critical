import OdometerGrowthAudit.CloseCountVocabulary

/-!
# Growth of the odometer of the abelian sandpile: the statements, with Mathlib only

Thirteen theorems, stated with every definition that they use; the definitions are in `Vocabulary.lean` and
`CloseCountVocabulary.lean`, which use only Mathlib. Each proof is the one intentional `sorry` of a challenge.
`Solution.lean` proves the same theorems from the library, and the comparator checks that the statements and all
definitions below them are identical. Permitted axioms: `propext`, `Classical.choice`, `Quot.sound`. The content of each
theorem is described in `README.md` beside this file.
-/

namespace OdometerGrowthAudit

theorem theoremTwo : OdometerGrowth.TheoremTwo := by
  sorry

theorem exclusive : OdometerGrowth.Exclusive := by
  sorry

theorem interiorRecurrent : OdometerGrowth.InteriorRecurrent := by
  sorry

theorem trimming : OdometerGrowth.Trimming := by
  sorry

theorem subqOfNotRec : OdometerGrowth.SubqOfNotRec := by
  sorry

theorem closeCount_of_quad : OdometerGrowth.CloseCountOfQuad := by
  sorry

theorem subq_of_not_closeCount : OdometerGrowth.SubqOfNotCloseCount := by
  sorry

theorem theoremOne : OdometerGrowth.TheoremOne := by
  sorry

theorem roundedLimit : OdometerGrowth.RoundedLimit := by
  sorry

theorem sinkIsCount : OdometerGrowth.SinkIsCount := by
  sorry

theorem openIsCount : OdometerGrowth.OpenIsCount := by
  sorry

theorem constantHeight : OdometerGrowth.ConstantHeight := by
  sorry

theorem constantFull : OdometerGrowth.ConstantFull := by
  sorry

end OdometerGrowthAudit
