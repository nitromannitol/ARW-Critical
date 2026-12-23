import OdometerGrowth

/-!
# The solution

The statements of `Challenge.lean`, where the definitions are those of the library; each proof is the library theorem.
-/

namespace OdometerGrowthAudit

theorem theoremTwo : OdometerGrowth.TheoremTwo := by
  exact OdometerGrowth.theoremTwo

theorem exclusive : OdometerGrowth.Exclusive := by
  exact OdometerGrowth.exclusive

theorem interiorRecurrent : OdometerGrowth.InteriorRecurrent := by
  exact OdometerGrowth.interiorRecurrent

theorem trimming : OdometerGrowth.Trimming := by
  exact OdometerGrowth.trimming

theorem subqOfNotRec : OdometerGrowth.SubqOfNotRec := by
  exact OdometerGrowth.subqOfNotRec

theorem closeCount_of_quad : OdometerGrowth.CloseCountOfQuad := by
  exact OdometerGrowth.closeCount_of_quad

theorem subq_of_not_closeCount : OdometerGrowth.SubqOfNotCloseCount := by
  exact OdometerGrowth.subq_of_not_closeCount

theorem theoremOne : OdometerGrowth.TheoremOne := by
  exact OdometerGrowth.theoremOne

theorem roundedLimit : OdometerGrowth.RoundedLimit := by
  exact OdometerGrowth.roundedLimit

theorem sinkIsCount : OdometerGrowth.SinkIsCount := by
  exact OdometerGrowth.sinkIsCount

theorem openIsCount : OdometerGrowth.OpenIsCount := by
  exact OdometerGrowth.openIsCount

theorem constantHeight : OdometerGrowth.ConstantHeight := by
  exact OdometerGrowth.constantHeight

theorem constantFull : OdometerGrowth.ConstantFull := by
  exact OdometerGrowth.constantFull

end OdometerGrowthAudit
