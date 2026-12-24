import HyperuniformD1.Balanced.Statements
import HyperuniformD1.Balanced.Count

/-! # Restriction under the limit, for counts -/

open MeasureTheory ArwStacks ArwDensity ArwMonotonicity

namespace ArwHyper

theorem NeedRestrictionStmt_holds : NeedRestrictionStmt := by
  intro hR lam hlam
  obtain ⟨C, hC, h⟩ := hR
  refine ⟨C, hC, fun μ hμ x n hn m a => ?_⟩
  have h' := h lam hlam μ hμ x n hn {z | a < |(cnt z : ℝ) - m|}
  rw [Lib_Count_tailV]
  unfold tailZ
  simpa only [Set.mem_ofPred_eq, Lib_Count_countZ] using h'

end ArwHyper
