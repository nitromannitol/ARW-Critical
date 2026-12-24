/-
`th:unif`, from `th:full` alone.
-/
import PairedD1.Avalanche.All
import PairedD1.Uniform.Statements
import PairedD1.Uniform.ExitCounts
import PairedD1.Uniform.ExitDisp
import PairedD1.Uniform.Extension
import PairedD1.Uniform.ExtDisp
import PairedD1.Uniform.ShiftInvariance
import PairedD1.Uniform.SumDeviation
import PairedD1.Uniform.TvArrive
import PairedD1.Uniform.Trans
import PairedD1.Uniform.Comparison
import PairedD1.Uniform.UnifTheorem
import PairedD1.Uniform.EveryInterval

namespace ArwPaired

theorem unif_of_full (hfull : FullTheorem) : UnifTheorem ∧ EveryInterval := by
  obtain ⟨_, _, _, chain, law, _, _, _, prod, window⟩ := partA_closed
  exact unif_of chain law window thQ_closed (FrequencyPiece_holds prod) hfull ExitCounts_holds
    ExitDisp_holds Extension_holds ExtDisp_holds ShiftInvariance_holds SumDeviation_holds
    TvK.TvArrive_holds TransAt_holds Comparison_holds
    (fun a b c d => ⟨UnifTheorem_holds a b c d, EveryInterval_holds a b c d⟩)

end ArwPaired

#print axioms ArwPaired.unif_of_full
