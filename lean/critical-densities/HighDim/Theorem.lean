/-
The density expansion for activated random walk in high dimension, `t:main` of the text (l.64-71),
with the coefficients as polynomials (l.327-331), from the proved pieces.
-/
import HighDim.Root
import HighDim.TiltIdentity
import HighDim.LoopBound
import HighDim.Violations
import HighDim.Factorization
import HighDim.SmoothARW
import HighDim.Counting
import HighDim.WalkSmall
import HighDim.Bonferroni
import HighDim.OneStep
import HighDim.ExpAlgebra
import HighDim.DepthStep
import HighDim.CondExpansion
import HighDim.LogExpansion
import HighDim.LpolFrom
import HighDim.Agreement
import HighDim.Entropy
import HighDim.TinySmall
import HighDim.Support
import HighDim.Invariance
import HighDim.Decomposition
import HighDim.Embeddings
import HighDim.PolyFrom
import HighDim.EdgeCoeffs
import HighDim.PathCoeff
import HighDim.CycleCoeff
import HighDim.LowFrom

namespace ArwHighDim

/-- The expansion of the density and its coefficients, with no hypothesis left. -/
theorem mainARW_holds : MainARWExpansion ∧ MainARWCoeffs :=
  part_A
    TiltIdentity_holds LoopBound_holds Violations_holds Factorization_holds SmoothARW_holds
    Counting_holds WalkSmall_holds Bonferroni_holds OneStep_holds ExpAlgebra_holds DepthStep_holds
    CondExpansion_holds LogExpansion_holds LpolFrom_holds Agreement_holds Entropy_holds
    TinySmall_holds Support_holds Invariance_holds Decomposition_holds Embeddings_holds
    PolyFrom_holds EdgeCoeffs_holds PathCoeff_holds CycleCoeff_holds LowFrom_holds

end ArwHighDim
