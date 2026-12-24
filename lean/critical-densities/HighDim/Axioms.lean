import HighDim.Agreement
import HighDim.Bonferroni
import HighDim.CondExpansion
import HighDim.Counting
import HighDim.CutAgree
import HighDim.CycleCoeff
import HighDim.Decomposition
import HighDim.DepthStep
import HighDim.EdgeCoeffs
import HighDim.Embeddings
import HighDim.Entropy
import HighDim.ExpAlgebra
import HighDim.Factorization
import HighDim.Invariance
import HighDim.LogExpansion
import HighDim.LoopBound
import HighDim.LowFrom
import HighDim.LpolFrom
import HighDim.OneStep
import HighDim.PathCoeff
import HighDim.PolyFrom
import HighDim.SmoothARW
import HighDim.Support
import HighDim.TiltIdentity
import HighDim.TinySmall
import HighDim.Violations
import HighDim.WalkSmall
import HighDim.Strict.Theorem
import HighDim.Theorem
import HighDim.SSMTheorem
import HighDim.Ident.Theorem
import HighDim.Ident.MainSSM
import HighDim.One.Proof

/-! The axioms of the theorems and of every piece. Each line prints `propext`, `Classical.choice`
and `Quot.sound`, and nothing else. -/

#print axioms ArwHighDim.Strict.drivenSSMStrict_holds
#print axioms ArwHighDim.mainARW_holds
#print axioms ArwHighDim.part_A
#print axioms ArwHighDim.Agreement_holds
#print axioms ArwHighDim.Bonferroni_holds
#print axioms ArwHighDim.CondExpansion_holds
#print axioms ArwHighDim.Counting_holds
#print axioms ArwHighDim.cutAgree_holds
#print axioms ArwHighDim.CycleCoeff_holds
#print axioms ArwHighDim.Decomposition_holds
#print axioms ArwHighDim.DepthStep_holds
#print axioms ArwHighDim.EdgeCoeffs_holds
#print axioms ArwHighDim.Embeddings_holds
#print axioms ArwHighDim.Entropy_holds
#print axioms ArwHighDim.ExpAlgebra_holds
#print axioms ArwHighDim.Factorization_holds
#print axioms ArwHighDim.Invariance_holds
#print axioms ArwHighDim.LogExpansion_holds
#print axioms ArwHighDim.LoopBound_holds
#print axioms ArwHighDim.LowFrom_holds
#print axioms ArwHighDim.LpolFrom_holds
#print axioms ArwHighDim.OneStep_holds
#print axioms ArwHighDim.PathCoeff_holds
#print axioms ArwHighDim.PolyFrom_holds
#print axioms ArwHighDim.SmoothARW_holds
#print axioms ArwHighDim.Support_holds
#print axioms ArwHighDim.TiltIdentity_holds
#print axioms ArwHighDim.TinySmall_holds
#print axioms ArwHighDim.Violations_holds
#print axioms ArwHighDim.WalkSmall_holds
#print axioms ArwHighDim.Strict.Rising_holds
#print axioms ArwHighDim.Strict.Forbids_holds
#print axioms ArwHighDim.Strict.Matching_holds
#print axioms ArwHighDim.Strict.Averaging_holds
#print axioms ArwHighDim.Strict.Gain_holds
#print axioms ArwHighDim.Strict.OneSite_holds
#print axioms ArwHighDim.Strict.AllSites_holds
#print axioms ArwHighDim.Strict.NegMarks_holds
#print axioms ArwHighDim.Strict.LogTwo_holds
#print axioms ArwHighDim.Strict.DetCost_holds
#print axioms ArwHighDim.Strict.FiniteFrom_holds
#print axioms ArwHighDim.Strict.CubeEdges_holds
#print axioms ArwHighDim.Strict.Numbers_holds
#print axioms ArwHighDim.Strict.LimitStep_holds
#print axioms ArwHighDim.Strict.drivenBound_of
#print axioms ArwHighDim.One.strictAll_of
#print axioms ArwHighDim.One.identSSMOne_holds
#print axioms ArwHighDim.One.drivenBoundAll_holds
#print axioms ArwHighDim.One.fixOne_holds
#print axioms ArwHighDim.One.strictAll_holds
#print axioms ArwHighDim.mainSSMExpansion_holds
#print axioms ArwHighDim.drivenSSMExpansion_holds
#print axioms ArwHighDim.identSSM_holds
#print axioms ArwHighDim.strictTwo_holds
#print axioms ArwHighDim.SSMTilt_holds
#print axioms ArwHighDim.SmoothSSM_holds
#print axioms ArwHighDim.cutB_holds
#print axioms ArwHighDim.LevelB_holds
#print axioms ArwHighDim.ZeroFrom_holds
#print axioms ArwHighDim.EntropyB_holds
#print axioms ArwHighDim.SupportB_holds
#print axioms ArwHighDim.InvarianceB_holds
#print axioms ArwHighDim.DecompB_holds
#print axioms ArwHighDim.polyB_holds
#print axioms ArwHighDim.EdgeTwoSSM_holds
#print axioms ArwHighDim.EdgeThreeSSM_holds
#print axioms ArwHighDim.PathTwoSSM_holds
#print axioms ArwHighDim.PathFourSSM_holds
#print axioms ArwHighDim.PathB_holds
#print axioms ArwHighDim.CycleSSM_holds
#print axioms ArwHighDim.LowB_holds
#print axioms ArwHighDim.SOdoPiece_holds
#print axioms ArwHighDim.WeavePiece_holds
#print axioms ArwHighDim.ShiftFresh_holds
#print axioms ArwHighDim.ParityPiece_holds
#print axioms ArwHighDim.ThreeStagePiece_holds
#print axioms ArwHighDim.TerminalPiece_holds
#print axioms ArwHighDim.HighPiece_holds
#print axioms ArwHighDim.SsmFactsPiece_holds
#print axioms ArwHighDim.SsmTransfer_holds
#print axioms ArwHighDim.T5Gen_holds
#print axioms ArwHighDim.CondGen_holds
#print axioms ArwHighDim.GrowGen_holds
#print axioms ArwHighDim.SsmTuple_holds
#print axioms ArwHighDim.SubPiece_holds
#print axioms ArwHighDim.ExitPiece_holds
#print axioms ArwHighDim.ChainPiece_holds
#print axioms ArwHighDim.SuperProb_holds
#print axioms ArwHighDim.SuperLimit_holds
#print axioms ArwHighDim.SuperAsm_holds
