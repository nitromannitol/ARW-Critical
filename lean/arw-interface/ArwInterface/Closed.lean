/-
Activated random walk in dimension one, the driven odometer: the statements joined.

Each of the statements which `ArwInterface.mainTheorem_of` takes as an argument is proved in
another file. This file puts them together.
-/
import ArwInterface.Final
import HyperuniformD1.Wired.Main
import ArwInterface.BinomialMoment
import ArwInterface.VarAsymp
import ArwInterface.NodeIdentities
import ArwInterface.BnIncrement
import ArwInterface.SnIncrement
import ArwInterface.Balance1
import ArwInterface.BalancePiece
import ArwInterface.BasicPiece
import ArwInterface.BoundedCLT
import ArwInterface.Centered
import ArwInterface.Compact
import ArwInterface.DriverExists
import ArwInterface.ErrorsVanish
import ArwInterface.ExactVar
import ArwInterface.FddLimit
import ArwInterface.FreshMoments
import ArwInterface.FreshProof
import ArwInterface.HuTail
import ArwInterface.InputIntegral
import ArwInterface.InputVar
import ArwInterface.InsCoins
import ArwInterface.InterpBasic
import ArwInterface.Jumps
import ArwInterface.LawStates
import ArwInterface.LimitVariance
import ArwInterface.LittleHolderClosure
import ArwInterface.LpPiece
import ArwInterface.MomentsU
import ArwInterface.NodeReplacement
import ArwInterface.PairLawHolds
import ArwInterface.ReadMartProof
import ArwInterface.ReadOrder
import ArwInterface.Rough
import ArwInterface.ScalarCLT
import ArwInterface.SignMean
import ArwInterface.SignMoments
import ArwInterface.SignReplace
import ArwInterface.SignReplaceSmall
import ArwInterface.SignsIndep
import ArwInterface.SlutskyAcross
import ArwInterface.SpatialAssembly
import ArwInterface.VarSums
import ArwInterface.WalkDom
import ArwInterface.WalkLaw

namespace ArwInterface

/-- The statements which give the facts about the model. -/
theorem consRows : ConsRows where
  infiniteJumps := infiniteJumps_holds
  usedSigns := usedSigns_holds
  walkDom := walkDom_holds
  walkLaw := walkLaw_holds
  visitMoments := visitMoments
  freshSigns := FreshSigns_holds
  freshMoments := freshMoments_of_readMartingale ReadMartingale_holds
  uncurryLaw := uncurryLaw_holds
  signMean := SignMean_holds
  readOrder := readOrder_of_walkDom walkDom_holds
  terminates := terminates
  basic := BasicPiece_holds
  balance1 := balance1_holds
  balance := BalancePiece_holds
  lawStates := lawStates_holds
  momentsU := momentsU
  centered := CenteredPiece_holds
  signMoments := SignMomentsPiece_holds
  huTail := HuTail_holds
  lp := LpPiece_holds

/-- The statements on the variances and on the scalar limit. -/
theorem varRows : VarRows where
  varSums := varSums_varBounds_hold.1
  varBounds := varSums_varBounds_hold.2
  inputVar := inputVar_of_varSums varSums_varBounds_hold.1
  boundedCLT := BoundedCLT_holds
  slutsky := SlutskyAcross_holds
  exactVar := ExactVar_holds
  varAsymp := VarAsymp_holds
  signReplace := signReplace_holds
  signReplaceSmall := signReplaceSmall_holds
  signsIndep := signsIndep_holds
  scalarCLT := scalarCLT_holds

/-- The statements on the spatial limit which speak of a process. -/
theorem spatialRows : SpatialRows where
  closed := littleHolderClosed_holds
  compact := holderCompact_holds
  snIncrement := SnIncrement_holds
  bnIncrement := bnIncrement_of_binomialMoment BinomialMoment_holds
  nodeReplacement := nodeReplacement_holds
  fddLimit := fddLimit_holds
  lawFromTightAndFdd := lawFromTightAndFdd_holds
  nodeIdentities := nodeIdentities_of_interp interp_basic_holds.2.2.1 interp_basic_holds.1
  errorsVanish := errorsVanish_of_interpBounds interp_basic_holds.2.2.2
  inputIntegral := inputIntegral_of_interp interp_basic_holds.1 interp_basic_holds.2.2.2
  assembly := spatialAssembly_holds

/-- The statements about the limit object and the space. -/
theorem limitRows : LimitRows where
  driver := DriverExists_holds
  interpHolder := interp_basic_holds.2.1
  closure := LittleHolderIsClosure_holds
  variance := LimitVariance_holds
  rough := limitRough

/-- The final theorem from the input alone. -/
theorem finalStatement_of_input (input : ArwHyper.Fluctuations) : FinalStatement :=
  finalStatement_of
    (consRows.terminates consRows.infiniteJumps consRows.walkDom consRows.walkLaw)
    (mainTheorem_of input consRows varRows spatialRows limitRows) input

/-- The final theorem, with no hypothesis: the input is the bound on the number of particles
under the stationary law, `ArwHyper.Wired.fluctuations_closed`. -/
theorem finalStatement : FinalStatement :=
  finalStatement_of_input ArwHyper.Wired.fluctuations_closed

end ArwInterface
