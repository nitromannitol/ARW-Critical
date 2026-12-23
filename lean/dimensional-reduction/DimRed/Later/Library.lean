/-
The four theorems of the libraries which the root takes as hypotheses have exactly the types
written there. Each proof below is the library theorem itself.
-/
module

public import DimRed.Later.Root
public import DimRed.MainTheorems
public import DimRed.Support.Symmetry
public import LatticeProb.Sandpile.FdBR.Stabilize

@[expose] public section

namespace DimRed.Later

theorem libCubeSym_holds : LibCubeSym := @DimRed.odo_cubeSym

theorem libParabolic_holds : LibParabolic := @DimRed.parabolic_comparison

theorem libDimRed_holds : LibDimRed := @DimRed.dimensional_reduction

theorem libStabilize_holds : LibStabilize := @LatticeProb.Sandpile.fdbr_podo_stabilizes

end DimRed.Later
