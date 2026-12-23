import FourSectors.Root
import FourSectors.ShapeBound
import FourSectors.Obstacle
import FourSectors.Crossing
import FourSectors.Cut
import FourSectors.Amplify
import FourSectors.Steps
import FourSectors.Chain
import FourSectors.LongPath
import FourSectors.Entry
import FourSectors.Gradient
import FourSectors.Sizes

/-!
The four sectors from three statements that are proved in the files imported by `Main`.
-/

namespace AlignedRotor.FourSectors

theorem crossing_of (shape : ShapeLog) (cut : CutLemma) (interior : Interior) (irrational : Irrational2) : Crossing :=
  crossing_of_parts limitDirection_holds (exitPaths_of (arcDepth_of shape interior) cut) irrational crossFromPath_holds

theorem theorem1_of_rest
    (sums : LatticeSums) (irrational : Irrational2)
    (last : Entry → ShapeLog → SizeBound → DirectionAll → ColourChain → Theorem1) :
    FirstEntryUnique ∧ Theorem1 :=
  theorem1_of_pieces ShapeLog_holds obstQ_holds kernelDiff_holds sums cutLemma_holds entry_holds stepEast_holds stepNorth_holds
    stepWest_holds stepSouth_holds colourChain_of gradient_of sizes_of irrational crossing_of longPath_of amplify_of last

end AlignedRotor.FourSectors
