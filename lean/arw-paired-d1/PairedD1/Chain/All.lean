/-
The driven chain has one stationary law, it is the terminal law of the walk on the line, fair bits
lie below it, and `eq:prod`. No hypothesis.
-/
import PairedD1.Pile.Statements
import Thermodynamic.Sandpile.StatInvariant
import Thermodynamic.Sandpile.Unique
import PairedD1.Chain.AllStationary
import PairedD1.Chain.BlockProduct
import PairedD1.Chain.FairFromRising
import PairedD1.Chain.HalfForPile
import PairedD1.Chain.HalfFromFair
import PairedD1.Chain.LineGreen
import PairedD1.Chain.LineGreenSub
import PairedD1.Chain.ModelsExist
import PairedD1.Chain.RisingGo
import PairedD1.Chain.StatLine
import PairedD1.Chain.WindowFromBlock

namespace ArwPaired

theorem partA_closed : PartA :=
  partA_of ModelsExist_holds LineGreen_holds LineGreenSub_holds StatLine_holds
    ArwThermodynamic.Sandpile.statInvariant_holds ArwThermodynamic.Sandpile.stationaryUnique_holds RisingGo_holds
    FairFromRising_holds HalfFromFair_holds HalfForPile_holds AllStationary_holds
    BlockProduct_holds WindowFromBlock_holds

end ArwPaired

#print axioms ArwPaired.partA_closed
