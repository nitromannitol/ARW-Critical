/-
Full windows of `g` sites of the stationary chain have probability at most `C exp (-c g)`, without
any hypothesis.
-/
import PairedD1.FullWindows.Statements
import PairedD1.Chain.BlockProduct
import PairedD1.Chain.AllStationary
import PairedD1.Chain.ModelsExist
import PairedD1.FullWindows.PairFull
import PairedD1.FullWindows.FullFromPair

namespace ArwPaired

theorem fullExp_holds : FullExp :=
  partJ0_of PairFull_holds (BlockProduct_holds AllStationary_holds) ModelsExist_holds
    FullFromPair_holds

end ArwPaired
