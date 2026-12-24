/-
Convergence in law of `(S_n, B_n)`, with the Hölder tightness and the interpolation lemmas put in.
-/
import ArwInterface.PairLaw
import ArwInterface.HolderTight
import ArwInterface.InterpBasic
import ArwInterface.InterpIncrement

namespace ArwInterface

theorem lawFromTightAndFdd_holds : LawFromTightAndFdd :=
  lawFromTightAndFdd_of_pieces HolderTight_holds
    (interpIncrement_of_isLinear interp_basic_holds.1) interp_basic_holds.2.1

end ArwInterface
