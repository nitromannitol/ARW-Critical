/-
The theorems on the one-dimensional stochastic sandpile with no premise: `PileChain`,
`DensTheorem` (`t:dens`), `FullTheorem` (`th:full`), `PolyTheorem` (`co:poly`), and the two
displays of `th:unif`, `UnifTheorem` and `EveryInterval`.
-/
import PairedD1.Density.Concentration
import PairedD1.Tails.All
import PairedD1.Uniform.All

namespace ArwPaired

theorem tails_closed : PileChain ∧ DensTheorem ∧ FullTheorem ∧ PolyTheorem :=
  rootPileClosed partB_closed

theorem unif_closed : UnifTheorem ∧ EveryInterval :=
  unif_of_full tails_closed.2.2.1

end ArwPaired
