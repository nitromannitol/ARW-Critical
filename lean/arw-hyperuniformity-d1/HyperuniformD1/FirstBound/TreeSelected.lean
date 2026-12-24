import HyperuniformD1.FirstBound.Steps
import HyperuniformD1.FirstBound.TreeMarginal

/-!
On the sites `1, ..., n` the tree law is the law of the two stacks conditioned on no directed cycle
among the arrows at index zero.
-/

namespace ArwHyper

theorem P1_TreeSelected_holds : P1_TreeSelected := fun lam _ n =>
  Lib_TreeMarginal_map_restr lam n

end ArwHyper
