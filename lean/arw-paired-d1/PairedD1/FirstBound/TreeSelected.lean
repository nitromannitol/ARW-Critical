/-
Activated random walk in dimension one: on the sites `1, ..., n` the tree law is the law of the two
stacks conditioned on no directed cycle among the arrows at index zero (lines 320-326).
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps
import PairedD1.FirstBound.TreeMarginal

namespace ArwHyper

theorem P1_TreeSelected_holds (𝓜 : Set Model) : P1_TreeSelected 𝓜 := fun lam _ n =>
  Lib_TreeMarginal_map_restr lam n

end ArwHyper
