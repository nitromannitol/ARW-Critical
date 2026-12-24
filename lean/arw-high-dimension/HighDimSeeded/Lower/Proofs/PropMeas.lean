/-
The state of the deferred-arrival exploration after `N` moves is measurable.
-/
import HighDimSeeded.Lower.Cuts.Propag
import HighDimSeeded.Lower.Proofs.Shared.ExploFib

set_option autoImplicit false

namespace ArwHighDim.Seeded.Lower.LowerCut

theorem PropMeasStmt_holds : PropMeasStmt := by
  intro d n H N α B
  have e : {κ | propRun α H κ N ∈ B}
      = ⋃ E ∈ B, {κ | (Exp.step κ H)^[N] (Exp.start α κ.1.1) = E} := by
    ext κ
    simp [propRun]
  rw [e]
  exact .biUnion (Set.to_countable B) fun E _ => measurableSet_exploRun α H N E

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.PropMeasStmt_holds
