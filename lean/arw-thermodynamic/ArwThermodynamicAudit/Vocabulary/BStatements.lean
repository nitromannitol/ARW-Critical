/-
The definitions of the module `ArwMonotonicity/BStatements.lean` (library Activated-Random-Walk-Monotonicity, commit
3e9e292e1ab8) that the statement of the challenge uses, restated under their library names. The code is copied from
that module, and the comparator rejects the solution if a definition used by the statement differs.
-/
import ArwThermodynamicAudit.Vocabulary.Absorption

open Filter
open scoped Topology

namespace ArwMonotonicity

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ### Stabilization of a set of sites -/

/-- No site of `W` is active. Sites outside `W` are held. -/
def StableOn (W : Finset V) (η : Conf V) : Prop := ∀ i ∈ W, actives (η i) = 0

instance (W : Finset V) (η : Conf V) : Decidable (StableOn W η) := by
  unfold StableOn; infer_instance

/-- One instruction at some chosen active site of `W`, if there is one. -/
noncomputable def ostep (N : Data V) (W : Finset V) (f : Conf V → ℝ) (η : Conf V) : ℝ :=
  open Classical in
  if h : ∃ i, i ∈ W ∧ 0 < actives (η i) then topple N h.choose f η else f η

/-- `f` on the states which are stable on `W`, zero elsewhere. -/
noncomputable def onStable (W : Finset V) (f : Conf V → ℝ) (η : Conf V) : ℝ :=
  if StableOn W η then f η else 0

/-- Mean of `f` over the final state when the sites of `W` are stabilized from `η`. -/
noncomputable def stab (N : Data V) (W : Finset V) (f : Conf V → ℝ) (η : Conf V) : ℝ :=
  limUnder atTop fun n => (ostep N W)^[n] (onStable W f) η

/-- Probability that at least `k` instructions are used at `x`, stabilizing `U` in between. -/
noncomputable def reachX (N : Data V) (x : V) (U : Finset V) : ℕ → Conf V → ℝ
  | 0 => fun _ => 1
  | k + 1 => stab N U (fun ζ => if 0 < actives (ζ x) then topple N x (reachX N x U k) ζ else 0)

end ArwMonotonicity
