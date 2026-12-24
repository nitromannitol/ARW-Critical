import FinalRotorPathsAudit.Vocabulary.Paths

/-!
# The boundary paths of final rotors: the statement, with Mathlib only

One theorem, stated with every definition that it uses; the definitions are in `Vocabulary/`, which uses only Mathlib.
Its proof is the one intentional `sorry` of a challenge. `Solution.lean` proves the same theorem from the library, and the
comparator checks that the statements and all definitions below them are identical.
Permitted axioms: `propext`, `Classical.choice`, `Quot.sound`.

`cardinal` says, for every `n`:
* there is an aggregate of `n` particles, and in every one each exceptional site is joined, inside the exceptional set and
  by steps of length at most `√2`, to a site of the aggregate with a nearest neighbour outside it;
* every site of the aggregate whose four neighbours are occupied has fired;
* from an exceptional site with four occupied neighbours one gets to such a boundary site along the second flow,
  backwards, then across one face, and there either stops on the boundary or follows the first flow, both forwards and
  backwards.
-/

namespace FinalRotorPathsAudit

theorem cardinal : FinalRotors.finalRotorCardinal := by
  sorry

end FinalRotorPathsAudit
