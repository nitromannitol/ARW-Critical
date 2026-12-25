import StoredChipsShapeAudit.Vocabulary.Statements

/-!
# Particles with bounded storage: the shape of the pile (statement over Mathlib only)

A site of `ℤ^d` holds a height in `{0, ..., B}`. A particle that arrives at a site of height `h`
moves the height to `k`, drawn from the row `K h` of a fixed irreducible stochastic matrix with
`K h k = 0` for `k > h + 1`, and the other `h + 1 - k` particles jump, each to a uniform nearest
neighbour, independently. `n` particles are started at the origin and stabilized.

`ShapeTheorem` says that the threshold `rhoc R d` lies in `(0, B]` and is the density of the
stationary laws, and that almost surely the piles of `n` particles have finite range, lie between
balls of radii `(r ± ε) n^(1/d)`, have rescaled jump counts that converge to an explicit profile,
and have heights that converge weakly to `rhoc R d` on the ball of radius `r`, where the ball of
radius `r` has volume `1 / rhoc R d`. The piles of all `n` use the same randomness at the sites.

To read this file one needs `Vocabulary/Statements.lean`, which imports only Mathlib. The proof is
the one intentional `sorry` of the challenge. Permitted axioms: `propext`, `Classical.choice`,
`Quot.sound`.
-/

set_option autoImplicit false

open StoredChips StoredChips.Shape

namespace StoredChipsShapeAudit

/-- **The shape theorem.** For every rule with bounded storage and every `d ≥ 1`. -/
theorem shape :
    ShapeTheorem := by
  sorry

end StoredChipsShapeAudit
