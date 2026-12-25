import StoredChipsGroupsAudit.Vocabulary.Statements

/-!
# Groups of `q` chips that jump together (statements over Mathlib only)

A site of `ℤ^d` holds a number of chips. A site with at least `q a` chips topples: it sends `a`
groups of `q` chips, each group to its own uniform nearest neighbour, all chips of a group together.
On a finite set a chip that leaves the set is lost. The driven chain adds one chip at a uniform site
and stabilizes. The cyclic rule of `a` is the usual model, with `a` chips that jump independently.

`Theorem1` says that for every `q ≥ 1`, `a ≥ 2` and `d ≥ 1` the driven chain of the groups has
exactly one stationary law on every nonempty finite set, that this is the law of `q η + ξ` with `η`
stationary for the cyclic rule of `a` and independent uniform remainders `ξ < q`, that the variance
of the number of chips in a set `I` is `q ^ 2` times that of `η` plus `(q ^ 2 - 1) / 12` times the
number of sites of `I`, and that on large cubes the mean number of chips for each site is near
`q ρ + (q - 1) / 2`, with `ρ` the stationary density of the cyclic rule.

`Theorem2` is about intervals of `m` sites of `{1, ..., n}`. A bound `C m ^ (2 β)` for the variance
under the cyclic rule passes to the groups, with the term `(q ^ 2 - 1) m / 12` taken away. This part
has that bound as a hypothesis. For `a = 2` there is such a bound with `β < 1 / 2`, so the second
part has no hypothesis.

To read this file one needs `Vocabulary/Statements.lean`, which imports only Mathlib. The proofs are
the two intentional `sorry`s of the challenge. Permitted axioms: `propext`, `Classical.choice`,
`Quot.sound`.
-/

set_option autoImplicit false

open StoredChips.Groups

namespace StoredChipsGroupsAudit

/-- **Theorem 1.** For every `a ≥ 2` and `d ≥ 1`, with one number `ρ` for all `q ≥ 1`. -/
theorem density :
    Theorem1 := by
  sorry

/-- **Theorem 2.** The line: the transfer for every `a ≥ 2`, and the power saving for `a = 2`. -/
theorem line :
    Theorem2 := by
  sorry

end StoredChipsGroupsAudit
