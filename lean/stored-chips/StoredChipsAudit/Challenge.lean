import StoredChipsAudit.Vocabulary.Statements

/-!
# Particles with bounded storage: the density theorem (statement over Mathlib only)

A site of `ℤ^d` holds a height in `{0, ..., B}`. A particle that arrives at a site of height `h` moves the height to
`k`, drawn from the row `K h` of a fixed irreducible stochastic matrix with `K h k = 0` for `k > h + 1`, and the other
`h + 1 - k` particles jump, each to a uniform nearest neighbour, independently. On a finite set `V` a particle that
leaves `V` is lost. The driven chain adds one particle at a uniform site of `V` and stabilizes `V`.

* `ExistsUniqueStationary R d`: on every nonempty finite set the driven chain has exactly one stationary law.
* `Concentration R d ρ`: under that law on a cube of side `m`, the average height is further than `δ` from `ρ` with
  probability at most `C exp (-c m^d)`.

To read this file one needs `Vocabulary/Statements.lean`, which imports only Mathlib. The proof is the one intentional
`sorry` of the challenge; `Solution.lean` proves the same theorem from the library, and the comparator checks that the
statement and the definitions it depends on are identical. Permitted axioms: `propext`, `Classical.choice`,
`Quot.sound`.
-/

open StoredChips

namespace StoredChipsAudit

/-- **The density theorem.** For every rule with bounded storage and every `d ≥ 1` the driven chain has exactly one
stationary law on every nonempty finite set, and there is a number `ρ` with `K(0,1) / (1 + K(0,1)) ≤ ρ ≤ B` at which the
average height on cubes concentrates. -/
theorem density_theorem :
  ∀ (R : Rule) (d : ℕ) [NeZero d], ExistsUniqueStationary R d ∧
    ∃ ρ : ℝ, (R.K 0 1).toReal / (1 + (R.K 0 1).toReal) ≤ ρ ∧ ρ ≤ R.B ∧ Concentration R d ρ := by
  sorry

end StoredChipsAudit
