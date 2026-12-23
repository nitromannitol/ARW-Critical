# Symmetry of the final rotors in aligned rotor aggregation

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/final-rotors.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/final-rotors.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/final-rotors-comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/final-rotors-comparator.yml)

A formalization in Lean 4 with Mathlib. Author of the Lean code: Ahmed Bou-Rabee.

> **AI-generated text, unverified.** *Quarter-turn symmetry of the final rotors in planar rotor aggregation.* Produced
> with AI agents run by A. Bou-Rabee. Version of 20 December 2026. [In this repository](../../supplementary/rotor-walk/symmetry-final-rotors.pdf).

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder. The text uses two earlier project notes,
*Bounded fluctuations for aligned rotor aggregation* and *Aligned rotor aggregation: exact cycle removal and the
remaining gap*, which are not posted and name no author.

## The model

Release `n` particles one after another at the origin of the square lattice `ℤ²`. Every site has a rotor, and all rotors
point north at first. To move, a particle rotates the rotor of its site by 90 degrees, north to east to south to west, and
follows it to the next site. It stops as soon as it stands at an empty site, which is then occupied. The rotors stay as
they are between particles.

Let `A_n` be the set of occupied sites after the `n` particles, and `ρ_n(x)` the direction in which the rotor of `x` then
points; a site from which no particle has moved still points north. Identify `ℤ²` with the Gaussian integers, so that
`x → i x` is the quarter turn `(a, b) → (−b, a)`, and a direction with a unit vector.

## The question

The first rotors are not symmetric under quarter turns, yet the final ones look very nearly so. Let

`X_n = { x ∈ A_n : ρ_n(i x) ≠ i ρ_n(x) }`

be the set of occupied sites where the symmetry fails. The open problem *Symmetry in Final Rotors*, in the draft of the book
*Discrete Laplacian Growth: Sandpiles, Rotors, and DLA* by Ahmed Bou-Rabee, Lionel Levine and Yuval Peres, asks for a proof
that `X_n` has size `o(n)`, and asks what the structure of this set is.

## The answer to the first question

**Theorem.** For every `n ≥ 0` the set `X_n` is finite, and for every `ε > 0` there is an `N` such that
`|X_n| ≤ ε n` for every `n ≥ N`.

So `|X_n| = o(n)`: outside a vanishing share of the `n` occupied sites, the rotor at `i x` is the rotor at `x` turned a
quarter turn counterclockwise.

## What is proved

The statements are in [`FinalRotors/Statements.lean`](FinalRotors/Statements.lean). The theorems have no hypotheses and use
only the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Statement | Theorem | Content |
|---|---|---|
| `finalRotorDensity` | `finalRotorDensity_holds` | the theorem above; the aggregate exists |
| `finalRotorDensityProcess` | `finalRotorDensityProcess_holds` | the limit for the particles released one after another |

In Lean, `IsStackAggregate alignedStack (Pi.single 0 n) A v` says that `A` is the final set of occupied sites and `v x`
the number of departures from `x`, for `n` particles that start at the origin and move in any legal order.
`exceptionalSet A v` is `X_n`.

**Not covered.**

- No rate: nothing is said about how fast `|X_n| / n` tends to zero.
- No lower bound for `|X_n|`.
- Nothing on the structure of `X_n`, the second question of the problem.
- Nothing on other initial rotors, other orders of the directions or other dimensions.
- The four checks of the definitions at the end of `FinalRotors/Statements.lean` (`finalRotorCheck`, `mulICheck`,
  `aggregateCard`, `originExceptional`) are stated for the reader and are not proved in this library.

## About the proof

1. The numbers of departures are compared with a second system of departures, obtained by a quarter turn. The two differ by
   a bounded amount.
2. On a square away from the origin and from the boundary of `A_n`, subtracting a quadratic function turns both into
   systems with the same linear part modulo one.
3. For most squares both systems are close to periodic ones. Two different costs measure the distance, one for the net
   numbers of crossings of the edges and one for the last direction used at each site, and both are small on average.
4. Curves that wind around a period make the crossings of both systems equal to the periodic ones on a whole square.
   Curves of a second, smaller period then make the two systems agree in their rotors along a grid.
5. The last departures contain no cycle, so agreement on a grid of such curves gives agreement inside it.

No theorem from the literature is assumed.

## What it is built on

- [Aligned-Rotor-Aggregation](../aligned-rotor/README.md): the aggregate is a disk up to a bounded error.
- [laplacian-growth-lean](https://github.com/nitromannitol/laplacian-growth-lean), after the book: the lattice, the rotor
  walk and the potential kernel.
- [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability), which names its own sources, among them
  [`anthropics/formal-math`](https://github.com/anthropics/formal-math),
  [`rotor-23`](https://github.com/nitromannitol/rotor-23),
  [`Parking-Sharpness`](https://github.com/nitromannitol/Parking-Sharpness) and Leonardo Bonanno's
  [`lean-formalizations`](https://github.com/leobon12/lean-formalizations).
- [Mathlib](https://github.com/leanprover-community/mathlib4).

## Checking the proofs

From this folder:

```bash
lake exe cache get                          # prebuilt Mathlib
lake build                                  # the library, with the modules of the libraries below it
python3 -I scripts/forbidden.py FinalRotors    # no sorry, axiom, native_decide or unsafe
python3 -I scripts/check_axioms.py          # every theorem uses only the three standard axioms
```

[`FinalRotorsAudit/`](FinalRotorsAudit/) states the two theorems again with nothing but Mathlib, together with the fact
that every released particle stops, for [leanprover/comparator](https://github.com/leanprover/comparator). To check what is
claimed, it is enough to read the three files in `Vocabulary/` and `Challenge.lean` there.

Versions: Lean `v4.32.0`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`, laplacian-growth-lean
`2a7087564069ca9a6eaf0c741df27dce0758b1f5`, Lattice-Probability `99cfc20cb60d38c947523641e991a84350e77309`,
Aligned-Rotor-Aggregation `141e4301927bbc7fc7ad9ca5218a5e8bd3dc9987`.

## How this was made

The proof follows the text named at the top. Where a comment in the Lean files says 'the text', it means this text.
The Lean code of this library was written with AI assistance, using models from Anthropic (Claude).
No person has yet compared the Lean statements with the text.

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
