# Boundary paths of the final rotors in aligned rotor aggregation

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/final-rotor-paths.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/final-rotor-paths.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/final-rotor-paths-comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/final-rotor-paths-comparator.yml)

A formalization in Lean 4 with Mathlib. Author of the Lean code: Ahmed Bou-Rabee.

> **AI-generated text, unverified.** *Quarter-turn symmetry of the final rotors in planar rotor aggregation.* Produced
> with AI agents run by A. Bou-Rabee. Version of 20 December 2026. [In this repository](../../supplementary/rotor-walk/symmetry-final-rotors.pdf).

Particles start one after another at the origin of the square lattice, and each is moved by arrows at the sites until it
finds an empty site. All arrows point north at first. After `n` particles the arrows are nearly symmetric under a quarter
turn, and we call a site where the symmetry fails an exception. We prove that for every `n`, from every exception one can
walk through exceptions to the boundary of the occupied set. Nothing is assumed: no theorem from the literature is taken
as a hypothesis.

## The theorem

**The model.** Every site of `ℤ²` has a rotor, which is an arrow to one of its four neighbors. All rotors point north at
first. A particle that has to move first turns the rotor of its site by 90 degrees clockwise, then follows it to the next
site. A particle stops as soon as it stands at an empty site, which is then occupied.

Let `A_n` be the set of occupied sites after `n` particles and `ρ_n(x)` the direction of the rotor of `x`. A site
*has fired* if a particle has moved from it. The *exceptions* are

`X_n = { x ∈ A_n : ρ_n(i x) ≠ i ρ_n(x) }`,

where `x → i x` is the quarter turn `(a, b) → (−b, a)`. The *boundary* consists of the sites of `A_n` with a nearest
neighbor outside `A_n`, and `I_n` is the set of the other sites of `A_n`.

**The two flows.** Both measure how far the departures from `x` and from `i x` differ.

- The *first flow* lives on the edges of the lattice. Turn the departures from `i x` back by a quarter turn and add one
  departure if `i x` is occupied. For each edge, the first flow is the difference between what the two systems of
  departures send across it. Its values are `−1`, `0` and `1`.
- The *second flow* lives on the graph which joins every site to the centers of its four faces. At an exception which has
  fired, one unit leaves the site to the face on the right of its rotor, and enters it from the face on the right of the
  rotor of `i x` turned back by a quarter turn.

**Theorem** (Proposition 14.8 of the text). For every `n ≥ 0`:

1. every site of `I_n` has fired;
2. every exception is joined to the boundary by a path of exceptions, where one step changes each coordinate by at most
   one, so it has length at most `√2`;
3. from every exception `x` in `I_n` such a path is found as follows. Follow the second flow backwards from `x`, through
   exceptions in `I_n`, to a site `y`, which may be `x` itself. The face from which the second flow enters `y` has a corner
   `c` which is an exception. Either `c` lies on the boundary, and the path ends there with one step across the face,
   without any switch. Or `c` lies in `I_n`, and then there is one switch: the first flow leads from `c` to the boundary.
   There is a path which follows it forwards all the way and there is a path which follows it backwards all the way.

The third statement is a little stronger than the sentence of the text, which asks for a path with at most one switch and
does not say that both directions of the first flow reach the boundary.

**The last sentence of Theorem 1.1 of the text** is about paths to the complement of the disk of radius `r − C log r`,
with `r = √(n/π)`, for large `n`. Lean has no theorem for that sentence.

## The main theorems in Lean

The statements are in [`FinalRotorPaths/RowsSwitch.lean`](FinalRotorPaths/RowsSwitch.lean) and
[`FinalRotorPaths/Statements.lean`](FinalRotorPaths/Statements.lean), and the proofs end in
[`FinalRotorPaths/Closed.lean`](FinalRotorPaths/Closed.lean). The theorems have no hypotheses.

| Content | Statement | Theorem |
|---|---|---|
| the three statements above; the aggregate exists | `finalRotorCardinal` | `finalRotorCardinal_holds` |
| the second statement alone | `finalRotorBoundaryPaths` | `finalRotorBoundaryPaths_holds` |

```lean
def finalRotorCardinal : Prop :=
  finalRotorBoundaryPaths ∧
  ∀ (n : ℕ) (A : Set Z2) (u : Z2 → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u →
    (∀ x ∈ inner4 A, 0 < u x) ∧
    ∀ x ∈ inner4 A, x ∈ exceptionalSet A u → FlowsToBoundary A u x
```

```lean
def FlowsToBoundary (A : Set Z2) (u : Z2 → ℕ) (x : Z2) : Prop :=
  ∃ y, Relation.ReflTransGen (SecondBack A u) x y ∧
    ∃ c ∈ exceptionalSet A u, IsCorner (entryFace A u y) c ∧
      (c ∈ nearestBoundary A ∨ (c ∈ inner4 A ∧ FirstFlowToBoundary A u c))
```

How to read them:

- `Z2` is the lattice `ℤ²`.
- `IsStackAggregate alignedStack (Pi.single 0 n) A u` says that `A` is the final set of occupied sites and `u x` the number
  of departures from `x`. The `n` particles start at the origin and may move in any legal order. That the particles released
  one after another give the same aggregate is proved in [`lean/aligned-rotor`](../aligned-rotor/README.md)
  (`alignedRelease_holds`).
- `exceptionalSet A u` is `X_n`, the definition of [`lean/final-rotors`](../final-rotors/README.md).
- `inner4 A` is `I_n`, and `nearestBoundary A` is the boundary.
- `SecondBack A u x y` is one step backwards along the second flow, from `x` to the exception `y` of `I_n`.
- `entryFace A u y` is the face from which the second flow enters `y`.
- `FirstFlowToBoundary A u c` says that the boundary is reached from `c` by a path along the first flow and by a path
  against it.

## Numbered results of the text

| Text | In Lean |
|---|---|
| Proposition 14.8 | `finalRotorCardinal_holds` |
| Proposition 14.1, first sentence: the aggregate is lattice convex | `rowC5`, proved by `rowC5_of` |
| Proposition 14.2, first two sentences: the fired set is lattice convex, and where its rows end (`rowF3` leaves out that the site east of a fired site is occupied) | `rowF4` and `rowF3`, proved by `rowF4_of` and `rowF3_of` |
| Proposition 14.1, the other two sentences | `rowE1` and `rowC1`, proved by `rowE1_of` and `rowC1_of` |

The last sentence of Proposition 14.2 has no Lean theorem. The other results of the text are not part of this folder;
[`lean/final-rotors`](../final-rotors/README.md) has the bound `|X_n| = o(n)`.

**One difference in the proof.** For the connectivity of the sets on which a count exceeds its translate, used in
Proposition 14.1, the text compares the numbers of visits directly. Lean compares the numbers of departures first and
obtains the visits from them.

## Scope

- The problem *Symmetry in Final Rotors* asks for the size of `X_n` and for its structure. These paths are a statement on
  the structure, not an answer to that question.
- Nothing is said about the number of exceptions, the length of the paths or their shape.
- The paths end at the boundary of the occupied set, not at a given circle.
- Nothing on other initial rotors, other orders of the directions or other dimensions.
- No person has verified the text, and no person has yet compared the Lean statements with it.

## Checking the proofs

- The library contains no `sorry`, no `axiom`, no `native_decide` and no `unsafe`. A script checks this.
- Every theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. A script prints the axioms and checks
  them.
- [`FinalRotorPathsAudit/`](FinalRotorPathsAudit/) states the theorem again with nothing but Mathlib, for
  [leanprover/comparator](https://github.com/leanprover/comparator). To check what is claimed, it is enough to read the two
  files in [`Vocabulary/`](FinalRotorPathsAudit/Vocabulary/) and [`Challenge.lean`](FinalRotorPathsAudit/Challenge.lean)
  there.
- The comparator checks that the library proves exactly this statement. The Lean kernel and nanoda, an independent
  implementation of the kernel, check the proof.
- [CI](../../.github/workflows/final-rotor-paths.yml) builds the library and runs the scripts. The
  [comparator workflow](../../.github/workflows/final-rotor-paths-comparator.yml) runs the comparator.

## Building

From this folder:

```bash
lake exe cache get                                  # prebuilt Mathlib
lake build                                          # the library, with the modules of the libraries below it
python3 -I scripts/forbidden.py FinalRotorPaths     # no sorry, axiom, native_decide or unsafe
python3 -I scripts/check_axioms.py                  # every theorem uses only the three standard axioms
```

The library requires [`lean/final-rotors`](../final-rotors/README.md) of this repository, built from its own folder. The
versions of Lean, Mathlib and the other libraries are those listed there.

## Repository layout

| Path | Content |
|---|---|
| [`FinalRotorPaths/Statements.lean`](FinalRotorPaths/Statements.lean) | paths, the boundary and the second statement |
| [`FinalRotorPaths/RowsSwitch.lean`](FinalRotorPaths/RowsSwitch.lean) | the two flows followed, and the theorem |
| [`FinalRotorPaths/RowsPaths.lean`](FinalRotorPaths/RowsPaths.lean), [`RowsCardinal.lean`](FinalRotorPaths/RowsCardinal.lean) | the flows and the intermediate statements |
| [`FinalRotorPaths/Closed.lean`](FinalRotorPaths/Closed.lean) | the two theorems |
| [`FinalRotorPaths/`](FinalRotorPaths/) | the other files of the proof |
| [`FinalRotorPathsAudit/`](FinalRotorPathsAudit/) | the statement over Mathlib alone, for the comparator |
| [`scripts/`](scripts/) | the checks named above |
| [`NOTICE`](NOTICE) | what is taken from other folders |

## How this was built

AI models wrote the text named at the top, and the proof follows it. Names such as `prop:cardinal` in the comments of the
Lean files are labels in the source of that text. AI agents directed by Ahmed Bou-Rabee wrote the Lean statements and
proofs, using models from Anthropic (Claude). The Lean kernel checks every proof in this folder.

## Authors and citation

The author of the Lean code is Ahmed Bou-Rabee. The text has no author; cite it as

> AI-generated text, unverified. Quarter-turn symmetry of the final rotors in planar rotor aggregation. Produced with AI
> agents run by A. Bou-Rabee. Version of 20 December 2026. https://github.com/nitromannitol/ARW-Critical

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
