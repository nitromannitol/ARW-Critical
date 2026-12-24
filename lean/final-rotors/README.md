# Symmetry of the final rotors in aligned rotor aggregation

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/final-rotors.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/final-rotors.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/final-rotors-comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/final-rotors-comparator.yml)

A formalization in Lean 4 with Mathlib. Author of the Lean code: Ahmed Bou-Rabee.

> **AI-generated text, unverified.** *Quarter-turn symmetry of the final rotors in planar rotor aggregation.* Produced
> with AI agents run by A. Bou-Rabee. Version of 20 December 2026. [In this repository](../../supplementary/rotor-walk/symmetry-final-rotors.pdf).

Particles start one after another at the origin of the square lattice, and each is moved by arrows at the sites until it
finds an empty site. All arrows point north at first. We prove that after `n` particles the arrows are symmetric under a
quarter turn of the plane, except at `o(n)` of the `n` occupied sites. Nothing is assumed: no theorem from the literature
is taken as a hypothesis.

## The theorem

**The model.** Every site of `ℤ²` has a rotor, which is an arrow to one of its four neighbors. All rotors point north at
first. A particle that has to move first turns the rotor of its site by 90 degrees clockwise, then follows it to the next
site. A particle stops as soon as it stands at an empty site, which is then occupied. The rotors stay as they are between
particles.

Let `A_n` be the set of occupied sites after `n` particles, and `ρ_n(x)` the direction in which the rotor of `x` then
points. A site from which no particle has moved still points north. Identify `ℤ²` with the Gaussian integers, so that
`x → i x` is the quarter turn `(a, b) → (−b, a)`, and a direction with a unit vector.

**The question.** The initial rotors are not symmetric under quarter turns, yet the final ones look very nearly so. Let

`X_n = { x ∈ A_n : ρ_n(i x) ≠ i ρ_n(x) }`

be the set of occupied sites where the symmetry fails. The open problem *Symmetry in Final Rotors* asks for a proof that
`X_n` has size `o(n)`, and asks what the structure of this set is. It is posed in the draft of the book *Discrete Laplacian
Growth: Sandpiles, Rotors, and DLA* by Ahmed Bou-Rabee, Lionel Levine and Yuval Peres.

**Theorem.** For every `n ≥ 0` the set `X_n` is finite, and for every `ε > 0` there is an `N` such that
`|X_n| ≤ ε n` for every `n ≥ N`.

So `|X_n| = o(n)`: outside a vanishing share of the `n` occupied sites, the rotor at `i x` is the rotor at `x` turned a
quarter turn counterclockwise. This answers the first question of the problem. The second is not treated here.

**Outline of the proof.**

1. The numbers of departures are compared with a second system of departures, obtained by a quarter turn. The two differ by
   a bounded amount.
2. On a square away from the origin and from the boundary of `A_n`, subtracting a quadratic function turns both into
   systems with the same linear part modulo one.
3. For most squares both systems are close to periodic ones. Two different costs measure the distance, one for the net
   numbers of crossings of the edges and one for the last direction used at each site. Both are small on average.
4. Curves that wind around a period make the crossings of both systems equal to the periodic ones on a whole square.
   Curves of a second, smaller period then make the two systems agree in their rotors along a grid.
5. The last departures contain no cycle, so agreement on a grid of such curves gives agreement inside it.

## The main theorems in Lean

The statements are in [`FinalRotors/Statements.lean`](FinalRotors/Statements.lean), and the proofs end in
[`FinalRotors/Closed.lean`](FinalRotors/Closed.lean). The theorems have no hypotheses.

| Content | Statement | Theorem |
|---|---|---|
| the theorem above; the aggregate exists | `finalRotorDensity` | `finalRotorDensity_holds` |
| the limit for the particles released one after another | `finalRotorDensityProcess` | `finalRotorDensityProcess_holds` |

The first statement and the set `X_n` read:

```lean
def finalRotorDensity : Prop :=
  (∀ n : ℕ, ∃ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ),
      IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v) ∧
  ∀ (A : ℕ → Set (Fin 2 → ℤ)) (v : ℕ → (Fin 2 → ℤ) → ℕ),
    (∀ n : ℕ, IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) (A n) (v n)) →
      (∀ n : ℕ, (exceptionalSet (A n) (v n)).Finite) ∧
      Tendsto (fun n : ℕ => ((exceptionalSet (A n) (v n)).ncard : ℝ) / n) atTop (𝓝 0)
```

```lean
def exceptionalSet (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ) : Set (Fin 2 → ℤ) :=
  {x | x ∈ A ∧ finalRotor v (mulI x) ≠ mulI (finalRotor v x)}
```

How to read them:

- `Fin 2 → ℤ` is the lattice `ℤ²`, and `mulI` is the quarter turn `x → i x`.
- `alignedStack` is the list of departures from each site. It encodes that all rotors point north at first.
- `IsStackAggregate alignedStack (Pi.single 0 n) A v` says that `A` is the final set of occupied sites and `v x` the number
  of departures from `x`. The `n` particles start at the origin and may move in any legal order.
- `finalRotor v x` is `ρ_n(x)`: the direction of the last departure from `x`, and north if there was none.
- `exceptionalSet A v` is `X_n`, and `ncard` is its number of elements.
- The second statement is about the particles released one after another. It states the limit only. That its sets are finite
  follows from the first theorem, since every released particle stops and the result is the same aggregate. This is proved
  in [`lean/aligned-rotor`](../aligned-rotor/README.md).

## All numbered results

Of Theorem 1.1 of the text, Lean proves the upper bound `|X_n| = o(n)`.

| Theorem 1.1 of the text | In Lean |
|---|---|
| `\|X_n\| = o(n)` | `finalRotorDensity_holds` |
| the lower bound `(2 + √2 − o(1)) r ≤ \|X_n\|`, with `r = √(n/π)` | not formalized |
| the bound (1.1) of order `n^(1−ω₀)` for a neighborhood of `X_n` | not formalized |
| the paths within `X_n` toward the boundary | in [`lean/final-rotor-paths`](../final-rotor-paths/README.md), to the boundary of `A_n` (Proposition 14.8); the sentence with the disk of radius `r − C log r` is not formalized |

The proof of `o(n)` uses these numbered results of the text. In Lean each has the form that the proof needs, which is not
always the full statement of the text.

| Text | Lean declaration | Content |
|---|---|---|
| Lemma 3.1 | `lemCenter_closed` | the choice of the center on a square |
| Proposition 4.1 | `torusCovariant_closed` | the periodic comparison fields |
| Lemma 4.2 | `crossCount_closed`, `alternateLines_closed` | how the changes of the two comparison fields cross: once per period for the same coordinate, not at all for different ones, where their lines alternate |
| Lemma 5.1 | `goodPeriods_closed` | good periods exist for most slopes; only the pair of periods used here |
| Lemma 5.2 | `lemHeat_closed` | sup bounds for the two parts of a periodic field |
| Proposition 5.3 | `uniformBounds_closed` | uniform bounds for the comparison fields |
| Lemma 6.1 | `lemVertex_holds` | the comparison of two rotors at one site |
| Proposition 6.2 | `midpointExists_closed` | the periodic rotor fields |
| Lemma 7.1 | `trialExists_closed` | the trial potentials |
| Lemma 8.1 | `costAverage_closed` | averages of the costs |
| Lemma 8.2 | `cost1_closed` | the estimate for the crossings of the edges |
| Lemma 9.1 | `diskCount_holds` | the count in a disk |
| Corollary 9.2 | `corBad_closed` | few sites are bad |
| Lemma 10.1 | `halfError_closed` | the errors in the comparison of the rotors |
| Lemma 10.2 | `cost2_closed` | the estimate for the last directions |
| Lemma 13.1 | `windowBound_of`, used within `finalRotorDensity_holds` | equal rotors on most windows |

Proposition 11.1, Lemma 11.2, Section 12 and Sections 14 to 19 of the text are not needed for `o(n)` and are not part of
this folder. The same holds for the iteration at the end of Section 13. Proposition 14.8 and what it uses are in
[`lean/final-rotor-paths`](../final-rotor-paths/README.md).

## Corrections

- Lemma 13.1 of the text asks that a square lies in the "comparison region", which the text does not define. In Lean the
  condition is explicit. No site `x` of the square is the origin, both `x` and `i x` have sent out a particle, and the site
  `i (x − 1)` is occupied. The last departures of both systems have no cycle in the square.
- The dual half of Proposition 4.1 is not proved a second time. It follows from the first half by a change of variables.

## Scope

- No rate: nothing is said about how fast `|X_n| / n` tends to zero.
- No lower bound for `|X_n|`.
- Nothing in this folder on the structure of `X_n`, the second question of the problem. The paths in `X_n` to the boundary
  are in [`lean/final-rotor-paths`](../final-rotor-paths/README.md).
- Nothing on other initial rotors, other orders of the directions or other dimensions.
- The four checks of the definitions at the end of `FinalRotors/Statements.lean` (`finalRotorCheck`, `mulICheck`,
  `aggregateCard`, `originExceptional`) are stated for the reader and are not proved in this library.
- No person has verified the text. It uses two earlier project notes, *Bounded fluctuations for aligned rotor aggregation*
  and *Aligned rotor aggregation: exact cycle removal and the remaining gap*, which name no author and are not in this
  repository.
- No person has yet compared the Lean statements with the text.

## Checking the proofs

- The library contains no `sorry`, no `axiom`, no `native_decide` and no `unsafe`. A script checks this.
- Every theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. A script prints the axioms and checks
  them.
- [`FinalRotorsAudit/`](FinalRotorsAudit/) states the two theorems again with nothing but Mathlib, for
  [leanprover/comparator](https://github.com/leanprover/comparator). It adds the fact that every released particle stops. To
  check what is claimed, it is enough to read the three files in [`Vocabulary/`](FinalRotorsAudit/Vocabulary/) and
  [`Challenge.lean`](FinalRotorsAudit/Challenge.lean) there.
- The comparator checks that the library proves exactly these statements. The Lean kernel and nanoda, an independent
  implementation of the kernel, check the proofs.
- [CI](../../.github/workflows/final-rotors.yml) builds the library and runs the scripts. The
  [comparator workflow](../../.github/workflows/final-rotors-comparator.yml) runs the comparator. Both run when this
  folder changes.

## Building

From this folder:

```bash
lake exe cache get                          # prebuilt Mathlib
lake build                                  # the library, with the modules of the libraries below it
python3 -I scripts/forbidden.py FinalRotors    # no sorry, axiom, native_decide or unsafe
python3 -I scripts/check_axioms.py          # every theorem uses only the three standard axioms
```

| Dependency | Version | What it gives |
|---|---|---|
| Lean | `v4.32.0` | |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | `81a5d257c8e410db227a6665ed08f64fea08e997` | |
| [laplacian-growth-lean](https://github.com/nitromannitol/laplacian-growth-lean) | `2a7087564069ca9a6eaf0c741df27dce0758b1f5` | after the book: the lattice, the rotor walk and the potential kernel |
| [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) | `99cfc20cb60d38c947523641e991a84350e77309` | see below |
| [Aligned-Rotor-Aggregation](https://github.com/nitromannitol/Aligned-Rotor-Aggregation) | `141e4301927bbc7fc7ad9ca5218a5e8bd3dc9987` | the aggregate is a disk up to a bounded error |

Aligned-Rotor-Aggregation is the library of [`lean/aligned-rotor`](../aligned-rotor/README.md). Lattice-Probability names its
own sources, among them [`anthropics/formal-math`](https://github.com/anthropics/formal-math),
[`rotor-23`](https://github.com/nitromannitol/rotor-23),
[`Parking-Sharpness`](https://github.com/nitromannitol/Parking-Sharpness) and Leonardo Bonanno's
[`lean-formalizations`](https://github.com/leobon12/lean-formalizations).

## Repository layout

| Path | Content |
|---|---|
| [`FinalRotors/Statements.lean`](FinalRotors/Statements.lean) | the final rotors, the set `X_n` and the statements |
| [`FinalRotors/Interfaces.lean`](FinalRotors/Interfaces.lean) | the intermediate statements that join the parts of the proof |
| [`FinalRotors/Closed.lean`](FinalRotors/Closed.lean) | the two theorems, and most results of the table above |
| [`FinalRotors/`](FinalRotors/) | the other files of the proof |
| [`FinalRotorsAudit/`](FinalRotorsAudit/) | the statements over Mathlib alone, for the comparator |
| [`scripts/`](scripts/) | the checks named above |

## How this was built

AI models wrote the text named at the top, and the proof follows it. Where a comment in the Lean files says 'the text', it
means this text. AI agents directed by Ahmed Bou-Rabee wrote the Lean statements and proofs, using models from Anthropic
(Claude). The Lean kernel checks every proof in this folder.

## Authors and citation

The author of the Lean code is Ahmed Bou-Rabee. The text has no author; cite it as

> AI-generated text, unverified. Quarter-turn symmetry of the final rotors in planar rotor aggregation. Produced with AI
> agents run by A. Bou-Rabee. Version of 20 December 2026. https://github.com/nitromannitol/ARW-Critical

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
