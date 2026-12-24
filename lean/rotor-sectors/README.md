# Four sectors of first entries in aligned rotor aggregation

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/rotor-sectors.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/rotor-sectors.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/rotor-sectors-comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/rotor-sectors-comparator.yml)

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee.

> **AI-generated text, unverified.** *First-entry sectors in aligned rotor-router aggregation, with a rate.* Produced with
> AI agents run by A. Bou-Rabee. Version of 20 December 2026.
> [In this repository](../../supplementary/rotor-walk/first-entry.pdf).

Particles start one after another at the origin of the square lattice. Each walks by a deterministic rule until it finds
an empty site, and stays there. We prove that the direction of the step that first enters a site far from the origin is
decided by the angle of the site: four sectors of the plane belong to the four directions. We also bound the angular error,
and find the limiting share of each direction. Nothing is assumed: no theorem from the literature is taken as a hypothesis.

## The theorem

**The model.** Every site of `ℤ²` has a rotor, which is an arrow to one of its four neighbors. All rotors point north at
first. A particle that has to move first turns the rotor of its site by 90 degrees clockwise, then follows it to the next
site. A particle stops as soon as it stands at an empty site, which is then occupied. The rotors stay as they are between
particles. The first particle stays at the origin.

Every other site `z` is entered for the first time by a step east, north, west or south. That step is the last step of the
particle that occupies `z`. From which direction is a site far from the origin first entered?

Let `|z|` be the Euclidean norm of `z`, and `θ` its angle in `(−π, π]`, measured from the east.

**The four sectors.** For every `ε > 0` there is an `R` such that for every site `z` with `|z| ≥ R`, the step that first
enters `z` goes

- east, if `|θ| < π/2 − ε`;
- north, if `π/2 + ε < θ < 3π/4 − ε`;
- west, if `|θ| > 3π/4 + ε`;
- south, if `−3π/4 + ε < θ < −π/2 − ε`.

So the plane is divided into a half plane for east, a quarter plane for west, and two sectors of 45 degrees for north and
south. This was a conjecture of Ahmed Bou-Rabee.

**The angular error.** There are constants `C` and `R` with the following property. Let `|z| ≥ R`, and let `z` lie in one of
the four open sectors, which are the list above with `ε = 0`. If `z` is first entered by a step in another direction, then the
distance from `θ` to the nearest of the four angles `±π/2`, `±3π/4` is at most `C √(log |z| / |z|)`.

**The proportions.** After `n` particles there are `n − 1` occupied sites other than the origin. As `n` tends to infinity, the
shares of them that were first entered by a step east, north, west and south tend to `1/2`, `1/8`, `1/4` and `1/8`.

**Outline of the proof.**

1. The aggregate of `n` particles is a disk of radius `√(n/π)` up to a bounded error. This is the theorem of
   [`lean/aligned-rotor`](../aligned-rotor/README.md), on which this library is built.
2. Take a fixed displacement, a large aggregate, and a site in the outer half of the disk at which the displacement points
   outward by at least a fixed angle. Such a site is visited at most as often as the site one displacement further in. If
   this failed for arbitrarily large aggregates, it would fail at many sites, which together stretch far along the boundary.
   By conservation of particles there is then a second path, along last departures. On it a violation, for any of many
   displacements, is passed on to the end of the path.
3. Numbers of visits repeat on this second path. This lets the displacement of the violation grow, until the numbers of
   visits at that depth are too large for the violation to hold.
4. A site that has just been occupied has been visited once. If its first entry came from a wrong side, step 2 would give
   further sites with a single visit, one after another toward the inside. They would reach a depth where every site has
   more visits.
   In the south sector the contradiction is immediate.
5. For the angular error, step 2 gets a rate. A violation too far along the displacement would give a connected set of
   violations that crosses a slab. Around it runs a closed walk on the dual lattice. On the stretches of this walk in the
   middle of the slab, a function built from the flow of particles never decreases. Its size forces it to decrease on one
   of them. Step 4 is then used over about `√(r log r)` repetitions, where `r` is the radius of the disk.
6. For the proportions, count the lattice points of a slightly smaller disk that are away from the rays and from the origin.
   They are first entered in the direction of their sector. This bounds every share from below, and in the limit the four
   lower bounds add up to one.

## The main theorems in Lean

The statements are in [`FourSectors/Statements.lean`](FourSectors/Statements.lean). The theorems have no hypotheses.

| Content | Statement | Theorem | File of the proof |
|---|---|---|---|
| the four sectors | `Theorem1` | `theorem1_holds` | [`Main.lean`](FourSectors/Main.lean) |
| each site other than the origin has exactly one direction of first entry | `FirstEntryUnique` | `firstEntryUnique_holds` | [`Main.lean`](FourSectors/Main.lean) |
| the angular error | `RateTheorem` | `rateTheorem_holds` | [`Final.lean`](FourSectors/Final.lean) |
| the proportions | `LimitingProportions` | `limitingProportions_holds` | [`Final.lean`](FourSectors/Final.lean) |

`firstEntry_results` in `Final.lean` has the four statements together. The first and the third read:

```lean
def Theorem1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ z : Z2, R ≤ zdNorm z → ∀ σ : Fin 4, InSector ε (angle z) σ → FirstEntry z σ
```

```lean
def RateTheorem : Prop :=
  ∃ C R : ℝ, ∀ z : Z2, R ≤ zdNorm z → ∀ σ : Fin 4, InSector 0 (angle z) σ → ¬ FirstEntry z σ →
    beta (angle z) ≤ C * Real.sqrt (Real.log (zdNorm z) / zdNorm z)
```

How to read them:

- `Z2` is the lattice `ℤ²`, `zdNorm` the Euclidean norm, and `angle z` the angle `θ` in `(−π, π]`.
- The directions `0, 1, 2, 3` are east, north, west, south.
- `FirstEntry z d` says that some particle after the first one stops at `z`, and that its last step went in direction `d`.
- `InSector ε θ σ` is the condition on `θ` in the list above for the direction `σ`.
- `beta θ` is the distance from `θ` to the nearest of the four angles `±π/2`, `±3π/4`.
- In `LimitingProportions` the number of sites is divided by `n − 1`.

## All numbered results

| Text | Lean declaration | Content |
|---|---|---|
| Theorem 1 | `theorem1_holds` | the four sectors |
| Proposition 2 | `DirectionAll`, proved within `theorem1_holds` | for a fixed displacement, visits do not increase outward |
| Lemma 3 | `gradient_of`, used within `theorem1_holds` | the departures are close to the radial profile |
| Lemma 4 | `cutLemma_holds` | a cut inequality for violations, and their connection to the origin |
| Theorem 5 | `rateTheorem_holds` | the angular error |
| Lemma 6 | `directionRate_holds` | Proposition 2 with a rate |
| limiting proportions (Section 4) | `limitingProportions_holds` | the shares `1/2`, `1/8`, `1/4`, `1/8` |

Theorem 5 and Lemma 6 also need Lemma 3 with a smaller error. This is `fineGradient_holds`. Two inputs of the text have
their own counterparts.

| Input of the text | Lean declaration | Content |
|---|---|---|
| shape bound (1) | `ShapeLog_holds` | the aggregate is a disk up to an error `C log r` |
| planar kernel | `kernelDiff_holds` | bounds for the differences of the potential kernel |

## Corrections

The Lean theorems are those of the text, unchanged. The text derives the shape bound (1) directly. In Lean it is a consequence
of the stronger theorem of [`lean/aligned-rotor`](../aligned-rotor/README.md), where the error is bounded.

## Scope

- The results are about this one initial configuration of rotors, in the plane, with this one order of the directions.
- The constants are not explicit: the proofs give no values for `C` and `R`.
- The bound on the angular error is not claimed to be optimal.
- No rate is stated or proved for the proportions.
- No person has verified the text.
- No person has yet compared the Lean statements with the manuscript.

## Checking the proofs

- The library contains no `sorry`, no `axiom`, no `native_decide` and no `unsafe`. A script checks this.
- Every theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. A script prints the axioms and checks
  them.
- [`FourSectorsAudit/`](FourSectorsAudit/) states the four theorems again with nothing but Mathlib, for
  [leanprover/comparator](https://github.com/leanprover/comparator). It adds the fact that every released particle stops, so
  that the first entries are about a process that exists. To check what is claimed, it is enough to read the two files in
  [`Vocabulary/`](FourSectorsAudit/Vocabulary/) and [`Challenge.lean`](FourSectorsAudit/Challenge.lean) there.
- The comparator checks that the library proves exactly these statements. The Lean kernel and nanoda, an independent
  implementation of the kernel, check the proofs.
- [CI](../../.github/workflows/rotor-sectors.yml) builds the library and runs the scripts. The
  [comparator workflow](../../.github/workflows/rotor-sectors-comparator.yml) runs the comparator. Both run when this
  folder changes.

## Building

From this folder:

```bash
lake exe cache get                          # prebuilt Mathlib
lake build                                  # the library, with the modules of the two libraries below it
python3 -I scripts/forbidden.py FourSectors    # no sorry, axiom, native_decide or unsafe
python3 -I scripts/check_axioms.py          # every theorem uses only the three standard axioms
```

| Dependency | Version |
|---|---|
| Lean | `v4.32.0` |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | `81a5d257c8e410db227a6665ed08f64fea08e997` |
| [laplacian-growth-lean](https://github.com/nitromannitol/laplacian-growth-lean) | `2a7087564069ca9a6eaf0c741df27dce0758b1f5` |
| [Aligned-Rotor-Aggregation](https://github.com/nitromannitol/Aligned-Rotor-Aggregation) | `141e4301927bbc7fc7ad9ca5218a5e8bd3dc9987` |

Aligned-Rotor-Aggregation is the library of [`lean/aligned-rotor`](../aligned-rotor/README.md).

## Repository layout

| Path | Content |
|---|---|
| [`FourSectors/Statements.lean`](FourSectors/Statements.lean) | the four statements and the intermediate ones |
| [`FourSectors/StatementsRate.lean`](FourSectors/StatementsRate.lean) | the intermediate statements for the angular error |
| [`FourSectors/Main.lean`](FourSectors/Main.lean) | the four sectors |
| [`FourSectors/Final.lean`](FourSectors/Final.lean) | the angular error, the proportions, and all four results together |
| [`FourSectors/`](FourSectors/) | the other files of the proof |
| [`FourSectorsAudit/`](FourSectorsAudit/) | the statements over Mathlib alone, for the comparator |
| [`scripts/`](scripts/) | the checks named above |

## How this was built

The proofs of the four results, that of the angular error included, follow [a text that was generated by AI
models](../../supplementary/rotor-walk/first-entry.pdf), which no person has verified. The Lean code of this library was
written with AI assistance, using models from Anthropic (Claude), under the direction of Ahmed Bou-Rabee. Every proof is
checked by the Lean kernel.

## Authors and citation

The author of the Lean code is Ahmed Bou-Rabee. The text has no author; cite it as

> AI-generated text, unverified. First-entry sectors in aligned rotor-router aggregation, with a rate. Produced with AI agents
> run by A. Bou-Rabee. Version of 20 December 2026. https://github.com/nitromannitol/ARW-Critical

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
