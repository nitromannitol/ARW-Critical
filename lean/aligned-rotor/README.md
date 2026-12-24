# Constant-distance circularity for aligned rotor aggregation

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/aligned-rotor.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/aligned-rotor.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/aligned-rotor-comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/aligned-rotor-comparator.yml)

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee.

> **AI-generated text, unverified.** *Constant radial error for aligned rotor aggregation on the square lattice.*
> Produced with AI agents run by A. Bou-Rabee. Version of 11 December 2026.
> [In this repository](../../supplementary/rotor-walk/aligned-rotor.pdf).

Particles start one after another at the origin of the square lattice. Each walks by a deterministic rule until it finds
an empty site, and stays there. We prove that after `n` particles the occupied set is a disk of area `n`, up to an error in
the radius that is bounded by one constant for all `n`. Nothing is assumed: no theorem from the literature is taken as a
hypothesis.

## The theorem

**The model.** Every site of `ℤ²` has a rotor, which is an arrow to one of its four neighbors. All rotors point north at
first. A particle that has to move first turns the rotor of its site by 90 degrees clockwise, then follows it to the next
site. So the particles leave each site east, south, west, north, and again in this order. A particle stops as soon as it
stands at an empty site, which is then occupied. The rotors stay as they are between particles.

Let `A` be the set of occupied sites after `n` particles. Let `r = √(n/π)`, the radius of the disk of area `n`, and
let `|x|` be the Euclidean norm.

**Theorem.** There is a constant `C` such that for every `n ≥ 1`,

- each site `x` with `|x| < r − C` has sent out a particle, and so is occupied;
- each occupied site `x` satisfies `|x| < r + C`.

**Whose question it answers.** Jim Propp proposed rotor aggregation and asked why its aggregates are so close to disks.
Levine and Peres proved that the limit shape is a ball in every dimension. Their bounds for the radial error are a
logarithm on the inside and a power of `r` on the outside [LP1], and later a logarithm on both sides [LP2]. In [LP2] they
ask whether the error is bounded. The theorem answers this for all rotors north in the plane. For general rotors the
question is not answered here.

The question is also posed as a problem in the draft of the textbook *Discrete Laplacian Growth: Sandpiles, Rotors, and
DLA* by Ahmed Bou-Rabee, Lionel Levine and Yuval Peres. That book is formalized in
[laplacian-growth-lean](https://github.com/nitromannitol/laplacian-growth-lean).

**Outline of the proof.** Let `D` be the largest radial error for `n` particles.

1. The number of departures from each site, divided by four, is compared with the solution of the obstacle problem for the
   disk. The difference solves a Laplace equation whose right-hand side is the divergence of a bounded field.
2. This field averages out. The average is computed for periodic patterns of rotors. An energy inequality carries it over to
   the aggregate, near the circle at depths larger than `D²`. The inequality uses that the net flows are integers and
   that the last rotors form no cycle.
3. So the difference is close to an affine function on every scale, and the slopes on neighboring scales are close to each
   other. The sum of the changes over all scales is bounded.
4. Suppose `D` were not bounded. Then the aggregates near a point of largest error, rescaled by `D`, would have a limit. The
   limit satisfies an equation in the plane that has only one solution, and this solution has no radial error.

## The main theorems in Lean

The statements are in [`AlignedRotor/Statements.lean`](AlignedRotor/Statements.lean). The theorems have no hypotheses.

| Content | Statement | Theorem | File of the proof |
|---|---|---|---|
| the theorem above; the aggregate exists | `alignedCircularity` | `alignedCircularity_holds` | [`Circularity.lean`](AlignedRotor/Circularity.lean) |
| every released particle stops, and the result is this aggregate | `alignedRelease` | `alignedRelease_holds` | [`Process.lean`](AlignedRotor/Process.lean) |
| from each site the departures go east, south, west, north, and again | `alignedStack_departures` | `alignedStack_departures_holds` | [`Process.lean`](AlignedRotor/Process.lean) |

The first statement reads:

```lean
def alignedCircularity : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, r = Real.sqrt (n / Real.pi) →
    (∃ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v) ∧
    ∀ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v →
      zdBall 2 (r - C) ⊆ {x | 0 < v x} ∧ {x | 0 < v x} ⊆ A ∧ A ⊆ zdBall 2 (r + C)
```

How to read it:

- `Fin 2 → ℤ` is the lattice `ℤ²`, and `zdBall 2 s` is the open Euclidean ball of radius `s` about the origin. It is empty
  for `s ≤ 0`.
- `alignedStack` is the list of departures from each site. It encodes that all rotors point north at first.
- `Pi.single 0 (n : ℤ)` puts `n` particles at the origin and none elsewhere.
- `IsStackAggregate alignedStack (Pi.single 0 n) A v` says that `A` is the final set of occupied sites and `v x` the number
  of departures from `x`. The particles may move in any legal order: a site sends out a particle only while it holds at
  least two.
- The second theorem links this to particles that are released one after another, as in the model above.

The constant `C` does not depend on `n`. For small `n` the inner ball may be empty, but a constant `C` cannot empty it for
large `n`.

## All numbered results

The text has one theorem, without a number. Its other steps are sections and numbered formulas, not lemmas.

| Text | Lean declaration | Content |
|---|---|---|
| Theorem | `alignedCircularity_holds` | the radial error is bounded |
| each walk ends (Section 1) | `alignedRelease_holds` | every released particle stops |

Three starting estimates of the text are also stated in `Statements.lean` and proved in the library.

| Content | Lean declaration | File |
|---|---|---|
| occupied sites have positive density away from the origin | `occupiedDensity_holds` | [`Growth.lean`](AlignedRotor/Growth.lean) |
| the number of departures grows at most quadratically from a site without departures | `quadraticGrowth_holds` | [`Growth.lean`](AlignedRotor/Growth.lean) |
| the potential kernel of the lattice far from the origin, and its differences | `kernelAsymptotics_holds`, `kernelDifferences_holds` | [`KernelValue.lean`](AlignedRotor/KernelValue.lean), [`KernelDifferences.lean`](AlignedRotor/KernelDifferences.lean) |

The two theorems of `Growth.lean` ask that the departure lists are rotor lists in the sense of laplacian-growth-lean. This is
proved in `Process.lean`.

## Corrections

The Lean theorem is that of the text, unchanged. In a few places the Lean proof takes another way.

- The potential near the circle and its stream function are written as one Cauchy transform.
- Local energies come from an energy inequality on the lattice.
- The uniqueness of the limit is proved by an energy estimate with a logarithmic cut-off.

## Scope

- The theorem is about this one initial configuration of rotors, in the plane, with this one order of the directions. It
  says nothing about other rotors, other orders or other dimensions.
- The proof gives no value for `C`.
- Two further statements in `Statements.lean` are definitions only and are not proved in this library. `alignedSettling`
  says where the `j`-th particle settles. `logShape` is a bound for the shape with a logarithmic error.
- No person has verified the text.
- No person has yet compared the Lean statements with the manuscript.

## Checking the proofs

- The library contains no `sorry`, no `axiom`, no `native_decide` and no `unsafe`. A script checks this.
- Every theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. A script prints the axioms and checks
  them.
- [`AlignedRotorAudit/`](AlignedRotorAudit/) states the three main theorems again with nothing but Mathlib, for
  [leanprover/comparator](https://github.com/leanprover/comparator). To check what is claimed, it is enough to read the two
  files in [`Vocabulary/`](AlignedRotorAudit/Vocabulary/) and [`Challenge.lean`](AlignedRotorAudit/Challenge.lean) there.
- The comparator checks that the library proves exactly these statements. The Lean kernel and nanoda, an independent
  implementation of the kernel, check the proofs.
- [CI](../../.github/workflows/aligned-rotor.yml) builds the library and runs the scripts. The
  [comparator workflow](../../.github/workflows/aligned-rotor-comparator.yml) runs the comparator. Both run when this
  folder changes.

## Building

From this folder:

```bash
lake exe cache get                          # prebuilt Mathlib
lake build                                  # the library, with the modules of laplacian-growth-lean that it uses
python3 -I scripts/forbidden.py AlignedRotor   # no sorry, axiom, native_decide or unsafe
python3 -I scripts/check_axioms.py          # every theorem uses only the three standard axioms
```

| Dependency | Version |
|---|---|
| Lean | `v4.32.0` |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | `81a5d257c8e410db227a6665ed08f64fea08e997` |
| [laplacian-growth-lean](https://github.com/nitromannitol/laplacian-growth-lean) | `2a7087564069ca9a6eaf0c741df27dce0758b1f5` |

The potential kernel of the lattice, its asymptotics and a bound for the shape come from laplacian-growth-lean.

## Repository layout

| Path | Content |
|---|---|
| [`AlignedRotor/Statements.lean`](AlignedRotor/Statements.lean) | the model and the statements |
| [`AlignedRotor/Process.lean`](AlignedRotor/Process.lean) | the released particles and the order of the departures |
| [`AlignedRotor/Circularity.lean`](AlignedRotor/Circularity.lean) | the proof of the theorem from its parts |
| [`AlignedRotor/`](AlignedRotor/) | the other files of the proof |
| [`AlignedRotorAudit/`](AlignedRotorAudit/) | the statements over Mathlib alone, for the comparator |
| [`scripts/`](scripts/) | the checks named above |

## How this was built

The proof follows [a text that was generated by AI models](../../supplementary/rotor-walk/aligned-rotor.pdf), which no
person has verified. The Lean code of this library was written with AI assistance, using models from Anthropic (Claude), under
the direction of Ahmed Bou-Rabee. Every proof is checked by the Lean kernel.

## Authors and citation

The author of the Lean code is Ahmed Bou-Rabee. The text has no author; cite it as

> AI-generated text, unverified. Constant radial error for aligned rotor aggregation on the square lattice. Produced with AI
> agents run by A. Bou-Rabee. Version of 11 December 2026. https://github.com/nitromannitol/ARW-Critical

References:

- [LP1] L. Levine and Y. Peres, *Strong spherical asymptotics for rotor-router aggregation and the divisible sandpile*,
  Potential Analysis 30 (2009), 1–27, [arXiv:0704.0688](https://arxiv.org/abs/0704.0688).
- [LP2] L. Levine and Y. Peres, *Laplacian growth, sandpiles and scaling limits*, Bulletin of the American Mathematical
  Society 54 (2017), 355–382, [arXiv:1611.00411](https://arxiv.org/abs/1611.00411).

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
