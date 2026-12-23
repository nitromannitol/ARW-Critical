# A ball limit for a periodic sandpile, and growth matrices on the square lattice, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/periodic-sandpiles-ci.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/periodic-sandpiles-ci.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/periodic-sandpiles-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/periodic-sandpiles-comparator.yml)

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee.

The library holds two independent results about the abelian sandpile. Neither takes a hypothesis or assumes a result
from the literature. Both use only the axioms `propext`, `Classical.choice` and `Quot.sound`. AI-generated, unverified
texts on them are in this repository: [spherical](../../supplementary/abelian-sandpile/spherical.pdf), which treats every dimension `d >= 2` where the Lean result is the case
`d = 4`, and [irrational-square](../../supplementary/abelian-sandpile/irrational-square.pdf). No person has compared the Lean statements with the texts.

## A ball limit for a sandpile on a periodic graph

**The model.** In the abelian sandpile on a graph, a vertex with at least as many chips as its degree topples and sends
one chip along each of its edges. The graph here has vertex set `Z^4` times 1729 vertex types. It is simple, undirected,
locally finite and connected, and `Z^4` acts on it freely by translating the cell coordinate, with finitely many orbits.
Put `N` chips on one vertex of one type (the hub of the cell zero, of degree 1728) and none elsewhere. The odometer
counts how often each vertex topples.

**The question.** Do the sets of toppled vertices, rescaled by `N^(1/4)`, converge as `N` grows, and can the limit be a
Euclidean ball?

**What is proved.** For every `N` there is exactly one odometer. There is a constant `c > 0` such that, for every choice
of a point `o(t)` in `R^4` for each vertex type `t`, the set of points `x + o(t)`, over the toppled vertices `(x, t)`,
divided by `N^(1/4)`, converges in Hausdorff distance to the closed Euclidean ball of radius `c` in `R^4`. These sets
are finite and, for large `N`, not empty. In terms of cells: for every `ε > 0` and all large `N`, every vertex in a cell
`x` with `|x| < (c - ε) N^(1/4)` topples, and every vertex that topples lies in a cell with `|x| < (c + ε) N^(1/4)`.

The theorem also records elementary facts about that ball: its boundary is the level set `|x|² = c²` of an analytic
function with nonzero derivative there, and its complement is path connected and unbounded.

The value of `c` is not computed, and the same `c` serves every choice of the points `o(t)`.

## Growth matrices on the square lattice

**The model.** Call an integer function `u` on `Z²` *capped* if at every site the sum over the four neighbours of
`u(y) - u(x)` is at most zero. A symmetric real matrix `A` is in the set `Γ` if some capped `u` has
`u(x) = x·Ax/2 + o(|x|²)`; the boundary of `Γ` is taken in the space of symmetric matrices. A capped `u` is *physical*
if there is no capped `v <= u` with `v ≠ u` which differs from `u` at finitely many sites only.

**The question.** For a matrix on the boundary of `Γ`, is there a capped function with that growth which is physical?

**What is proved.** Not always.

1. Let `n` be a unit vector whose line `Rn` meets the integer lattice only at zero, let `0 < r < 1`, and let
   `A = -r n  nᵀ`. Then
   - `A` is in `Γ` and on the boundary of `Γ`;
   - for every nonzero integer vector `z`, the vector `Az` has an irrational entry;
   - for every capped `u` with this growth, every site `x₀` and every integer `N >= 1`, some capped `v <= u` differs
     from `u` at finitely many sites only and has `v(x₀) = u(x₀) - N`;
   - hence no capped function with this growth is physical.
2. For every unit vector `n` and every `0 < r < 1`, the matrix `-r n nᵀ` is in `Γ` and on its boundary.
3. For every unit vector `n` and every `0 < r < 1` there is `ε > 0` such that `-r n nᵀ + t n nᵀ` is on the boundary of
   `Γ` for every `t` with `|t| < ε`.
4. For the example `A = -(1/6) (1, √2) (1, √2)ᵀ`: `A` is in `Γ` and on its boundary, `A + t (1, √2) (1, √2)ᵀ` is on the
   boundary for every `|t| < 1/6`, every `Az` with `z` nonzero has an irrational entry, and every capped function with
   growth `A` can be lowered as in item 1.

The library also has items 1 to 3 when the sum over the neighbours in the definition of capped carries positive integer
weights, which may vary from site to site and agree on opposite steps. With unit weights it has, for every integer `c`
and for `n` and `r` as in item 1: with "at most `c`" in place of "at most zero" in the definition of capped, and `A`
equal to `-r n nᵀ` plus `c` in the upper left entry, `A` is in the corresponding set and on its boundary, every `Az`
with `z` nonzero has an irrational entry, and every capped function with growth `A` can be lowered as in item 1.

## The theorems in Lean

| Result | Lean theorem | File | Checked by the comparator |
|---|---|---|---|
| The ball limit | `Sphere.counterexample` | [`Sphere/Counterexample.lean`](Sphere/Counterexample.lean) | yes |
| Item 1 | `Square.unit_family` | [`Square/Family.lean`](Square/Family.lean) | yes, unit weights |
| Item 2 | `Square.all_unit_boundary` | [`Square/Directions.lean`](Square/Directions.lean) | yes, unit weights |
| Item 3 | `Square.segment` | [`Square/Family.lean`](Square/Family.lean) | no |
| Item 4 | `square_lattice_counterexample` | [`Square.lean`](Square.lean) | yes |
| Integer cap `c` | `Square.Cap.any_cap` | [`Square/Cap.lean`](Square/Cap.lean) | no |

To read the statements, start with [`Audit/Vocabulary/Ball.lean`](Audit/Vocabulary/Ball.lean) and
[`Audit/Vocabulary/Growth.lean`](Audit/Vocabulary/Growth.lean), which use only Mathlib. In Lean, `rankOne n r` of the
audit files is the matrix `-r n nᵀ`, written as the triple of its upper triangular entries; in the library files it is
`r n nᵀ`.

## Not covered

- The ball: proved for `d = 4` only, with the source at the hub, for some radius `c > 0`, with no rate of convergence.
  Not in Lean: other dimensions `d`, other source vertices, the value of the radius, and other graphs.
- Growth matrices: nothing for `r` outside `(0, 1)`, and no description of the set `Γ` or of its boundary beyond the
  matrices above. Nothing about limits of sandpiles.
- Weights and the integer cap `c` are in the library but NOT checked by the comparator.

## Checking the proofs

- The library has no `sorry`. The theorems above use only the axioms `propext`, `Classical.choice` and `Quot.sound`;
  [`Audit/Axioms.lean`](Audit/Axioms.lean) prints them.
- [`Audit/`](Audit/README.md) restates the main statements using only Mathlib, in two pairs of files.
  [leanprover/comparator](https://github.com/leanprover/comparator) checks that the library proves these restatements.

## Building

Lean `leanprover/lean4:v4.32.0` and Mathlib `81a5d257c8e4`. From this folder:

```bash
lake exe cache get
lake build
lake env lean Audit/Axioms.lean
```

The comparator run is described in [`Audit/README.md`](Audit/README.md).

## How this was made

The Lean code of this library was written with AI assistance.

## Literature

None of these papers is used as a hypothesis, and the list is not a survey. For each the copy opened and what was read
in it are named; proofs were not checked.

- L. Levine, W. Pegden, C. K. Smart, *The Apollonian structure of integer superharmonic matrices*,
  <https://arxiv.org/abs/1309.3267> (version 4). *Read:* the abstract and Section 1.1. It determines the set of growth
  matrices of integer superharmonic functions on `Z²`. Its normalization has `Δg <= 1`; the two normalizations differ by
  adding the function `x₁(x₁+1)/2`.
- L. Levine, W. Pegden, C. K. Smart, *Apollonian structure in the Abelian sandpile*,
  <https://arxiv.org/abs/1208.4839> (version 2). *Read:* the abstract and the start of the introduction.
- W. Pegden, C. K. Smart, *Convergence of the Abelian sandpile*, <https://arxiv.org/abs/1105.0111> (version 2).
  *Read:* the abstract and Theorem 1.1: the rescaled single-source sandpiles on `Z^d` converge weakly-*.
- A. Fey, L. Levine, Y. Peres, *Growth rates and explosions in sandpiles*, <https://arxiv.org/abs/0901.3805>
  (version 2). *Read:* the abstract: on `Z^d` with constant background at most `2d - 2`, the diameter of the toppled set
  is of order `N^(1/d)`.
- L. Levine, Y. Peres, *Strong spherical asymptotics for rotor-router aggregation and the divisible sandpile*,
  <https://arxiv.org/abs/0704.0688> (version 5). *Read:* the abstract, which includes inner and outer bounds for the
  abelian sandpile on `Z²`.
- A. Fey-den Boer, F. Redig, *Limiting shapes for deterministic centrally seeded growth models*,
  <https://arxiv.org/abs/math/0702450> (version 2). *Read:* the abstract, on limit shapes on `Z^d` with a negative
  background.

The library is built on [Mathlib](https://github.com/leanprover-community/mathlib4).

## Licence

Apache 2.0, see [`LICENSE`](LICENSE).
