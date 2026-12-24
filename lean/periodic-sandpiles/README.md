# A ball limit for a periodic sandpile, and growth matrices on the square lattice, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/periodic-sandpiles-ci.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/periodic-sandpiles-ci.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/periodic-sandpiles-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/periodic-sandpiles-comparator.yml)

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee. It treats results of these two texts:

> **AI-generated texts, unverified.** *A spherical sandpile on an undirected periodic graph*
> ([PDF](../../supplementary/abelian-sandpile/spherical.pdf)) and *Boundary growth without physical recurrence on the
> square lattice* ([PDF](../../supplementary/abelian-sandpile/irrational-square.pdf)). Produced with AI agents run by
> A. Bou-Rabee. Versions of 12 December 2026.

In the *abelian sandpile* on a graph, a vertex with at least as many chips as its degree topples: it sends one chip along
each of its edges. The library holds two independent results about this model.

- **A round sandpile.** Put `N` chips on one vertex of a graph and topple until every vertex is stable. Can the set of
  toppled vertices, rescaled, converge to a Euclidean ball? Lean proves this for one explicit graph, which repeats
  periodically in the four directions of `ℤ⁴`.
- **Growth without a physical representative.** Consider integer functions on `ℤ²` whose Laplacian is at most zero at
  every site, and the set of quadratic growths they can have. Is every growth on the boundary of this set attained by a
  function that cannot be lowered at finitely many sites only? Lean proves that it is not.

Neither result takes a hypothesis or assumes anything from the literature.

## The theorems

### A ball limit for a sandpile on a periodic graph

**The graph.** Its vertex set is `ℤ⁴` times a set of 1729 vertex types; a point of `ℤ⁴` is called a *cell*. The graph is
simple, undirected, locally finite and connected. The group `ℤ⁴` acts on it freely by translating the cell, with finitely
many orbits.

**The sandpile.** Put `N` chips on one vertex of one type, the *hub* of the cell zero, which has degree 1728. Put none
elsewhere. The *odometer* counts how often each vertex topples.

**Theorem.** For every `N` there is exactly one odometer. There is a constant `c > 0` with the following two properties.

1. For every `ε > 0` and all large `N`, every vertex in a cell `x` with `|x| < (c − ε) N^(1/4)` topples, and every vertex
   that topples lies in a cell with `|x| < (c + ε) N^(1/4)`.
2. Choose any point `o(t)` in `ℝ⁴` for each vertex type `t`. Take the points `x + o(t)` over the toppled vertices
   `(x, t)`, divided by `N^(1/4)`. These sets are finite and, for large `N`, not empty. They converge in Hausdorff
   distance to the closed Euclidean ball of radius `c` in `ℝ⁴`.

The same `c` serves every choice of the points `o(t)`; its value is not computed.

The theorem also records elementary facts about that ball. Its boundary is the level set `|x|² = c²` of an analytic
function with nonzero derivative there. Its complement is path connected and unbounded.

### Growth matrices on the square lattice

**Capped functions.** An integer function `u` on `ℤ²` is *capped* if at every site `x` the sum over the four neighbours
`y` of `u(y) − u(x)` is at most zero.

**Growth.** A symmetric real matrix `A` is the growth of `u` if `u(x) = x·Ax/2 + o(|x|²)`. The set `Γ` consists of the
matrices that are the growth of some capped `u`. Its boundary is taken in the space of symmetric matrices.

**Physical functions.** A capped `u` is *physical* if there is no capped `v ≤ u` with `v ≠ u` which differs from `u` at
finitely many sites only.

**The question.** For a matrix on the boundary of `Γ`, is there a capped function with that growth which is physical? The
answer is: not always.

**Theorem.** Let `n` be a unit vector whose line `ℝn` meets the integer lattice only at zero, let `0 < r < 1`, and let
`A = −r n nᵀ`. Then:

- `A` is in `Γ` and on the boundary of `Γ`;
- for every nonzero integer vector `z`, the vector `Az` has an irrational entry;
- for every capped `u` with this growth, every site `x₀` and every integer `N ≥ 1`, some capped `v ≤ u` differs from `u`
  at finitely many sites only and has `v(x₀) = u(x₀) − N`;
- hence no capped function with this growth is physical.

## The main theorems in Lean

| Result | Lean theorem | File | Checked by the comparator |
|---|---|---|---|
| The ball limit | `Sphere.counterexample` | [`Sphere/Counterexample.lean`](Sphere/Counterexample.lean) | yes |
| Growth matrices, item 1 | `Square.unit_family` | [`Square/Family.lean`](Square/Family.lean) | yes, unit weights |
| Item 2 | `Square.all_unit_boundary` | [`Square/Directions.lean`](Square/Directions.lean) | yes, unit weights |
| Item 3 | `Square.segment` | [`Square/Family.lean`](Square/Family.lean) | no |
| Item 4 | `square_lattice_counterexample` | [`Square.lean`](Square.lean) | yes |
| Item 5, weights | the theorems of items 1 to 3 | as above | no |
| Item 6, integer cap | `Square.Cap.any_cap` | [`Square/Cap.lean`](Square/Cap.lean) | no |

The items are those of the next section. To read the statements, start with
[`Audit/Vocabulary/Ball.lean`](Audit/Vocabulary/Ball.lean) and
[`Audit/Vocabulary/Growth.lean`](Audit/Vocabulary/Growth.lean), which use only Mathlib. The theorem on growth matrices
reads there:

```lean
def Family : Prop :=
  ∀ n : ℝ × ℝ, n.1^2 + n.2^2 = 1 → FreeLine n → ∀ r : ℝ, 0 < r → r < 1 →
    rankOne n r ∈ Gamma ∧ rankOne n r ∈ frontier Gamma ∧ IrrationalImage (rankOne n r) ∧
      LowersByAnyAmount (rankOne n r) ∧ ¬ ∃ u, HasGrowth u (rankOne n r) ∧ Physical u
```

A matrix is written as the triple of its upper triangular entries. In the audit files `rankOne n r` is the matrix
`−r n nᵀ`; in the library files it is `r n nᵀ`.

## All numbered results

The results on growth matrices, in full:

1. **Irrational directions.** The theorem above, for every unit vector `n` whose line meets the integer lattice only at
   zero and every `0 < r < 1`.
2. **All directions.** For every unit vector `n` and every `0 < r < 1`, the matrix `−r n nᵀ` is in `Γ` and on its
   boundary.
3. **Segments of the boundary.** For every unit vector `n` and every `0 < r < 1` there is `ε > 0` such that
   `−r n nᵀ + t n nᵀ` is on the boundary of `Γ` for every `t` with `|t| < ε`.
4. **An example.** Let `A = −(1/6) (1, √2) (1, √2)ᵀ`. Then `A` is in `Γ` and on its boundary, and
   `A + t (1, √2) (1, √2)ᵀ` is on the boundary for every `|t| < 1/6`. Every `Az` with `z` a nonzero integer vector has an
   irrational entry. Every capped function with growth `A` can be lowered as in the theorem.
5. **Weights.** Items 1 to 3 also hold when the sum over the neighbours in the definition of capped carries positive
   integer weights. The weights may vary from site to site and agree on opposite steps.
6. **Another cap.** Take unit weights, an integer `c`, and `n` and `r` as in item 1. In the definition of capped, put "at
   most `c`" in place of "at most zero". Let `A` be `−r n nᵀ` plus `c` in the upper left entry. Then `A` is in the
   corresponding set and on its boundary, every `Az` with `z` nonzero has an irrational entry, and every capped function
   with growth `A` can be lowered as in the theorem.

## Scope

- **The ball.** The theorem is for `d = 4` only, with the source at the hub, for some radius `c > 0`, with no rate of
  convergence. The text treats every dimension `d ≥ 2`. Not in Lean: other dimensions, other source vertices, the value of
  the radius, and other graphs.
- **Growth matrices.** Nothing is proved for `r` outside `(0, 1)`. There is no description of the set `Γ` or of its
  boundary beyond the matrices above. Nothing is said about limits of sandpiles.
- **The comparator.** Item 3, the weights and the integer cap `c` are in the library but are not checked by the
  comparator.

## Checking the proofs

- The library has no `sorry`. The theorems above use only the axioms `propext`, `Classical.choice` and `Quot.sound`;
  [`Audit/Axioms.lean`](Audit/Axioms.lean) prints them.
- [`Audit/`](Audit/README.md) restates the main statements using only Mathlib, in two pairs of files.
  [leanprover/comparator](https://github.com/leanprover/comparator) checks that the library proves these restatements.
- No person has compared the Lean statements with the texts.

## Building

Lean `leanprover/lean4:v4.32.0` and Mathlib `81a5d257c8e4`. From this folder:

```bash
lake exe cache get
lake build
lake env lean Audit/Axioms.lean
```

The comparator run is described in [`Audit/README.md`](Audit/README.md).

## Repository layout

```text
Sphere/        the ball limit; the theorem is in Counterexample.lean
Square.lean    the example of item 4
Square/        growth matrices: Family.lean, Directions.lean, Cap.lean and the steps of the proofs
Audit/         the statements with Mathlib only, for the comparator, and the axiom report
scripts/       the axiom check and the comparator run
```

## How this was built

The Lean code of this library was written with AI assistance. Every proof is checked by the Lean kernel.

## Authors and citation

The Lean library is by **Ahmed Bou-Rabee**. The two texts named at the top were written by AI models and have no author;
cite them as shown there. The library is built on [Mathlib](https://github.com/leanprover-community/mathlib4).

### Related literature

None of these papers is used as a hypothesis, and the list is not a survey.

- L. Levine, W. Pegden, C. K. Smart, *The Apollonian structure of integer superharmonic matrices*,
  [arXiv:1309.3267](https://arxiv.org/abs/1309.3267). It determines the set of growth matrices of integer superharmonic
  functions on `ℤ²`. Its normalization has `Δg ≤ 1`; the two normalizations differ by adding the function `x₁(x₁+1)/2`.
- L. Levine, W. Pegden, C. K. Smart, *Apollonian structure in the Abelian sandpile*,
  [arXiv:1208.4839](https://arxiv.org/abs/1208.4839).
- W. Pegden, C. K. Smart, *Convergence of the Abelian sandpile*, [arXiv:1105.0111](https://arxiv.org/abs/1105.0111). The
  rescaled single-source sandpiles on `ℤ^d` converge weakly-*.
- A. Fey, L. Levine, Y. Peres, *Growth rates and explosions in sandpiles*,
  [arXiv:0901.3805](https://arxiv.org/abs/0901.3805). On `ℤ^d` with constant background at most `2d − 2`, the diameter of
  the toppled set is of order `N^(1/d)`.
- L. Levine, Y. Peres, *Strong spherical asymptotics for rotor-router aggregation and the divisible sandpile*,
  [arXiv:0704.0688](https://arxiv.org/abs/0704.0688). It includes inner and outer bounds for the abelian sandpile on `ℤ²`.
- A. Fey-den Boer, F. Redig, *Limiting shapes for deterministic centrally seeded growth models*,
  [arXiv:math/0702450](https://arxiv.org/abs/math/0702450). It treats limit shapes on `ℤ^d` with a negative background.

## License

Apache 2.0, see [`LICENSE`](LICENSE).
