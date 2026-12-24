# A ball limit with a logarithmic error for sandpiles on periodic graphs, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/periodic-sandpile-ball-ci.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/periodic-sandpile-ball-ci.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/periodic-sandpile-ball-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/periodic-sandpile-ball-comparator.yml)

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee. It treats the results of these two texts:

> **AI-generated texts, unverified.** *A spherical sandpile on an undirected periodic graph*
> ([PDF](../../supplementary/abelian-sandpile/spherical.pdf)) and [*Logarithmic control of all toppled sites*](../../supplementary/abelian-sandpile/spherical-rate.md),
> a refinement of the first. Produced with AI agents run by A. Bou-Rabee. Versions of 12 December 2026.

AI models wrote the texts, and no person has verified their proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

In the *abelian sandpile* on a graph, a vertex with at least as many chips as its degree *topples*: it sends one chip
along each of its edges. Lean proves that for every dimension `d ≥ 2` there are graphs, repeating periodically in the `d`
directions of `ℤ^d`, with a round limit. Put `N` chips on one vertex, topple until every vertex is stable and rescale the
set of toppled vertices by `N^(-1/d)`: it converges to a Euclidean ball, with an error of at most order `N^(-1/d) log N`.
Nothing is assumed.

The folder [`periodic-sandpiles`](../periodic-sandpiles/README.md) proves a ball limit from the same text for `d = 4`
only, for one graph, with the source at the hub and no rate. This folder is a separate library for every `d ≥ 2`.

## The theorem

### The graph `G_d`

**Numbers.** Fix `d ≥ 2` and put

```text
k = 2d,   M = 6d,   K = 12d² + 2d,   D = 12d²(2d + 1).
```

**Cells and directions.** A point `x` of `ℤ^d` is a *cell*. Let `ε_0, …, ε_{d−1}` be the unit vectors of `ℤ^d`. The
`2d` vectors `±ε_j` are the *directions*. They are numbered `i = 0, …, 2d − 1`, and `e_i` is the direction with number
`i`: `e_{2j} = ε_j` and `e_{2j+1} = −ε_j`. The number of the opposite direction is written `ī`, so `e_ī = −e_i`.

**Labels.** There are `M = 6d` labels, two copies of `ℤ/3d`.

**Vertices.** Each cell `x` holds `D + 1` vertices of three kinds:

- one *hub* `H(x)`;
- for each direction `i` and label `a`, a *detector* `A_i(x, a)`;
- for each direction `i`, label `a` and direction `j`, a *transmitter* `B_i(x, a, j)`.

That makes `1 + 12d² + 24d³ = D + 1` kinds of vertices in each cell.

**Detector graphs.** For each direction `i`, choose a simple graph `Γ_i` on the labels in which every label has exactly
`i` neighbours. The same graphs are used in every cell. Every statement below holds for every such choice. One example:
join label `p` of one copy of `ℤ/3d` to label `p + s` (mod `3d`) of the other copy, for `0 ≤ s < i`.

**Edges.** Two distinct vertices are joined exactly when one of these six rules joins them:

1. the hub `H(x)` and every other vertex of the cell `x`;
2. every detector `A_i(x, a)` and every transmitter `B_i(x, b, j)` of the same cell and the same `i`;
3. `A_i(x, a)` and `A_i(x, b)` when `a` and `b` are joined in `Γ_i`;
4. `B_i(x, a, j)` and `B_i(x, a', j')` when `a ≠ a'`;
5. `B_i(x, a, j)` and the detector `A_j(x + e_i, a)` of the neighbouring cell;
6. `B_i(x, a, j)` and `B_ī(x + e_s, a, j)` for every direction `s ≠ i`.

The degrees are `D` at the hub, `K + 1 + i` at a detector `A_i` and `K + 4d + 1` at a transmitter.

**The case `d = 2`.** Then `k = 4`, `M = 12`, `K = 52`, `D = 240`. Each cell has 241 vertices. The hub has degree
240, the detectors `A_i` have degree `53 + i` (53 to 56), and the transmitters have degree 61.

### The sandpile

Start with `N` chips at one vertex `s` and none elsewhere. A legal toppling of a vertex is allowed when it has at least
as many chips as its degree. A *finished sandpile* is a function `u` on the vertices with two properties. It is reached
from zero by finitely many legal topplings, `u(v)` of them at each vertex `v`. After them every vertex has fewer chips
than its degree. The *toppled set* `T_N` is the set of vertices with `u(v) > 0`.

To compare `T_N` with a ball, choose a point `o(t)` in `ℝ^d` for each kind `t` of vertex, with `|o(t)| ≤ ρ`. The vertex
of kind `t` in the cell `x` is placed at `x + o(t)`. The *radius* is

```text
r_d = (D K ω_d)^(-1/d),        ω_d = volume of the unit ball of ℝ^d,
```

so the ball of radius `r_d` has volume `1/(DK)`. All lengths are Euclidean.

### The statement

The main theorem has six parts. Parts 1 to 5 hold for every `d ≥ 2`, and part 6 is about `d = 2`. Parts 2, 3, 4 and 6
hold for every choice of the detector graphs `Γ_i`.

1. **The example is admissible.** The example graph above gives every label exactly `i` neighbours. So detector graphs
   exist in every dimension `d ≥ 2`, and the statements for every choice are not empty.
2. **The graph.** `G_d` is connected, and every vertex has finitely many neighbours, with the degrees above. Translation
   by `z` in `ℤ^d` preserves adjacency. Only `z = 0` fixes a vertex. Every vertex is a translate of the vertex of exactly
   one kind in the cell `0`, and there are `D + 1` kinds.
3. **The finished sandpile.** For every `N ≥ 0` and every source vertex there is exactly one finished sandpile.
4. **The ball limit.** There are constants `C` and `N₀ ≥ 1` with the following property. For every source vertex in any
   cell `z`, all offsets `o` with `|o(t)| ≤ ρ`, every `N ≥ N₀` and the finished sandpile `u`: `T_N` is finite and not
   empty, and

   ```text
   d_H( N^(-1/d) · {x + o(t) : (x, t) ∈ T_N},  closed ball(0, r_d) )  ≤  (C log(2 + N) + ρ + |z|) · N^(-1/d).
   ```

   Here `d_H` is the Hausdorff distance.
5. **The limit set.** `r_d > 0`. The complement of the closed ball is path connected and unbounded. The boundary of the
   ball is the level set `|x|² = r_d²` of the real analytic function `f(x) = |x|²`, and the derivative of `f` is onto `ℝ` at
   every boundary point.
6. **The case `d = 2`.** A cell has 241 kinds of vertices, and for every choice of `Γ_i` the degrees are 240, `53 + i`
   and 61. The limit disk has area `1/12480 = 1/(240 · 52)`.

**On what `C` and `N₀` depend.** They depend on `d` alone. They are chosen before the detector graphs, the offsets, the
bound `ρ`, the source and `N`. Their values are not computed. The term `|z|` enters with factor one, so the bound is small
only once `N^(1/d)` is large compared with `|z|` and `ρ`.

**Why `N` has to be large.** While `N` is below the degree of the source, no vertex topples and `T_N` is empty. In
Mathlib the Hausdorff distance is `0` when one of the sets is empty, so a bound on it alone would hold for an empty reason. The
statement therefore also says that `T_N` is finite and not empty. It is empty for small `N`. In particular `N₀` is at
least the hub degree `D`.

### The bound in cells

A second theorem bounds the toppled set cell by cell, for every `N`. Put `R = (N / (D K ω_d))^(1/d)`. There is a
constant `C`, depending on `d` alone, such that for every choice of `Γ_i`, every source vertex in a cell `z` and every
`N ≥ 0`:

- every vertex of a cell `x` with `|x − z| < R − C log(2 + R)` topples, and
- every vertex that topples lies in a cell `x` with `|x − z| ≤ R + C log(2 + R)`.

## The main theorems in Lean

| Statement | Lean name | File |
|---|---|---|
| The six parts together | `LaplacianGrowth.PeriodicBall.mainTheorem_holds : MainTheorem` | [`Main.lean`](PeriodicBall/Main.lean) |
| The bound in cells | `LaplacianGrowth.PeriodicBall.cellBounds_holds : CellBounds` | [`Main.lean`](PeriodicBall/Main.lean) |

Both theorems take no argument. The statements are definitions of type `Prop` in
[`Statements.lean`](PeriodicBall/Statements.lean), which imports only Mathlib and proves nothing:

| Part | Statement | Lean name | File |
|---|---|---|---|
| 1 | The example detector graphs are `i`-regular | `ExampleRegular` | `Statements.lean` |
| 2 | Connected, locally finite, the degrees, the free action with `D + 1` orbits | `GraphFacts` | `Statements.lean` |
| 3 | Exactly one finished sandpile for every `N` and every source | `PileExistsUnique` | `Statements.lean` |
| 4 | The ball limit with error `(C log(2+N) + ρ + \|z\|) N^(-1/d)` | `BallLimit` | `Statements.lean` |
| 5 | The limit ball and its boundary | `LimitSet` | `Statements.lean` |
| 6 | The numbers for `d = 2` | `RankTwo` | `Statements.lean` |
| — | The bound in cells, for every `N` | `CellBounds` | `Statements.lean` |

**How to read the statements.** A vertex is a pair of a cell and a kind; the kinds are `H`, `A i a` and `B i a j`. A
direction is a pair `(j, sign)` in `Fin d × Bool`, and `idx i` is its number. The detector graphs are a structure
`DetectorGraphs d`, whose only condition is that the graph for direction `i` is `idx i`-regular. A finished sandpile is
`Pile Γ σ u`: `u` is reached by legal topplings from `σ`, and `σ` with `u` is stable. The source is
`source s N`, which is `N` at `s` and zero elsewhere. The degree is the number of elements of the set of neighbours.
The ball limit reads in [`Statements.lean`](PeriodicBall/Statements.lean):

```lean
def BallLimit : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ Γ : DetectorGraphs d,
    ∀ (o : Kind d → Space d) (ρ : ℝ), (∀ k, ‖o k‖ ≤ ρ) →
      ∀ (z : Cell d) (k : Kind d), ∀ N ≥ N₀, ∀ u : Vertex d → ℤ, Pile Γ (source (z, k) N) u →
        (toppled u).Finite ∧ (toppled u).Nonempty ∧
        Metric.hausdorffDist (scaled o N u) (Metric.closedBall 0 (radius d)) ≤
          (C * Real.log (2 + N) + ρ + ‖cellPoint z‖) * (N : ℝ) ^ (-(1 / (d : ℝ)))
```

and the main theorem is

```lean
def MainTheorem : Prop :=
  ExampleRegular ∧ GraphFacts ∧ PileExistsUnique ∧ BallLimit ∧ LimitSet ∧ RankTwo
```

`Space d` is `ℝ^d` with the Euclidean norm, and `cellPoint z` is the cell `z` as a point of it. `scaled o N u` is the
set of the points `N^(-1/d) (x + o(t))` over the toppled vertices `(x, t)`.

## Corrections

The Lean statements follow the text and its refinement, and no statement needed a correction. In some places they say
more than the text:

- the Hausdorff error is of order at most `N^(-1/d) log N`, where the main text has `N^(-1/(2d))`; the refinement states
  the logarithmic error for the bound in cells only;
- the source may be any vertex of any cell, not only a vertex of the cell `0`;
- the offsets `o(t)` are arbitrary, bounded by `ρ`; they need not be distinct or inside the unit cube.

The proof written in the refinement argues for large `N` only, while its theorem is for every `N`. Lean proves it for
every `N`; see [the checks of that text](../../supplementary/abelian-sandpile/spherical-rate-check.md).

## Scope

- **Graphs.** Only the graphs `G_d` above are treated, for every `d ≥ 2` and every choice of the `i`-regular detector
  graphs. Other graphs, smaller graphs and other limit shapes are not treated. Dimension one is excluded.
- **Initial chips.** Only `N` chips at one vertex and no chips elsewhere.
- **Constants.** `C` and `N₀` are shown to exist; their values are not computed.
- **The bound in cells** is a theorem of its own, `cellBounds_holds`. It is not a part of `MainTheorem`.
- **Not stated in Lean.** The remark of the text on the regularity of limit shapes in other work, the counts of chips
  that pass between cells, and the computed pictures of the text.

## Checking the proofs

- No `sorry`, `admit`, `axiom` or `native_decide` occurs in the library, the files under `PeriodicBall/`.
- [`Main.lean`](PeriodicBall/Main.lean) ends by printing the axioms of both theorems. They use only
  `propext`, `Classical.choice` and `Quot.sound`.
- [`Statements.lean`](PeriodicBall/Statements.lean) uses only Mathlib, so the statements can be read
  without the proofs. [`Check.lean`](PeriodicBall/Check.lean) tests the definitions, mostly for
  `d = 2`: it checks the example detector graphs and computes some degrees from the list of edges.
- [`Audit/`](Audit/README.md) restates the two theorems using only Mathlib. Its challenge file states them with an
  intentional `sorry`, its solution file proves them from the library, and
  [leanprover/comparator](https://github.com/leanprover/comparator) checks that the two agree.
  [`Audit/Axioms.lean`](Audit/Axioms.lean) prints the axioms of both theorems.
- The **CI** workflow builds the folder. The **Comparator audit** workflow runs the comparator.
- No person has compared the Lean statements with the texts.

## Building

Lean `leanprover/lean4:v4.32.0` and Mathlib `81a5d257c8e4`. The proofs also use the public library
[laplacian-growth-lean](https://github.com/nitromannitol/laplacian-growth-lean) by the same author (Apache 2.0), at its
commit `2a7087564069`. They import eleven of its modules, mainly for the Green function of the lattice. These modules
give the asymptotics of the Green function of `ℤ^d` and of the potential kernel of `ℤ²`, and facts on killed Green
functions. They also give harmonic functions of polynomial growth, the minimum principle, and lemmas on toppling and
random walk. Lake fetches these libraries and the packages they require. From this folder:

```bash
lake exe cache get
lake build
lake env lean Audit/Axioms.lean
```

The last command prints the axioms of both theorems. The comparator run is described in
[`Audit/README.md`](Audit/README.md).

## Repository layout

```text
PeriodicBall/Statements.lean   every definition and statement, with Mathlib only
PeriodicBall/Main.lean         the two theorems and the axiom report
PeriodicBall/Root.lean         the steps of the proof as propositions, and how they combine
PeriodicBall/Check.lean        tests of the definitions for d = 2
PeriodicBall/                  the proofs of the steps, one or a few per file
Audit/                         the statements with Mathlib only, for the comparator, and the axiom report
scripts/                       the axiom check and the comparator run
```

## How this was built

The Lean code of this library was written by AI agents under the direction of Ahmed Bou-Rabee, and the Lean kernel
checks every proof.

## Authors and citation

The Lean library is by **Ahmed Bou-Rabee**. The two texts named at the top were written by AI models and have no author;
cite them as shown there. The library is built on [Mathlib](https://github.com/leanprover-community/mathlib4) and
[laplacian-growth-lean](https://github.com/nitromannitol/laplacian-growth-lean). A few passages of the code are adapted
from [`periodic-sandpiles`](../periodic-sandpiles/README.md); [`NOTICE`](NOTICE) lists them and the libraries used.

### Related literature

None of these papers is used as a hypothesis, and the list is not a survey.

- L. Levine, Y. Peres, *Strong spherical asymptotics for rotor-router aggregation and the divisible sandpile*,
  [arXiv:0704.0688](https://arxiv.org/abs/0704.0688). The text takes its estimates of the lattice Green function from
  here; the Lean proofs use the Green function of laplacian-growth-lean instead.
- A. Fey-den Boer, F. Redig, *Limiting shapes for deterministic centrally seeded growth models*,
  [arXiv:math/0702450](https://arxiv.org/abs/math/0702450). It treats limit shapes on `ℤ^d` for a rotor-router model and two sandpile models, with a constant number of
  particles at each site at the start.

## License

Apache 2.0, see [`LICENSE`](LICENSE).
