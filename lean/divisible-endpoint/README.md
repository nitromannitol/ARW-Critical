# Stabilization of the divisible sandpile at the third moment

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/divisible-endpoint.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/divisible-endpoint.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/divisible-endpoint-comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/divisible-endpoint-comparator.yml)

> **AI-generated text, unverified.** *Stabilization of the divisible sandpile at the third moment.*
> Produced with AI agents run by A. Bou-Rabee. Version of 24 December 2026.
> [PDF](../../supplementary/abelian-sandpile/third-moment.pdf) ·
> [source](../../supplementary/abelian-sandpile/third-moment.tex) ·
> [report of a reader](../../supplementary/abelian-sandpile/third-moment-check.md)

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

Put independent random masses with the same law on the vertices of an infinite connected graph, and let every vertex pass
its mass above 1 to its neighbours, again and again. Suppose that the degrees are bounded and the mean mass is below 1. This
folder contains a Lean 4 proof that a finite third moment of the positive part of the mass is then enough for the
process to settle. This answers a question of Bou-Rabee, Peres and Sava-Huss. Nothing is assumed from the literature.

## The theorem

**The model.** `G` is an infinite connected graph with bounded degrees, and `σ(v)` is the mass at the vertex `v`, a real
number that may be negative. In one round of *parallel toppling*, every vertex with mass above 1 keeps mass 1 and sends
the rest in equal parts to its neighbours.

**Stabilizing.** The *odometer* `u_n(v)` is the total mass that `v` has sent in the first `n` rounds, divided by the
degree of `v`. It increases with `n` to a limit `u_∞(v)`, which may be infinite. The sandpile *stabilizes* if `u_∞(v)`
is finite at every vertex.

**The masses.** They are independent and have the same law. Write `σ` for one of them and `σ⁺ = max(σ, 0)` for its
positive part.

**Theorem 1.** Suppose that `E[(σ⁺)³] < ∞` and that the mean `E σ` is less than 1; the mean may be `−∞`. Then

```
sup over all vertices v of E[u_∞(v)] < ∞,
```

and the sandpile stabilizes almost surely.

**The question.** A. Bou-Rabee, Y. Peres and E. Sava-Huss study this model in *Divisible sandpiles via random walks in
random scenery* ([arXiv:2604.13968](https://arxiv.org/abs/2604.13968)). They consider masses with mean below 1 and
`E[(σ⁺)^p] < ∞` on graphs of bounded degree.

- For `p > 3` they prove that the sandpile stabilizes almost surely (Theorem 1.3(i)).
- For every `p < 3` they construct graphs of bounded degree and laws of the masses for which it does not.

Under the heading *Endpoint moment conditions* in their last section, they ask: "Does stabilization hold at the endpoint
`p = 3` on every bounded-degree graph?" Theorem 1 says that it does.

## The main theorem in Lean

| Result | Lean declaration | File |
| --- | --- | --- |
| Theorem 1 | `DivisibleEndpoint.stabilization_three` | [`DivisibleEndpoint/Main.lean`](DivisibleEndpoint/Main.lean) |

Its statement is the proposition `Goal` in [`DivisibleEndpoint/Statements.lean`](DivisibleEndpoint/Statements.lean):

```lean
def Goal : Prop :=
  ∀ {V : Type u} {G : SimpleGraph V} [G.LocallyFinite] [Infinite V] [MeasurableSpace V]
    [MeasurableSingletonClass V], G.Connected → ∀ d : ℕ, RWRS.BoundedDegree G d →
    ∀ ν : Measure ℝ, IsProbabilityMeasure ν → RWRS.extMean ν < 1 →
      RWRS.posMoment ν 3 ≠ ⊤ →
        (⨆ v : V, ∫⁻ σ, RWRS.odometerLimit G σ v ∂(RWRS.iidLaw V ν)) ≠ ⊤ ∧
          RWRS.iidLaw V ν {σ : V → ℝ | RWRS.Stabilizes G σ} = 1
```

Here `ν` is the law of one mass, and `⊤` is the value `∞`. The definitions are those of
[Divisible-Sandpile-RWRS](https://github.com/nitromannitol/Divisible-Sandpile-RWRS), the formalization of the paper.
Those of the model are

```lean
/-- The mass emitted by `v` in one round of parallel toppling,
`(σ(v) - 1)⁺ / deg(v)`. -/
noncomputable def emission (G : SimpleGraph V) [G.LocallyFinite] (σ : V → ℝ) (v : V) : ℝ :=
  max (σ v - 1) 0 / G.degree v

/-- One round of parallel toppling, `eq:sigma-update`. -/
noncomputable def topple (G : SimpleGraph V) [G.LocallyFinite] (σ : V → ℝ) (v : V) : ℝ :=
  min (σ v) 1 + ∑ w ∈ G.neighborFinset v, emission G σ w

/-- The configuration `σ_n` after `n` rounds of parallel toppling. -/
noncomputable def config (G : SimpleGraph V) [G.LocallyFinite] (σ : V → ℝ) (n : ℕ) : V → ℝ :=
  (topple G)^[n] σ

/-- The odometer `u_n(v) = ∑_{k<n} (σ_k(v) - 1)⁺/deg(v)` of `eq:u-update`. -/
noncomputable def odometer (G : SimpleGraph V) [G.LocallyFinite] (σ : V → ℝ) (n : ℕ) (v : V) : ℝ :=
  ∑ k ∈ Finset.range n, emission G (config G σ k) v

/-- The limiting odometer `u_∞(v) ∈ [0,∞]`. -/
noncomputable def odometerLimit (G : SimpleGraph V) [G.LocallyFinite] (σ : V → ℝ) (v : V) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (odometer G σ n v)

/-- The configuration `σ` stabilizes: `u_∞(v) < ∞` for every vertex. -/
def Stabilizes (G : SimpleGraph V) [G.LocallyFinite] (σ : V → ℝ) : Prop :=
  ∀ v : V, odometerLimit G σ v ≠ ⊤
```

and those of the law of the masses are

```lean
/-- The law of an i.i.d. field indexed by `V` with common marginal `ν`. -/
noncomputable def iidLaw (V : Type*) (ν : Measure ℝ) : Measure (V → ℝ) :=
  Measure.infinitePi fun _ : V => ν

/-- `E[σ⁺]`, in `[0,∞]`. -/
noncomputable def posPart (ν : Measure ℝ) : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal z ∂ν

/-- `E[σ⁻]`, in `[0,∞]`. -/
noncomputable def negPart (ν : Measure ℝ) : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (-z) ∂ν

/-- The extended expectation `E[σ] ∈ [-∞,∞]` of `ssec:notation`. -/
noncomputable def extMean (ν : Measure ℝ) : EReal := (posPart ν : EReal) - (negPart ν : EReal)

/-- `E[(σ⁺)^p]`, in `[0,∞]`. -/
noncomputable def posMoment (ν : Measure ℝ) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (max z 0 ^ p) ∂ν
```

`BoundedDegree G d` says that every vertex has degree at most `d`.

How to read them:

- **Measurable sets of vertices.** `V` carries a σ-algebra in which points are measurable. A connected, locally finite
  graph has countably many vertices, so one may take all subsets.
- **The mean.** The difference `E σ⁺ − E σ⁻` is never `∞ − ∞` here, because the third moment makes `E σ⁺` finite.

## Scope

- **Other endpoints.** The same paragraph of the paper discusses two other endpoints: `p = d_f` on graphs of polynomial
  volume growth with exponent `d_f`, and `p = 1 + 2/d` on `ℤ^d`. Nothing is proved here under a moment weaker than the
  third. So neither endpoint is settled when its exponent is below 3; for `ℤ^d` that is every `d ≥ 2`.
- **Higher moments of the odometer.** Only the first moment is bounded. Nothing is said about `E[u_∞(v)^q]` for `q > 1`.
- **Masses and graphs.** Only independent, identically distributed masses on graphs of bounded degree are treated.
- **The examples for `p < 3`.** They are results of the paper and are not part of this folder.
- **The proof differs from the text in three steps.** The rest of the argument follows the text.
  - The text proves that the odometer is at most the expected supremum of a payoff collected along the random walk. Lean
    uses a theorem of the library that writes the odometer as the value of an optimal stopping problem for the walk.
  - The text proves that the expected number of visits to a vertex before time `n` is at most a constant times `√n`.
    Lean uses two bounds of the library, for the heat kernel on graphs of bounded degree and for moments of the number
    of visits.
  - The text bounds the sixth moment of the payoff by counting tuples of six times. Lean does not count them. It uses
    that the numbers of visits to all vertices up to time `n` add up to `n`.

## Checking the proofs

- **No `sorry`.** The library `DivisibleEndpoint` has none. The one in
  [`DivisibleEndpointAudit/Challenge.lean`](DivisibleEndpointAudit/Challenge.lean) is intentional: that file states the
  theorem without proof.
- **Standard axioms only.** [`scripts/check_axioms.py`](scripts/check_axioms.py) fails if a theorem of the library uses
  an axiom other than `propext`, `Classical.choice` and `Quot.sound`.
- **Independent check of the statement.** The folder [`DivisibleEndpointAudit/`](DivisibleEndpointAudit/README.md)
  restates the theorem, with every definition it uses, on Mathlib alone.
  [leanprover/comparator](https://github.com/leanprover/comparator) checks that the library proves this statement. To
  read what is claimed, that file and the three files of
  [`Vocabulary/`](DivisibleEndpointAudit/Vocabulary) are enough.
- **Continuous integration.** The **CI** workflow builds the library, allows no warning and checks the axioms. The
  **Comparator audit** workflow runs the comparator.

## Building

Install [elan](https://github.com/leanprover/elan). The toolchain is Lean
`leanprover/lean4:v4.35.0-rc2`, pinned in [`lean-toolchain`](lean-toolchain). The libraries are pinned in
[`lakefile.toml`](lakefile.toml). In this folder, run

```bash
lake exe cache get                    # prebuilt Mathlib
lake build                            # the library
python3 -I scripts/check_axioms.py    # the axioms of every theorem
./scripts/run_comparators.sh          # the comparator; needs bubblewrap
```

| Library | Commit |
| --- | --- |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | `065356127b1d` |
| [Divisible-Sandpile-RWRS](https://github.com/nitromannitol/Divisible-Sandpile-RWRS) | `e462cafefedc` |
| [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability), used by Divisible-Sandpile-RWRS | `696c095c298f` |

## Repository layout

| File | Contents |
| --- | --- |
| [`Statements.lean`](DivisibleEndpoint/Statements.lean) | The goal and the six intermediate statements. |
| [`Main.lean`](DivisibleEndpoint/Main.lean) | The theorem `stabilization_three`. |
| [`Root.lean`](DivisibleEndpoint/Root.lean) | How the theorem follows from the six statements. |
| [`SixthMoment.lean`](DivisibleEndpoint/SixthMoment.lean) | The sixth moment of a sum of independent, bounded, centred variables. |
| [`WalkPowers.lean`](DivisibleEndpoint/WalkPowers.lean) | The average of that bound over the walk. |
| [`SceneryTail.lean`](DivisibleEndpoint/SceneryTail.lean), [`TruncMoments.lean`](DivisibleEndpoint/TruncMoments.lean) | The probability of a positive payoff, and the moments of a mass cut at `√n`. |
| [`SeriesSum.lean`](DivisibleEndpoint/SeriesSum.lean), [`CoreAssembly.lean`](DivisibleEndpoint/CoreAssembly.lean) | The sum over `n`, and the bound for the expected supremum of the payoff. |
| [`DivisibleEndpointAudit/`](DivisibleEndpointAudit/README.md) | The statement on Mathlib alone, and the comparator setup. |

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude), under the direction of Ahmed
Bou-Rabee. Every proof is checked by the Lean kernel. No person has read the argument, and no person has yet compared the
Lean statements with the literature. Details are in [`formalization.yaml`](formalization.yaml).

## Authors and citation

The author of the Lean code is Ahmed Bou-Rabee; to cite it, use [`CITATION.cff`](CITATION.cff). To cite the text, use the
form at the top of this page: it is an AI-generated text, not a paper by Bou-Rabee.

The question, the method and the results for other exponents are due to A. Bou-Rabee, Y. Peres and E. Sava-Huss,
*Divisible sandpiles via random walks in random scenery* ([arXiv:2604.13968](https://arxiv.org/abs/2604.13968)). The
definitions and the facts about the walk come from the formalization of that paper.

## License

Apache 2.0, see [`LICENSE`](LICENSE). The definitions restated from Divisible-Sandpile-RWRS are listed in
[`NOTICE`](NOTICE).
