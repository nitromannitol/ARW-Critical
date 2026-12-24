# Stabilization of the divisible sandpile at the third moment

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/divisible-endpoint.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/divisible-endpoint.yml) [![Comparator](https://github.com/nitromannitol/ARW-Critical/actions/workflows/divisible-endpoint-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/divisible-endpoint-comparator.yml)

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee.

> **AI-generated text, unverified.** *Stabilization of the divisible sandpile at the third moment.*
> Produced with AI agents run by A. Bou-Rabee. Version of 24 December 2026.
> [PDF](../../supplementary/abelian-sandpile/third-moment.pdf) ·
> [source](../../supplementary/abelian-sandpile/third-moment.tex) ·
> [report of a reader](../../supplementary/abelian-sandpile/third-moment-check.md)

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

## The question

A. Bou-Rabee, Y. Peres and E. Sava-Huss, *Divisible sandpiles via random walks in random scenery*
([arXiv:2604.13968](https://arxiv.org/abs/2604.13968)), prove that on graphs of bounded degree a mean below one and a
finite moment `E[(σ⁺)^p]` with `p > 3` give stabilization (Theorem 1.3(i)), and they construct, for every `p < 3`,
graphs of bounded degree and laws with mean below one and a finite `p`-th moment whose sandpiles do not stabilize.
Their last section, under *Endpoint moment conditions*, asks: "Does stabilization hold at the endpoint `p = 3` on every
bounded-degree graph?" The theorem here answers the question at `p = 3`: it does. The quoted sentence is word for word
that of version 1 on arXiv.

## The model

`G` is a graph and `σ(v)` is the mass at the vertex `v`, a real number. In one step of *parallel toppling* every vertex
with mass above 1 keeps 1 and sends the excess in equal parts to its neighbours. The *odometer* `u_n(v)` is the mass
that `v` has sent in the first `n` steps, divided by its degree, and `u_∞(v) ∈ [0, ∞]` is its limit. The sandpile
*stabilizes* if `u_∞(v) < ∞` at every vertex.

## The theorem

Let `G` be an infinite connected graph with bounded degrees, and let the masses be independent with a common law such
that `E[(σ⁺)³] < ∞` and `E σ ∈ [−∞, 1)`. Then

```
sup over v of E u_∞(v) < ∞,    and almost surely the sandpile stabilizes.
```

## The statement in Lean

It is `stabilization_three` in [`DivisibleEndpoint/Main.lean`](DivisibleEndpoint/Main.lean). Written out, as in
[`DivisibleEndpointAudit/Challenge.lean`](DivisibleEndpointAudit/Challenge.lean):

```lean
theorem stabilization_three :
  ∀ {V : Type u} {G : SimpleGraph V} [G.LocallyFinite] [Infinite V] [MeasurableSpace V]
    [MeasurableSingletonClass V], G.Connected → ∀ d : ℕ, RWRS.BoundedDegree G d →
    ∀ ν : Measure ℝ, IsProbabilityMeasure ν → RWRS.extMean ν < 1 →
      RWRS.posMoment ν 3 ≠ ⊤ →
        (⨆ v : V, ∫⁻ σ, RWRS.odometerLimit G σ v ∂(RWRS.iidLaw V ν)) ≠ ⊤ ∧
          RWRS.iidLaw V ν {σ : V → ℝ | RWRS.Stabilizes G σ} = 1
```

The definitions are those of the library
[Divisible-Sandpile-RWRS](https://github.com/nitromannitol/Divisible-Sandpile-RWRS), the formalization of the paper.

```lean
/-- The degree of `G` is bounded by `d`. -/
def BoundedDegree (G) (d : ℕ) : Prop := ∀ v : V, G.degree v ≤ d

/-- The law of an i.i.d. field indexed by `V` with common marginal `ν`. -/
def iidLaw (V) (ν : Measure ℝ) : Measure (V → ℝ) := Measure.infinitePi fun _ : V => ν

/-- `E[σ⁺]`, `E[σ⁻]` in `[0,∞]`, the mean in `[-∞,∞]`, and `E[(σ⁺)^p]`. -/
def posPart (ν) : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal z ∂ν
def negPart (ν) : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (-z) ∂ν
def extMean (ν) : EReal := (posPart ν : EReal) - (negPart ν : EReal)
def posMoment (ν) (p : ℝ) : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (max z 0 ^ p) ∂ν

/-- One step of parallel toppling, the odometer, its limit, and stabilization. -/
def emission (G) (σ) (v) : ℝ := max (σ v - 1) 0 / G.degree v
def topple (G) (σ) (v) : ℝ := min (σ v) 1 + ∑ w ∈ G.neighborFinset v, emission G σ w
def config (G) (σ) (n : ℕ) : V → ℝ := (topple G)^[n] σ
def odometer (G) (σ) (n : ℕ) (v) : ℝ := ∑ k ∈ Finset.range n, emission G (config G σ k) v
def odometerLimit (G) (σ) (v) : ℝ≥0∞ := ⨆ n : ℕ, ENNReal.ofReal (odometer G σ n v)
def Stabilizes (G) (σ) : Prop := ∀ v : V, odometerLimit G σ v ≠ ⊤
```

The block is shortened: implicit arguments and instances are left out. The full text is in the three files of
[`DivisibleEndpointAudit/Vocabulary/`](DivisibleEndpointAudit/Vocabulary), which import only Mathlib.

Two points of the form. `V` carries a σ-algebra in which points are measurable; a connected, locally finite graph has
countably many vertices, so one may take all subsets. The difference `E σ⁺ − E σ⁻` is never `∞ − ∞` here, because the
third moment makes `E σ⁺` finite.

## How the proof differs from the text

The route is that of the text: raise the masses that are very negative, bound the odometer by the supremum of the payoff
collected along the random walk, count the times at which the payoff is positive, cut the masses at `√n`, bound the
sixth moment of the payoff and sum over `n`. Three steps are done otherwise.

* The text proves that the odometer is at most the expected supremum of the payoff. Lean takes the representation of the
  odometer by optimal stopping of the walk from the library.
* The text proves that the expected number of visits to a vertex before time `n` is at most a constant times `√n`. Lean
  uses the library's heat kernel bound on graphs of bounded degree and its bound for moments of local times.
* The text bounds the sixth moment by counting tuples of six times. Lean does not count them: the local times up to time
  `n` sum to `n`, so each product of their power sums is at most `n` or `n²` times one power sum.

## What this does not say

* The same paragraph of the paper discusses two other endpoints, `p = d_f` on graphs of polynomial volume growth and
  `p = 1 + 2/d` on `ℤ^d`. Nothing here is said under a moment weaker than the third, so neither is settled here when
  its exponent is below 3; for `ℤ^d` that is every `d ≥ 2`.
* Only the first moment of the odometer is bounded. Nothing is said about `E u_∞(v)^q` for `q > 1`.
* Only independent, identically distributed masses on graphs of bounded degree.
* The examples that do not stabilize for `p < 3` are results of the paper and are not part of this folder.

## Where to read

| File | Contents |
| --- | --- |
| [`DivisibleEndpoint/Statements.lean`](DivisibleEndpoint/Statements.lean) | The goal and the six intermediate statements. |
| [`DivisibleEndpoint/Main.lean`](DivisibleEndpoint/Main.lean) | `stabilization_three`. |
| [`DivisibleEndpoint/Root.lean`](DivisibleEndpoint/Root.lean) | How it follows from the six statements. |
| `SixthMoment.lean` | The sixth moment of a sum of independent bounded centred variables. |
| `WalkPowers.lean` | The walk average of that bound. |
| `SceneryTail.lean`, `TruncMoments.lean` | The probability of a positive payoff and the moments of a cut mass. |
| `SeriesSum.lean`, `CoreAssembly.lean` | The sum over `n` and the bound for the expected supremum. |
| [`DivisibleEndpointAudit/`](DivisibleEndpointAudit/README.md) | The statement restated on Mathlib alone, and the comparator setup. |

The libraries used are Mathlib and
[Divisible-Sandpile-RWRS](https://github.com/nitromannitol/Divisible-Sandpile-RWRS) at commit
`e462cafefedccc724eddb3015fde8800b54dc347`, which itself uses
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability). See [`NOTICE`](NOTICE).

## How this was made

The Lean code of this folder was written with AI assistance, using models from Anthropic (Claude). No person has read
the argument, and no person has yet compared the Lean statements with the literature.

## Credit

The question, the method and the results for other exponents are due to Bou-Rabee, Peres and Sava-Huss (cited above).
The definitions and the facts about the walk come from their formalization.

## Build

```
lake exe cache get
lake build
python3 -I scripts/check_axioms.py
```

## Licence

Apache 2.0, see [`LICENSE`](LICENSE).
