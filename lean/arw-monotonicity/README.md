# Activated random walk: monotonicity and the infinite-volume limit, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-monotonicity.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-monotonicity.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-monotonicity-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-monotonicity-comparator.yml)

A formalization in Lean 4 with Mathlib of the main theorems of two papers:

> [*Domain monotonicity and the infinite-volume limit for activated random walk*](../../results/02-wired-limit/monotonicity.pdf),
> Theorem 1.1 and Corollary 1.2;
> [*The infinite-volume limit and subdiffusive number fluctuations for activated random walk*](../../results/02-wired-limit/wired.pdf),
> Theorems 1.1 and 2.1.

The two papers were written by AI agents. The Lean kernel checks every proof in this folder.

Particles walk at random on a finite piece `V` of the lattice `ℤ^d`, fall asleep when alone, and are lost when they leave
`V`. Start with one particle on every site and wait until all remaining particles sleep. The theorem says that the random
set of sleepers, seen in any fixed window, has a limit in law as `V` grows to `ℤ^d`, and that the limit does not depend on
how `V` grows. This is a conjecture of L. Levine and V. Silvestri. It holds in every dimension `d ≥ 1` and for every
sleep rate `λ > 0`, and nothing is assumed from the literature.

## The papers

### The model

*Activated random walk* is a system of particles on the sites of a finite set `V ⊂ ℤ^d`. An active particle jumps to a
uniformly chosen nearest neighbour at rate 1. When it is alone on its site, it also falls asleep at rate `λ > 0`. A
sleeping particle does not move, and it wakes when another particle arrives. A particle that jumps out of `V` is removed.
Almost surely, after finitely many steps every remaining particle is asleep. The *final configuration* records which
sites hold a sleeper.

### The question

Put one active particle on every site of `V`, let the system settle, and call `π_V` the law of the final configuration.
Levine and Silvestri conjectured that, as `V` grows to `ℤ^d`, the law of what `π_V` shows in any fixed finite window has a
limit, and that the limit does not depend on how `V` grows. This is Conjecture 13 of
[*Universality conjectures for activated random walk*](https://arxiv.org/abs/2306.01698). It is proved here with `π_V` as
just described.

The limit follows from monotonicity in the domain: for all finite `U ⊂ V`, the set of sleepers under `π_U` is
stochastically smaller than the set of sleepers in `U` under `π_V`. This means that every increasing function of the set
has a mean at most as large. Monotonicity in the number of starting particles is proved too.

### Finite networks

The two monotonicity theorems hold on more general graphs. A *finite network* is a finite set `V` of sites with jump
probabilities `P_ij ≥ 0` and sleep rates `λ_i > 0`. It is required that `Σ_j P_ij ≤ 1` and `P_ii = 0` for every `i`, and
that `P^n → 0` as `n → ∞`. An active particle at `i` jumps at rate 1: to `j` with probability `P_ij`, and out of the system with
probability `1 − Σ_j P_ij`. When it is alone on its site, it falls asleep at rate `λ_i`. A sleeper wakes when another
particle arrives.

For `h : V → {0, 1, 2, …}`, let `L_V(h)` be the law on `{0,1}^V` of the final configuration (1 for a sleeper) when
`h(v)` active particles start at each site `v` and no particle is asleep. For `U ⊂ V`, the *network on `U`* keeps the
numbers `P_ij` and `λ_i` with `i, j ∈ U`, and a particle that jumps out of `U` is removed. Its law is written `L_U`.

For two laws `μ, ν` on `{0,1}^V`, write `μ ≤ ν` (*stochastic order*) if `∫ f dμ ≤ ∫ f dν` for every increasing function
`f : {0,1}^V → ℝ`.

### The theorems on every finite network

**The system settles.** For every `h`, `L_V(h)` is a probability law.

**1. More particles.** For all `h, h'` with `h(v) ≤ h'(v)` for every `v ∈ V`: `L_V(h) ≤ L_V(h')`.

**2. Larger domain.** For every `U ⊂ V` and every `h`: `L_U(h|_U)` is at most the restriction of `L_V(h)` to `U` in
stochastic order.

**3. Stationarity.** Let `π_V = L_V(1)`, one active particle on every site. For a law `μ` on `{0,1}^V` and `i ∈ V`, let
`A_i μ` be the law of the final configuration after one draws a configuration from `μ`, adds one active particle at `i`
and lets the system settle. Then:

* `A_i π_V = π_V` for every `i ∈ V`;
* for every probability law `μ`, applying `A_i` once for each `i ∈ V`, in a fixed order, turns `μ` into `π_V`.

So `π_V` is the only probability law with `A_i μ = μ` for all `i ∈ V`.

### The theorems on `ℤ^d`

Let `d ≥ 1` and `λ > 0`. A finite set `V ⊂ ℤ^d` is a finite network with `P_ij = 1/(2d)` for nearest neighbours
`i, j ∈ V`, `P_ij = 0` otherwise, and `λ_i = λ`. This is the model described first.

**4. The laws increase with the set.** For all finite `U ⊂ V ⊂ ℤ^d`: `π_U` is at most the restriction of `π_V` to `U` in
stochastic order.

**5. Infinite-volume limit.** There is a probability law `π` on `{0,1}^{ℤ^d}`, invariant under all translations, such
that for every finite `W ⊂ ℤ^d` and every `σ ∈ {0,1}^W`,

`π_V(the configuration equals σ on W) → π(the configuration equals σ on W)` as `V` increases to `ℤ^d`.

The limit is taken over all finite subsets ordered by inclusion. So it holds along every sequence of finite sets which
eventually contains each finite set.

## The main theorems in Lean

All declarations are in the namespace `ArwMonotonicity`. Their only hypotheses are those written above.

| Result | Lean declaration | File |
| --- | --- | --- |
| The system settles | `lawIsProbability` | [`Absorption.lean`](ArwMonotonicity/Absorption.lean) |
| 1. More particles | `inputMonotonicity` | [`Main.lean`](ArwMonotonicity/Main.lean) |
| 2. Larger domain | `domainMonotonicity` | [`Main.lean`](ArwMonotonicity/Main.lean) |
| 3. Stationarity | `wiredSampling` | [`Sampling.lean`](ArwMonotonicity/Sampling.lean) |
| 4. The laws on `ℤ^d` increase with the set | `wiredDomination` | [`Main.lean`](ArwMonotonicity/Main.lean) |
| 5. Infinite-volume limit | `wiredLimit` | [`Main.lean`](ArwMonotonicity/Main.lean) |
| A network restricted to a subset is a network | `restrictAdmissible` | [`Absorption.lean`](ArwMonotonicity/Absorption.lean) |
| Finite subsets of `ℤ^d` give networks | `gridAdmissible` | [`Grid.lean`](ArwMonotonicity/Grid.lean) |

The definitions and the statements are in [`Statements.lean`](ArwMonotonicity/Statements.lean). The infinite-volume limit
reads there:

```lean
def WiredLimit : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam →
    ∃ μ : Measure (Site d → Bool), IsProbabilityMeasure μ ∧
      (∀ z : Site d, μ.map (fun ω y => ω (y + z)) = μ) ∧
      ∀ (W : Finset (Site d)) (σ : W → Bool),
        Tendsto (fun V : Finset (Site d) => wiredCyl d lam V W σ) atTop
          (𝓝 (μ.real {ω | ∀ w : W, ω w = σ w}))
```

Here `lam` is the sleep rate `λ`, and `wiredCyl d lam V W σ` is the probability under `π_V` that the configuration equals
`σ` on `W`. Sites of `W` outside `V` count as empty, which does not affect the limit. A configuration is a function to
`Bool`: `true` is a sleeper and `false` an empty site.

## All numbered results

| Paper | Lean declaration | Content |
| --- | --- | --- |
| Domain monotonicity, Theorem 1.1 | `inputMonotonicity`, `domainMonotonicity` | Monotonicity in the starting particles and in the domain. |
| Domain monotonicity, Corollary 1.2 | `wiredLimit` | The infinite-volume limit. |
| Infinite-volume limit, Theorem 1.1 | `wiredLimit` | The infinite-volume limit. |
| Infinite-volume limit, Theorem 1.2 | not in this folder | Fluctuations of the number of particles in an interval, in dimension one. |
| Infinite-volume limit, Theorem 2.1 | `inputMonotonicity`, `domainMonotonicity` | Monotonicity in the starting particles and in the domain. |

Nothing is claimed here about the other numbered results of the two papers. Theorem 1.2 of the second paper is proved in
the folder [`arw-hyperuniformity-d1`](../arw-hyperuniformity-d1), whose README says how much of it the comparator covers.

## Scope

* **Continuous time.** The law of the final configuration is computed from the chain of successive events: at each step
  an active particle is picked, and it either tries to fall asleep or jumps. The absorption law of this chain is taken as
  the final law of the continuous-time process by definition. That identification is not proved in Lean.
* **The law `π_V`.** Levine and Silvestri define `π_V` as the stationary law of a Markov chain that adds one particle at a
  fixed site and lets the system settle. Their Proposition 10 identifies it with the law `L_V(1)`. Item 3 shows that
  `L_V(1)` is stationary for that chain, whichever site is chosen. It does not show that it is the only stationary law
  for one fixed site.
* **Fluctuations in dimension one** are not treated in this folder.
* **The density conjecture**, on the density of the limit `π`, is not treated in this folder. It is proved in
  [`arw-density`](../arw-density), which uses the theorems above.

## Checking the proofs

* **No `sorry`.** The library has none. The file `ArwMonotonicityAudit/Challenge.lean` contains one intentional `sorry`
  for each statement that it restates.
* **Standard axioms only.** The eight theorems use only `propext`, `Classical.choice` and `Quot.sound`.
  [`scripts/check_axioms.py`](scripts/check_axioms.py) checks the axiom reports.
* **Independent check of the statements.** [`ArwMonotonicityAudit/`](ArwMonotonicityAudit/README.md) restates the eight
  theorems using only Mathlib. [leanprover/comparator](https://github.com/leanprover/comparator) checks that the library
  proves these restatements.
* **Continuous integration.** The **CI** workflow builds the library and checks the axioms. The **Comparator audit**
  workflow runs the comparator.

## Building

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`. From this folder:

```bash
lake exe cache get                                              # prebuilt Mathlib
lake build                                                      # the library
lake env lean ArwMonotonicityAudit/Axioms.lean | tee axioms.log # the axiom reports
python3 scripts/check_axioms.py axioms.log                      # their check
./scripts/run_comparators.sh                                    # the comparator; it needs bubblewrap
```

## Repository layout

```text
ArwMonotonicity.lean       the root module
ArwMonotonicity/
  Statements.lean          the definitions and the statements
  Main.lean                the monotonicity theorems and the limit
  Absorption.lean          the system settles
  Sampling.lean            stationarity
  Grid.lean                finite subsets of ℤ^d as networks
ArwMonotonicityAudit/      the eight theorems restated with Mathlib only, and the axiom reports
scripts/                   the checks of axioms and statements
```

The other files of `ArwMonotonicity/` contain the steps of the proofs.

## How this was built

The two papers formalized here were written by AI agents. The Lean code was written with AI assistance, using models from
Anthropic (Claude), under the direction of Ahmed Bou-Rabee. Every proof is checked by the Lean kernel. No person has yet
compared the Lean statements with the papers.

## Authors and citation

The Lean development is by **Ahmed Bou-Rabee**. The mathematics rests on the following works.

* N. Forien, for the idea of changing the instructions at a vertex from infinity backwards:
  *A new proof of superadditivity and of the density conjecture for Activated Random Walks on the
  line*, [arXiv:2502.02579v2](https://arxiv.org/abs/2502.02579v2).
* For an earlier form of the positivity argument: Proposition 7.5 (last-arrival deletion and its
  invariant cone) of *Activated random walk: AI-generated results and proofs*, a collection from the
  research programme directed by Jacob Richey, dated 8 November 2026,
  [jfrichey.github.io/pagedocs/ai/arw-monotonicity.pdf](https://jfrichey.github.io/pagedocs/ai/arw-monotonicity.pdf).
* L. Levine and V. Silvestri, *Universality conjectures for activated random walk*,
  [arXiv:2306.01698](https://arxiv.org/abs/2306.01698): the limit theorem (`wiredLimit`) proves the
  statement of their Conjecture 13 for the model as defined here, and the wired law is that of their
  Proposition 10 (numbering of the arXiv versions 1 and 2).
* M. Junge and T. Johnson, for the monotonicity in the input: a proof originally produced by an AI
  model prompted by M. Junge, with expository notes by T. Johnson
  ([supplementary/monotonicity](../../supplementary/monotonicity)). It is not the proof formalized
  here.
* Y. Shmalo, concurrent work (Zenodo, December 2026): *The density and hockey-stick limits for
  activated random walk on lattice cubes*,
  [10.5281/zenodo.25160335](https://doi.org/10.5281/zenodo.25160335), and *Density, aggregate shape
  and relaxation for activated random walk*,
  [10.5281/zenodo.25160414](https://doi.org/10.5281/zenodo.25160414).

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
