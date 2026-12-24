# Activated random walk: the hockey stick on wired boxes, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-hockey-stick.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-hockey-stick.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-hockey-stick-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-hockey-stick-comparator.yml)

A formalization in Lean 4 with Mathlib of the main theorem of this text:

> **AI-generated text, unverified.** *The hockey stick for activated random walk on wired boxes.*
> [PDF](../../supplementary/stationary-state/hockey.pdf), [source](../../supplementary/stationary-state/hockey.tex).

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

Add particles one at a time to an empty box, and let the system settle after each addition. Particles that leave the box
are lost. The theorem says that at first almost every particle stays, up to a critical density `ρ_c`. After that the
density stays at `ρ_c`, and almost every further particle is lost. Plotted against the number of added particles, the
density is a straight line that turns flat, like a hockey stick.

This is the hockey-stick conjecture of Levine and Silvestri, here for every dimension `d ≥ 1` and every finite sleep rate.
Nothing is assumed. One point matters for the comparison with the conjecture: `ρ_c` is defined here from finite boxes.
Its equality with the critical density of the infinite system in continuous time is known from the literature and is not
formalized.

## The theorem

**The model.** Activated random walk is a system of particles on the sites of a finite set `V ⊂ ℤ^d`, `d ≥ 1`. An active
particle jumps to a uniformly chosen nearest neighbour at rate 1. When it is alone on its site, it also falls asleep at
rate `λ > 0`. A sleeping particle does not move, and it wakes when another particle arrives. A particle that jumps out of
`V` is removed. Almost surely, after finitely many steps every remaining particle is asleep. Running the system until then
is called *stabilization*.

**The driven chain.** Let `V_L = {1, …, L}^d`, a box with `L^d` sites. Start with `V_L` empty. One step adds an active
particle at a uniformly chosen site of `V_L` and stabilizes. Let `Y_k` be the number of particles left after `k` steps.

**The critical density.** Every site has a list of independent random instructions, each a jump or an attempt to sleep.
An active particle uses the next instruction of its site. For `r ≥ 0` put independent Poisson(`r`) numbers of active
particles on the sites of the box `[−n, n]^d` and stabilize. Count the instructions used at the origin. The number `ρ_c`
is the supremum of the `r` for which this count is tight in `n`, that is, stays bounded in probability as the box grows.

**Theorem.** Let `d ≥ 1` and `0 < λ < ∞`.

1. `E |Y_k / L^d − min(k / L^d, ρ_c)| → 0` as `L → ∞`, uniformly in `k`.
2. For every `t ≥ 0`, `Y_⌊tL^d⌋ / L^d → min(t, ρ_c)` in probability.
3. For every `T ≥ 0` the convergence in item 2 holds in probability uniformly for `t` in `[0, T]`.
4. Let `t ≥ 0`, and stabilize independent Poisson(`t`) numbers of active particles on `V_L`. The number of particles left,
   divided by `L^d`, converges to `min(t, ρ_c)` in mean.
5. Let `U ⊂ ℤ^d` be finite, let `z` be a site of `U`, and put any numbers of active particles on the sites of `U`. After
   stabilization the probability that `z` is occupied is at most `ρ_c`.

Item 5 holds for every starting configuration of active particles. It is the main step towards the flat part of the curve.

## The main theorems in Lean

One theorem, [`ArwHockey.hockey_stick`](ArwHockey/Main.lean), proves six statements:

```lean
theorem hockey_stick :
    ChainProb ∧ OneSiteBound ∧ HockeyMean ∧ HockeyProb ∧ HockeyPath ∧ HockeyPoisson
```

The statements are defined in [`ArwHockey/Statements.lean`](ArwHockey/Statements.lean), in the namespace `ArwHockey`.

| Item | Statement in Lean | Content |
| --- | --- | --- |
| 1 | `HockeyMean` | convergence in mean, uniformly in the number of added particles |
| 2 | `HockeyProb` | convergence in probability at a fixed `t` |
| 3 | `HockeyPath` | convergence in probability, uniformly on `[0, T]` |
| 4 | `HockeyPoisson` | convergence in mean from Poisson input |
| 5 | `OneSiteBound` | the bound `ρ_c` on the probability that a site is occupied |
| – | `ChainProb` | the laws in items 1 to 3 are probability laws, and the law of the path has the laws of the chain as marginals |

The first statement reads as follows.

```lean
def HockeyMean : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, ∀ k : ℕ,
    ∑ y, chain d lam (vbox d L) k y * |frac y - curve d lam ((k : ℝ) / (L : ℝ) ^ d)| ≤ ε
```

**How to read it.** A final configuration `y` records which sites hold a sleeping particle, and `frac y` is its density.
`chain d lam V k y` is the probability of `y` after `k` steps of the driven chain. So the sum is the expectation in item 1.
`vbox d L` is the box `V_L`, and `curve d lam t` is `min(t, ρ_c)`.

```lean
noncomputable def curve (d : ℕ) (lam t : ℝ) : ℝ :=
  min t (rhoC d lam : ℝ)
```

`rhoC` is `ρ_c`. It is defined in the folder [`arw-density`](../arw-density), as is one step of the driven chain. The jumps,
the sleep attempts and the law after stabilization are defined in [`arw-monotonicity`](../arw-monotonicity).

## All numbered results

The table lists the numbered statements of the text that have a proof in Lean.

| Text | Lean | Content |
| --- | --- | --- |
| Theorem 1, (1) | `HockeyProb`, in `hockey_stick` | item 2 |
| Theorem 1, (2) | `HockeyMean`, in `hockey_stick` | item 1 |
| Theorem 1, last assertion | `HockeyPath`, in `hockey_stick` | item 3 |
| Proposition 2, first half | `inputMonotonicity`, in [`arw-monotonicity`](../arw-monotonicity) | more particles at the start give a larger final law |
| Proposition 2, second half | `domainMonotonicity`, in [`arw-monotonicity`](../arw-monotonicity) | a larger domain gives a larger final law |
| Proposition 3 | `OneSiteBound`, in `hockey_stick` | item 5 |
| end of Section 2, not numbered | `HockeyPoisson`, in `hockey_stick` | item 4 |

Lemmas 4, 5 and 6 of the text are neither stated nor proved in Lean, because the Lean proof does not need them.

**Where the proof differs from the text.**

* *The one-site bound.* The Lean proof adds one particle at every site. The resulting law is the stationary law of the
  driven chain, and the density theorem of `arw-density` bounds its one-site probabilities by `ρ_c`. Monotonicity in the
  input gives the bound for the original configuration. The text mentions this argument and gives a direct one instead,
  which is not formalized.
* *The lower bound on the number of particles.* The text uses a result of Forien for Poisson input of mean `ρ_c`. The Lean
  proof uses input of mean below `ρ_c`, where almost nothing is lost. It also uses monotonicity in the number of steps and
  a variance bound for the Poisson number of particles.

## Scope

* The process in continuous time is not constructed. The law after stabilization is the absorption law of the chain of
  jumps and sleep attempts.
* The text, like the conjecture, speaks of the fixation threshold of Rolla, Sidoravicius and Zindy for the system on `ℤ^d`
  in continuous time. **That this number equals `ρ_c` is read off the literature and is not formalized.** The source is
  L. T. Rolla, [arXiv:1906.05037](https://arxiv.org/abs/1906.05037), Theorem 2.7 with Corollary 2.8, and Theorem 2.13.
* There is no rate of convergence and no bound on the probability of deviations.
* Items 1 to 4 are on the boxes `{1, …, L}^d` only.
* Nothing is claimed for `λ = ∞`, for other jump laws, or for the torus.
* What is checked is the theorem above, and not the lemmas of the text.
* No claim of novelty is made.

**Relation to the literature.**

* The conjecture is Conjecture 17 of L. Levine and V. Silvestri. The curve `u ↦ min(u, ρ_c)` was proposed by Rolla,
  Sidoravicius and Zindy; see also Section 1.3 of Rolla's survey.
* In dimension one the conjecture was proved by C. Hoffman, T. Johnson and M. Junge. N. Forien gave another proof.
* The hockey-stick limit on lattice cubes is also stated by Y. Shmalo, *The density and hockey-stick limits for activated
  random walk on lattice cubes*, [10.5281/zenodo.25160335](https://doi.org/10.5281/zenodo.25160335), 13 December 2026. We
  have not checked that proof.

The full references are under [Authors and citation](#authors-and-citation).

## Checking the proofs

* The theorem has no hypotheses beyond `d ≥ 1`, `λ > 0` and those written in the statements.
* The library contains no `sorry`. Its theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
* [`ArwHockeyAudit/`](ArwHockeyAudit/README.md) restates the six statements using only Mathlib. Its file `Challenge.lean`
  has six intentional `sorry`s, one for each statement to be proved.
* [leanprover/comparator](https://github.com/leanprover/comparator) checks that the library proves exactly these
  statements.
* The CI workflow builds the library, checks the axioms of every theorem and rejects warnings in this library.

To run the comparator, which needs bubblewrap:

```bash
./scripts/run_comparators.sh
```

## Building

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`. From this folder:

```bash
lake exe cache get
lake build
python3 -I scripts/check_axioms.py
```

Two folders of this repository are needed beside this one: [`arw-density`](../arw-density) and, through it,
[`arw-monotonicity`](../arw-monotonicity). The library also uses
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at commit
`22677ece398a7f064de9d76424a64e118ff97f79`.

The required library `arw-monotonicity` gives three warnings: in `Sampling.lean` an unreferenced variable name, in
`Root.lean` a deprecated lemma name, and in `BeforeCone.lean` an unused simp argument.

## Repository layout

| Path | Content |
| --- | --- |
| `ArwHockey/Statements.lean` | the definitions and the six statements |
| `ArwHockey/Main.lean` | the theorem |
| `ArwHockey/Root.lean` | the statements of the steps, and the proof that they give the theorem |
| `ArwHockey/OneSite.lean`, `Below.lean`, `Deficit.lean` | the places where the proof differs from the text |
| `ArwHockeyAudit/` | the statements restated using only Mathlib |
| `scripts/` | the checks that CI runs |

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude), under the direction of Ahmed
Bou-Rabee. Every proof is checked by the Lean kernel. No person has read the argument, and no person has yet compared the
Lean statements with the literature.

## Authors and citation

The author of the formalization is Ahmed Bou-Rabee.

The conjecture and the curve:

* L. Levine and V. Silvestri, *Universality conjectures for activated random walk*,
  [arXiv:2306.01698](https://arxiv.org/abs/2306.01698), Conjecture 17.
* L. T. Rolla, V. Sidoravicius and O. Zindy, *Universality and sharpness in activated random walks*, Ann. Henri
  Poincaré 20 (2019), 1823-1835.
* L. T. Rolla, *Activated random walks on Z^d*, Probab. Surv. 17 (2020), 478-544,
  [arXiv:1906.05037](https://arxiv.org/abs/1906.05037).
* R. Dickman, M. A. Muñoz, A. Vespignani and S. Zapperi, *Paths to self-organized criticality*, Braz. J. Phys. 30
  (2000), no. 1, 27-41.

Dimension one:

* C. Hoffman, T. Johnson and M. Junge, *The hockey-stick conjecture for activated random walk*, Proc. Amer. Math.
  Soc. 154 (2026), 3553-3566, [arXiv:2411.02541](https://arxiv.org/abs/2411.02541), and *The density conjecture for
  activated random walk*, [arXiv:2406.01731](https://arxiv.org/abs/2406.01731).
* N. Forien, *A new proof of superadditivity and of the density conjecture for Activated Random Walks on the line*,
  [arXiv:2502.02579](https://arxiv.org/abs/2502.02579).

The facts used from the libraries:

* The density theorem, and the two facts from Rolla's survey that it rests on: see the README of
  [`arw-density`](../arw-density), with L. T. Rolla and V. Sidoravicius, Invent. Math. 188 (2012), 127-150, and
  L. T. Rolla and L. Tournier, Ann. Inst. H. Poincaré Probab. Statist. 54 (2018), 938-951.
* Monotonicity and the limit: see the README of [`arw-monotonicity`](../arw-monotonicity), with the credit to
  M. Junge, T. Johnson, N. Forien, J. Richey and L. Levine and V. Silvestri.

## License

Apache 2.0, see [`LICENSE`](LICENSE).
