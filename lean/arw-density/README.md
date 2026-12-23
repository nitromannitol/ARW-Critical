# Activated random walk: the density of the driven system, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-density.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-density.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-density-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-density-comparator.yml)

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee. It formalizes the proof of the density conjecture in
this text:

> **AI-generated text, unverified.** *The density conjecture and self-tuning from below for activated random walk.*
> Produced with AI agents run by A. Bou-Rabee. Version of 13 December 2026, kept in the
> [history of this repository](https://github.com/nitromannitol/ARW-Critical/blob/1d3e823/results/01-density-conjecture/tuning.pdf);
> a later one, *The density conjecture and subcritical convergence for activated random walk*, is public
> [here](https://github.com/nitromannitol/ARW-Critical/blob/main/results/01-density-conjecture/tuning.pdf).

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder. The statements of the text on
convergence from below are not formalized.

**The model.** Activated random walk is a system of particles on the sites of a finite set `V ⊂ ℤ^d`, `d ≥ 1`. An
active particle jumps to a uniformly chosen nearest neighbour at rate 1. When it is alone on its site, it also falls
asleep at rate `λ > 0`. A sleeping particle does not move, and it wakes when another particle arrives. A particle that
jumps out of `V` is removed. Almost surely, after finitely many steps every remaining particle is asleep, and the final
configuration records which sites hold a sleeper. Its *density* is the number of sleepers divided by `|V|`.

**The question.** In the *driven-dissipative chain* on `V` one step adds an active particle at a uniformly chosen site of
`V` and lets the system settle. The density conjecture says that the density of its stationary law, on large boxes, tends
to the critical density of the system on `ℤ^d`, the density at which a system without boundary passes from settling to
staying active (Rolla's survey, section 1.3; the other sources are listed under [Credit](#credit)).

**What is proved.** The density conjecture, for every `d ≥ 1` and every finite `λ > 0`, with the walk just described and
with the critical density defined from finite boxes as below.

## The theorems

### The critical density

For `r ≥ 0` put independent Poisson(`r`) numbers of active particles on the sites of the box `[−n, n]^d` and let the
system settle, each site using its own sequence of independent random instructions (sleep with probability `λ/(1+λ)`,
otherwise jump to a uniformly chosen neighbour). Call `r` **fixating** if for every `ε > 0` there is `K` such that, for
every `n`, the probability that at least `K` instructions are used at the origin is less than `ε`. Let `ρ_c` be the
supremum of the fixating `r` (`rhoC` in Lean).

### The density conjecture

Let `π_V` be the law of the final configuration when one active particle starts on every site of `V`
(`wired` in Lean).

**Theorem.** Let `d ≥ 1` and `λ > 0`.

1. On every nonempty finite set `V`, `π_V` is the only stationary law of the driven-dissipative chain.
2. `0 < ρ_c ≤ 1`.
3. On the cubes `{0, …, w−1}^d`, the mean density under `π_V` converges to `ρ_c` as `w → ∞`.
4. For every `ε > 0`, the `π_V`-probability that the density differs from `ρ_c` by more than `ε` tends to `0`, both on the
   boxes `[−n, n]^d` as `n → ∞` and on the cubes `{0, …, w−1}^d` as `w → ∞`.
5. There is a translation invariant law `π` on `{0,1}^{ℤ^d}` which is the limit of the laws `π_V` as `V` increases to
   `ℤ^d`, and the probability under `π` that the origin holds a sleeper is `ρ_c`.

The convergence in probability on lattice cubes, for every `d ≥ 1` and every finite sleep rate, is also stated by
Y. Shmalo (Zenodo 25160335, 13 December 2026, Theorem 1), together with the hockey-stick limit, which is not formalized
here. We have not checked that proof.

### The odometer on `ℤ^d`

Put independent Poisson(`r`) numbers of active particles on the sites of `ℤ^d`. The *odometer* at a site is the supremum,
over finite sets `V`, of the number of instructions used there by sequences of topplings in `V` in which each toppled
site has an active particle. For every `d ≥ 1` and `λ > 0`:

- `r` is fixating if and only if the odometer at the origin is finite almost surely;
- if `r < ρ_c`, then `r` is fixating;
- if `r > ρ_c`, then the odometer at the origin is infinite almost surely.

That a finite odometer means fixation of the process in continuous time is Theorem 2.7 of Rolla's survey and is not
formalized.

### The Lean names

All are in the namespace `ArwDensity`.

| Theorem | Content |
|---|---|
| `driven_stationary` | item 1 |
| `density_conjecture_holds` | items 2, 3 and 5 |
| `density_of_stationary` | item 3 for any stationary laws of the chain on the cubes of widths `w ≥ 1` |
| `density_conjecture_prob_holds` | item 4 on the boxes |
| `density_conjecture_prob_cube` | item 4 on the cubes |
| `density_exists`, `density_exists_prob`, `density_exists_prob_cube` | the wired laws have a translation invariant limit, and the densities converge, in mean and in probability, to its density, which lies in `[λ/(1+λ), 1]` |
| `fixates_iff_odometer_lt_top`, `fixBelow_holds`, `odometer_eq_top_of_rhoC_lt` | the three statements on the odometer |

## The two facts from the literature

The argument for the conjecture uses two facts, both known from theorems in L. T. Rolla's survey. This library proves
them from its own definitions.

* `missAbove_holds`: for every Poisson mean `r > rhoC`, after all sites of `[-n,n]^d` other than the origin have been
  stabilized from Poisson(`r`) input, the probability that the origin has no particle tends to zero. In the survey:
  Theorem 2.7 with Lemma 2.5 and (2.6), and the finiteness of the threshold (Theorem 2.11).
* `lossBelow_holds`: for every `r < rhoC` the expected number of particles leaving `[-n,n]^d`, divided by the volume,
  tends to zero. In the survey: Theorem 2.11.

Both rest on `lossOfFixates_holds`: a fixating mean is at most one, and loses no particles per site in the limit. This
is a known fact: the contrapositive of Theorem 2.11 and Corollary 10.2 of Rolla's survey, and Proposition 3 of Rolla
and Tournier.

## What this does not say

* `rhoC` is a finite-volume definition: the supremum of the Poisson means `r` for which the number of instructions used
  at the origin of the boxes is tight (`Fixates`). This is equivalent to a finite odometer on `ℤ^d`
  (`fixates_iff_odometer_lt_top`); that a finite odometer is fixation of the process in continuous time is not
  formalized.
* That the threshold is the same for other initial laws with the same mean (Rolla, Theorem 2.13) is neither used nor
  formalized.
* `density_of_stationary` is about mean densities, for any stationary laws. Convergence in probability is proved for the
  laws `wired`, on cubes of every width.
* The continuous-time process is not constructed; the laws are absorption laws of the jump chain.
* Nothing is claimed for `lam = ∞`, for other jump laws, or for the torus.
* Three further statements are left out, and are not proved: `BelowThresholdOfRolla` (convergence of the stationary
  states from below), `AtAndAboveOfRolla` (the same limit for Poisson input at and above the threshold) and
  `ExtraParticlesOfRolla` (the invisibility of finitely many extra particles).
* No claim of novelty is made.

## Relation to the literature

* Dimension one: C. Hoffman, T. Johnson and M. Junge ([arXiv:2406.01731](https://arxiv.org/abs/2406.01731), Theorem 1.1:
  four critical densities exist and are equal), and N. Forien
  ([arXiv:2502.02579v2](https://arxiv.org/abs/2502.02579v2), Theorem 2: on intervals, with nearest-neighbour jumps which
  may be biased, the density converges to the critical density in probability). T. Johnson, M. Junge and J. Meisel
  ([arXiv:2609.31843](https://arxiv.org/abs/2609.31843), section 1) write that the density conjecture has now been
  proven in dimension one, citing these two works.
* The steps of `missAbove_holds` follow section 11.1 of Rolla's survey.
* The lower bound (the density is at least `rhoC`) follows the scheme of section 5.1 of Forien's paper, written there
  for dimension one.
* Theorem 1.2 of C. Hoffman, T. Johnson, M. Junge and J. Meisel, [arXiv:2501.17938](https://arxiv.org/abs/2501.17938),
  which holds on every finite graph, is close to the upper bound.
* The lower bound in the paper of Shmalo (Lemma 2) uses the same scheme: Poisson input, few particles lost at the
  boundary, comparison with the stationary law. For the upper bound that paper combines a bound for the variance
  (Theorem 3) with a lower bound for the probability of a small density (Theorem 9); here the laws are compared on a
  fixed window.
* Y. Shmalo, *The density and hockey-stick limits for activated random walk on lattice cubes*,
  [10.5281/zenodo.25160335](https://doi.org/10.5281/zenodo.25160335), and *Density, aggregate shape and relaxation for
  activated random walk*, [10.5281/zenodo.25160414](https://doi.org/10.5281/zenodo.25160414).
* The exact sampling of the stationary law on a finite set is due to L. Levine and F. Liang,
  [arXiv:2110.14008](https://arxiv.org/abs/2110.14008).

## Where to read

* `ArwDensity/Defs.lean` and `ArwDensity/Statements.lean`: the definitions and the statements.
* `ArwDensity/StationaryDensity.lean`: the theorems on stationary laws and on the odometer.
* `ArwDensity/CubeProb.lean`: convergence in probability on cubes of every width.
* [`ArwDensityAudit/`](ArwDensityAudit/README.md): nine of the theorems restated using only Mathlib. `./scripts/run_comparators.sh` checks with
  [leanprover/comparator](https://github.com/leanprover/comparator) that the library proves them.

The theorems have no hypotheses beyond `d ≥ 1` and `λ > 0` and those written above. They use only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

## Libraries used

[`arw-monotonicity`](../arw-monotonicity), the folder beside this one, as a path requirement (the same code as commit
`3e9e292e1ab8b4a3b78467da999253403534df96` of the repository Activated-Random-Walk-Monotonicity): the model,
monotonicity in the input and in the domain, and the infinite-volume limit of the wired laws. Monotonicity in the input
is a theorem of the required library, not an assumption: the proofs here use `inputMonotonicity`.

[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at commit
`22677ece398a7f064de9d76424a64e118ff97f79`, as a requirement: the zero-one law for translation invariant events of an
i.i.d. field.

## How this was made

The text takes `MissAbove` and `LossBelow` from the literature; the Lean proofs of these two facts do not come from
it.

The Lean code of this library was written with AI assistance, using models from Anthropic (Claude).
No person has read the argument, and no person has yet compared the Lean statements with the literature.

## Credit

The conjecture.

* R. Dickman, M. A. Muñoz, A. Vespignani and S. Zapperi, *Paths to self-organized criticality*, Braz. J. Phys. 30
  (2000), no. 1, 27-41; see also R. Dickman, A. Vespignani and S. Zapperi, *Self-organized criticality as an
  absorbing-state phase transition*, Phys. Rev. E 57 (1998), 5095-5105.
* L. T. Rolla, *Activated random walks on Z^d*, Probab. Surv. 17 (2020), 478-544,
  [arXiv:1906.05037](https://arxiv.org/abs/1906.05037), section 1.3.
* L. Levine and V. Silvestri, *Universality conjectures for activated random walk*,
  [arXiv:2306.01698](https://arxiv.org/abs/2306.01698), Conjectures 11, 12, 13, 15 and 17.

Dimension one.

* C. Hoffman, T. Johnson and M. Junge, [arXiv:2406.01731](https://arxiv.org/abs/2406.01731).
* N. Forien, *A new proof of superadditivity and of the density conjecture for Activated Random Walks on the line*,
  [arXiv:2502.02579v2](https://arxiv.org/abs/2502.02579v2). The proof of monotonicity in the library used takes from
  it the idea of changing the instructions at a vertex from infinity backwards.

The two facts above, and the theory around them.

* L. T. Rolla, *Activated random walks on Z^d*, Probab. Surv. 17 (2020), 478-544,
  [arXiv:1906.05037](https://arxiv.org/abs/1906.05037): Theorems 2.7, 2.11 and 2.13, Corollary 10.2.
* L. T. Rolla and V. Sidoravicius, *Absorbing-state phase transition for driven-dissipative stochastic dynamics on Z*,
  Invent. Math. 188 (2012), 127-150.
* L. T. Rolla and L. Tournier, *Non-fixation for biased activated random walks*, Ann. Inst. H. Poincaré Probab.
  Statist. 54 (2018), 938-951, [arXiv:1507.04732](https://arxiv.org/abs/1507.04732): Proposition 3.
* L. T. Rolla, V. Sidoravicius and O. Zindy, *Universality and sharpness in activated random walks*, Ann. Henri
  Poincaré 20 (2019), 1823-1835.

Monotonicity and the limit, as in the library used.

* M. Junge and T. Johnson, for the monotonicity in the input: a proof originally produced by an AI model prompted by
  M. Junge, with expository notes by T. Johnson ([`supplementary/monotonicity`](../../supplementary/monotonicity) of this
  repository). It is not the proof
  formalized here.
* For a form of the positivity argument: Proposition 7.5 (last-arrival deletion and its invariant cone) of
  *Activated random walk: AI-generated results and proofs*, a collection from the research programme directed by Jacob
  Richey, dated 8 November 2026,
  [jfrichey.github.io/pagedocs/ai/arw-monotonicity.pdf](https://jfrichey.github.io/pagedocs/ai/arw-monotonicity.pdf).
* L. Levine and V. Silvestri, *Universality conjectures for activated random walk*,
  [arXiv:2306.01698](https://arxiv.org/abs/2306.01698): the limit theorem of the library proves the statement of their
  Conjecture 13 for the model as defined in it, and the wired law is that of their Proposition 10 (numbering of the
  arXiv versions 1 and 2).

## Build

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`.

From this folder:

```bash
lake exe cache get
lake build
python3 -I scripts/check_axioms.py
```

Apart from the intentional `sorry`s of `ArwDensityAudit/Challenge.lean`, the files of this folder build without
warnings. The library it requires gives three warnings, which are not changed here:
in `ArwMonotonicity/Sampling.lean` an unreferenced variable name, in `ArwMonotonicity/Root.lean` a deprecated lemma
name, and in `ArwMonotonicity/BeforeCone.lean` an unused simp argument.

## Licence

Apache 2.0, see `LICENSE`.
