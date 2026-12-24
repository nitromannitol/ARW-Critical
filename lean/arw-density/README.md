# The density conjecture for activated random walk, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-density.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-density.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-density-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-density-comparator.yml)

A formalization in Lean 4 with Mathlib of the proof of the density conjecture in this text:

> **AI-generated text, unverified.** *The density conjecture and self-tuning from below for activated random walk.*
> Produced with AI agents run by A. Bou-Rabee. Version of 13 December 2026, kept in the
> [history of this repository](https://github.com/nitromannitol/ARW-Critical/blob/1d3e823/results/01-density-conjecture/tuning.pdf);
> a later one, *The density conjecture and subcritical convergence for activated random walk*, is public
> [here](https://github.com/nitromannitol/ARW-Critical/blob/main/results/01-density-conjecture/tuning.pdf).

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

Particles walk at random on a finite piece `V` of the lattice `ℤ^d`, fall asleep when alone, and are lost when they leave
`V`. Particles are added one at a time, and the system settles after each addition. The theorem says that on large boxes
the stationary density of sleeping particles is the critical density of the system. It holds in every dimension
`d ≥ 1` and for every finite sleep rate `λ > 0`, and it assumes no result from the literature.

## The theorem

### The model

*Activated random walk* is a system of particles on the sites of a finite set `V ⊂ ℤ^d`. An active particle jumps to a
uniformly chosen nearest neighbour at rate 1. When it is alone on its site, it also falls asleep at rate `λ`. A sleeping
particle does not move, and it wakes when another particle arrives. A particle that jumps out of `V` is removed.

Almost surely, after finitely many steps every remaining particle is asleep. The *final configuration* records which
sites hold a sleeper, and its *density* is the number of sleepers divided by the number of sites `|V|`.

### The question

One step of the *driven-dissipative chain* on `V` adds an active particle at a uniformly chosen site of `V` and lets the
system settle. The *critical density* is the density at which a system without boundary passes from settling to staying
active. The density conjecture says that the stationary density of the chain, on large boxes, tends to the critical
density. It is discussed in section 1.3 of L. T. Rolla's survey; that and the other sources are listed under
[Authors and citation](#authors-and-citation).

### The critical density

For `r ≥ 0` put independent Poisson(`r`) numbers of active particles on the sites of the box `[−n, n]^d` and let the
system settle. Each site uses its own sequence of independent random instructions: sleep with probability `λ/(1+λ)`,
otherwise jump to a uniformly chosen neighbour.

Call `r` *fixating* if the number of instructions used at the origin is tight as the box grows: for every `ε > 0` there
is `K` such that, for every `n`, the probability that at least `K` instructions are used at the origin is less than `ε`.
Let `ρ_c` be the supremum of the fixating `r`.

### The statement

Let `π_V` be the law of the final configuration when one active particle starts on every site of `V`.

**Theorem.** Let `d ≥ 1` and `λ > 0`.

1. On every nonempty finite set `V`, `π_V` is the only stationary law of the driven-dissipative chain.
2. `0 < ρ_c ≤ 1`.
3. On the cubes `{0, …, w−1}^d`, the mean density under `π_V` converges to `ρ_c` as `w → ∞`.
4. For every `ε > 0`, the `π_V`-probability that the density differs from `ρ_c` by more than `ε` tends to `0`. This holds
   on the boxes `[−n, n]^d` as `n → ∞` and on the cubes `{0, …, w−1}^d` as `w → ∞`.
5. There is a translation invariant law `π` on `{0,1}^{ℤ^d}` which is the limit of the laws `π_V` as `V` increases to
   `ℤ^d`, and the probability under `π` that the origin holds a sleeper is `ρ_c`.

In item 5 the limit is that of the probability of every pattern on every fixed finite window, along the finite sets
ordered by inclusion.

The convergence in probability on lattice cubes, for every `d ≥ 1` and every finite sleep rate, is also stated by
Y. Shmalo (Zenodo 25160335, 13 December 2026, Theorem 1), together with the hockey-stick limit, which is not formalized
here. We have not checked that proof.

### The critical density read on `ℤ^d`

Put independent Poisson(`r`) numbers of active particles on the sites of `ℤ^d`. The *odometer* at a site is the supremum,
over finite sets `V`, of the number of instructions used there by sequences of topplings in `V` in which each toppled
site has an active particle. For every `d ≥ 1` and `λ > 0`:

- `r` is fixating if and only if the odometer at the origin is finite almost surely;
- if `r < ρ_c`, then `r` is fixating;
- if `r > ρ_c`, then the odometer at the origin is infinite almost surely.

## The main theorems in Lean

All declarations are in the namespace `ArwDensity`. Their only hypotheses are `d ≥ 1`, `λ > 0` and those written above.

| Theorem | Lean declaration | File |
| --- | --- | --- |
| Item 1 | `driven_stationary` | [`Driven.lean`](ArwDensity/Driven.lean) |
| Items 2, 3 and 5 | `density_conjecture_holds` | [`DensityConjectureFinal.lean`](ArwDensity/DensityConjectureFinal.lean) |
| Item 4 on the boxes | `density_conjecture_prob_holds` | [`DensityConjectureFinal.lean`](ArwDensity/DensityConjectureFinal.lean) |
| Item 4 on the cubes | `density_conjecture_prob_cube` | [`CubeProb.lean`](ArwDensity/CubeProb.lean) |

Items 2, 3 and 5 read in Lean:

```lean
theorem density_conjecture_holds (d : ℕ) (lam : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam) :
    0 < rhoC d lam ∧ rhoC d lam ≤ 1 ∧
      Tendsto (fun w => meanDens d lam (cube d w)) atTop (𝓝 (rhoC d lam : ℝ)) ∧
      ∃ μ : Measure (Site d → Bool), IsWiredLimit d lam μ ∧ dens d μ = (rhoC d lam : ℝ)
```

Here `lam` is the sleep rate `λ`, `rhoC d lam` is `ρ_c`, and `meanDens d lam (cube d w)` is the mean density under `π_V`
on the cube of width `w`. `IsWiredLimit d lam μ` says that `μ` is the translation invariant limit of the laws `π_V`, and
`dens d μ` is the probability that the origin holds a sleeper. The definitions are in
[`Defs.lean`](ArwDensity/Defs.lean).

## All numbered results

The first table compares the theorems of the text with the Lean code.

| Text | Lean | Content |
| --- | --- | --- |
| Theorem 1.1 | `density_conjecture_holds`, `density_conjecture_prob_holds` | The limit of the laws `π_V`, its density `ρ_c`, and convergence in probability on the boxes. |
| Theorem 1.2 | not formalized | Convergence to `π` from below the critical density. |
| Theorem 1.3 | not formalized | Poisson input at and above the critical density, and the effect of finitely many extra particles. |

The second table lists the other theorems proved here.

| Lean declaration | Content |
| --- | --- |
| `density_of_stationary` | Item 3 for any stationary laws of the chain on the cubes of widths `w ≥ 1`. |
| `density_exists` | The laws `π_V` have a translation invariant limit, and the mean densities on the cubes converge to its density, which lies in `[λ/(1+λ), 1]`. |
| `density_exists_prob` | On the boxes the densities converge in probability to the density of the limit. |
| `density_exists_prob_cube` | The same on the cubes. |
| `fixates_iff_odometer_lt_top` | `r` is fixating if and only if the odometer at the origin is finite almost surely. |
| `fixBelow_holds` | Every `r < ρ_c` is fixating. |
| `odometer_eq_top_of_rhoC_lt` | For `r > ρ_c` the odometer at the origin is infinite almost surely. |
| `lossOfFixates_holds` | Start from independent Poisson(`r`) particles, where `r` is fixating. Then `r` is at most one, and the expected number of particles lost per site of the box tends to zero. |
| `missAbove_holds` | For `r > ρ_c`, start from independent Poisson(`r`) particles and settle all sites of `[−n, n]^d` except the origin. The probability that the origin then has no particle tends to zero. |
| `lossBelow_holds` | For `r < ρ_c`, start from independent Poisson(`r`) particles. The expected number of particles leaving `[−n, n]^d`, divided by the volume, tends to zero. |

### Two facts known from the literature

The argument for the conjecture uses the last two rows. The text takes them from the literature; here they are proved
from the definitions of this folder. In L. T. Rolla's survey they correspond to these theorems:

* `missAbove_holds`: Theorem 2.7 with Lemma 2.5 and (2.6), and the finiteness of the threshold (Theorem 2.11).
* `lossBelow_holds`: Theorem 2.11.

Both rest on `lossOfFixates_holds`, which is also a known fact: the contrapositive of Theorem 2.11 and Corollary 10.2 of
the survey, and Proposition 3 of Rolla and Tournier.

## Scope

* **The critical density.** `ρ_c` is defined from finite boxes, as above. This is equivalent to a finite odometer on
  `ℤ^d`. That a finite odometer means fixation of the process in continuous time is Theorem 2.7 of Rolla's survey and is
  not formalized.
* **Other initial laws.** That the threshold is the same for other initial laws with the same mean (Rolla, Theorem 2.13)
  is neither used nor formalized.
* **Continuous time.** The continuous-time process is not constructed. The laws are absorption laws of the chain of
  successive jumps and sleep attempts.
* **Convergence in probability** is proved for the laws `π_V`, on boxes and on cubes of every width. The theorem
  `density_of_stationary`, for any stationary laws, is about mean densities.
* **Other models.** Nothing is claimed for `λ = ∞`, for other jump laws, or for the torus.
* **Not proved.** Three further statements are left out: convergence of the stationary states from below
  (`BelowThresholdOfRolla`), the same limit for Poisson input at and above the threshold (`AtAndAboveOfRolla`), and the
  invisibility of finitely many extra particles (`ExtraParticlesOfRolla`). These include the statements of the text on
  convergence from below.
* No claim of novelty is made.

### Relation to the literature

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

## Checking the proofs

* **No `sorry`.** The library has none. The file `ArwDensityAudit/Challenge.lean` contains one intentional `sorry` for
  each statement that it restates.
* **Standard axioms only.** The theorems use only `propext`, `Classical.choice` and `Quot.sound`.
  [`scripts/check_axioms.py`](scripts/check_axioms.py) checks this for every theorem of the library.
* **Independent check of the statements.** [`ArwDensityAudit/`](ArwDensityAudit/README.md) restates nine of the theorems
  using only Mathlib, among them the four main theorems. [leanprover/comparator](https://github.com/leanprover/comparator)
  checks that the library proves these restatements.
* **Continuous integration.** The **CI** workflow builds the library and checks the axioms. The **Comparator audit**
  workflow runs the comparator.

## Building

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`. From this folder:

```bash
lake exe cache get                    # prebuilt Mathlib
lake build                            # the library
python3 -I scripts/check_axioms.py    # the axioms of every theorem
./scripts/run_comparators.sh          # the comparator; it needs bubblewrap
```

The folder requires two libraries:

* [`arw-monotonicity`](../arw-monotonicity), the folder beside this one, by its path: the model, monotonicity in the
  input and in the domain, and the infinite-volume limit of the laws `π_V`. These are theorems of that folder, not
  assumptions.
* [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at commit
  `22677ece398a7f064de9d76424a64e118ff97f79`: the zero-one law for translation invariant events of an i.i.d. field.

Apart from the intentional `sorry`s of `ArwDensityAudit/Challenge.lean`, the files of this folder build without
warnings. The folder `arw-monotonicity` gives three: an unreferenced variable name in `ArwMonotonicity/Sampling.lean`, a
deprecated lemma name in `ArwMonotonicity/Root.lean`, and an unused simp argument in `ArwMonotonicity/BeforeCone.lean`.

## Repository layout

```text
ArwDensity.lean                 the root module
ArwDensity/
  Defs.lean                     the definitions
  Statements.lean               statements of the limit theorems and of the stationary law
  Driven.lean                   the stationary law of the driven-dissipative chain
  DensityExists.lean            the limit of the mean densities
  DensityProb.lean, CubeProb.lean
                                convergence in probability on boxes and on cubes
  MissAbove.lean, LossBelow.lean, LossOfFixates.lean
                                the facts known from the literature
  DensityConjectureFinal.lean   the density conjecture
  StationaryDensity.lean        any stationary laws, and the odometer on ℤ^d
ArwDensityAudit/                nine theorems restated with Mathlib only, and the axiom reports
scripts/                        the checks of axioms and statements
```

The other files of `ArwDensity/` contain the steps of the proofs.

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude), under the direction of Ahmed
Bou-Rabee. Every proof is checked by the Lean kernel. No person has read the argument, and no person has yet compared the
Lean statements with the literature.

## Authors and citation

The Lean development is by **Ahmed Bou-Rabee**. The mathematics rests on the following works.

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

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
