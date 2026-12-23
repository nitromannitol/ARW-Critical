# Activated random walk: the hockey stick on wired boxes, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-hockey-stick.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-hockey-stick.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-hockey-stick-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-hockey-stick-comparator.yml)

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee. It formalizes the main theorem of this text:

> **AI-generated text, unverified.** *The hockey stick for activated random walk on wired boxes.*
> [PDF](../../supplementary/stationary-state/hockey.pdf), [source](../../supplementary/stationary-state/hockey.tex).

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder. What is checked is the theorem, with the
consequences listed below, and not the lemmas of the text: the Lean proof takes another route in places (see
[How the proof differs from the text](#how-the-proof-differs-from-the-text)).

**The model.** Activated random walk is a system of particles on the sites of a finite set `V ⊂ ℤ^d`, `d ≥ 1`. An
active particle jumps to a uniformly chosen nearest neighbour at rate 1. When it is alone on its site, it also falls
asleep at rate `λ > 0`. A sleeping particle does not move, and it wakes when another particle arrives. A particle that
jumps out of `V` is removed. Almost surely, after finitely many steps every remaining particle is asleep.

**The driven chain.** Let `V_L = {1, …, L}^d`. Start with `V_L` empty. One step adds an active particle at a uniformly
chosen site of `V_L` and lets the system settle. Let `Y_k` be the number of particles left after `k` steps.

## The theorem

Let `d ≥ 1` and `0 < λ < ∞`, and let `ρ_c` be the critical density (defined below).

1. `E |Y_k / L^d − min(k / L^d, ρ_c)| → 0` as `L → ∞`, uniformly in `k`.
2. For every `t ≥ 0`, `Y_⌊tL^d⌋ / L^d → min(t, ρ_c)` in probability.
3. For every `T ≥ 0` the convergence in 2 holds in probability uniformly for `t` in `[0, T]`.
4. For every `t ≥ 0`: stabilize independent Poisson(`t`) numbers of active particles on `V_L`. The number of particles
   left, divided by `L^d`, converges to `min(t, ρ_c)` in mean.
5. For every finite `U ⊂ ℤ^d`, every site `z` of `U` and every choice of numbers of active particles on the sites of
   `U`, the probability that `z` is occupied after stabilization is at most `ρ_c`.

**The threshold.** `ρ_c` is `rhoC` of the library [`arw-density`](../arw-density). For `r ≥ 0` put independent
Poisson(`r`) numbers of active particles on the sites of the box `[−n, n]^d` and let the system settle; `ρ_c` is the
supremum of the `r` for which the number of instructions (jumps and sleep attempts) used at the origin is tight in `n`.
The text, like the conjecture, speaks of the fixation threshold of Rolla, Sidoravicius and Zindy for the system on
`ℤ^d` in continuous time. **That the two numbers are equal is read off the literature (L. T. Rolla,
[arXiv:1906.05037](https://arxiv.org/abs/1906.05037), Theorem 2.7 with Corollary 2.8, and Theorem 2.13) and is not
formalized.**

**The laws.** The law of the configuration after stabilization is the absorption law of the chain of jumps and sleep
attempts. The process in continuous time is not constructed.

The hockey-stick limit on lattice cubes is also stated by Y. Shmalo
([Zenodo 25160335](https://doi.org/10.5281/zenodo.25160335), 13 December 2026). We have not checked that proof.

## The statements in Lean

All are in the namespace `ArwHockey`, in [`ArwHockey/Statements.lean`](ArwHockey/Statements.lean).
[`ArwHockey.hockey_stick`](ArwHockey/Main.lean) proves all six:

```lean
theorem hockey_stick :
    ChainProb ∧ OneSiteBound ∧ HockeyMean ∧ HockeyProb ∧ HockeyPath ∧ HockeyPoisson
```

`HockeyMean`, `HockeyProb`, `HockeyPath`, `HockeyPoisson` and `OneSiteBound` are items 1 to 5; `ChainProb` says that
the laws used are probability laws and that the law of the trajectory has the laws of the chain as its marginals. The
definitions and the statements, as they stand:

```lean
/-- Line 58: `V_L = {1, ..., L}^d`. It has `L ^ d` sites. -/
def vbox (d L : ℕ) : Finset (Site d) :=
  Finset.Icc (fun _ => (1 : ℤ)) (fun _ => (L : ℤ))

/-- Lines 58-60, on any finite set: the law of the stable configuration after `k` additions at
independent uniform sites, starting from the empty set. A pattern is `true` at a sleeper.
On the empty set and `k ≥ 1` this is the zero function; no statement uses that case. -/
noncomputable def chain (d : ℕ) (lam : ℝ) (V : Finset (Site d)) (k : ℕ) : (V → Bool) → ℝ :=
  (driven d lam V)^[k] (Pi.single (fun _ => false) 1)

/-- Line 60 and lines 76-78: the law of the whole trajectory `w_0, ..., w_K`. The factor
`driven d lam V (Pi.single x 1) y` is the probability of going from `x` to `y` in one step. -/
noncomputable def pathLaw (d : ℕ) (lam : ℝ) (V : Finset (Site d)) (K : ℕ)
    (γ : Fin (K + 1) → (V → Bool)) : ℝ :=
  (if γ 0 = fun _ => false then 1 else 0) *
    ∏ j : Fin K, driven d lam V (Pi.single (γ j.castSucc) 1) (γ j.succ)

/-- Line 59 and line 61: `|w| / n` with `n = L ^ d`. -/
noncomputable def frac {d L : ℕ} (y : vbox d L → Bool) : ℝ :=
  (occ y : ℝ) / (L : ℝ) ^ d

/-- The limiting curve `min {t, zeta_c}` (lines 67-70 and 74), with `rhoC` for `zeta_c`. -/
noncomputable def curve (d : ℕ) (lam t : ℝ) : ℝ :=
  min t (rhoC d lam : ℝ)

/-- The laws used below are probability laws, and the path law has the laws of `chain` as its
marginals. This says that the sums in the statements are probabilities and expectations. -/
def ChainProb : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ V : Finset (Site d), V.Nonempty →
    (∀ k : ℕ, (∀ y, 0 ≤ chain d lam V k y) ∧ ∑ y, chain d lam V k y = 1) ∧
    ∀ K : ℕ, (∀ γ, 0 ≤ pathLaw d lam V K γ) ∧ (∑ γ, pathLaw d lam V K γ = 1) ∧
      ∀ (k : Fin (K + 1)) (y : V → Bool),
        (∑ γ ∈ Finset.univ.filter (fun γ : Fin (K + 1) → (V → Bool) => γ k = y),
          pathLaw d lam V K γ) = chain d lam V k y

/-- Proposition `prop:bound` (lines 153-158): for every finite set, every site of it and every
number of active particles at each site, the probability that the site is occupied after
stabilization is at most the threshold. -/
def OneSiteBound : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ (U : Finset (Site d)) (z : U) (h : U → ℕ),
    (∑ y ∈ Finset.univ.filter (fun y : U → Bool => y z = true), law (grid d lam U) h y)
      ≤ (rhoC d lam : ℝ)

/-- Theorem `th:main`, equation `eq:uniform` (lines 73-75):
`sup_k E |Y_k / n - min (k / n, zeta_c)| → 0`. Written with `ε`, so that no supremum of a real
family enters. -/
def HockeyMean : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, ∀ k : ℕ,
    ∑ y, chain d lam (vbox d L) k y * |frac y - curve d lam ((k : ℝ) / (L : ℝ) ^ d)| ≤ ε

/-- Theorem `th:main`, equation `eq:hockey` (lines 63-71): for every `t ≥ 0`,
`Y_{⌊t n⌋} / n → min (t, zeta_c)` in probability. -/
def HockeyProb : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ t : ℝ, 0 ≤ t → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun L : ℕ =>
      ∑ y ∈ Finset.univ.filter (fun y : vbox d L → Bool => ε < |frac y - curve d lam t|),
        chain d lam (vbox d L) ⌊t * (L : ℝ) ^ d⌋₊ y) atTop (𝓝 0)

open Classical in
/-- Theorem `th:main`, last assertion (lines 76-78): the convergence holds in probability in the
uniform norm on every bounded time interval `[0, T]`. The index `⌊t n⌋` of a time `t ≤ T` is at
most `⌊T n⌋`, so a trajectory of that length contains it. -/
def HockeyPath : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun L : ℕ =>
      ∑ γ ∈ Finset.univ.filter
          (fun γ : Fin (⌊T * (L : ℝ) ^ d⌋₊ + 1) → (vbox d L → Bool) =>
            ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧ ∃ j : Fin (⌊T * (L : ℝ) ^ d⌋₊ + 1),
              (j : ℕ) = ⌊t * (L : ℝ) ^ d⌋₊ ∧ ε < |frac (γ j) - curve d lam t|),
        pathLaw d lam (vbox d L) ⌊T * (L : ℝ) ^ d⌋₊ γ) atTop (𝓝 0)

/-- Lines 215-218, the Poisson formulation: stabilizing independent Poisson(`t`) numbers of active
particles on `V_L`, the retained density converges to `min (t, zeta_c)` in mean. -/
def HockeyPoisson : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ t : ℝ≥0,
    Tendsto (fun L : ℕ => ∑ y, mu d lam (vbox d L) t y * |frac y - curve d lam t|) atTop (𝓝 0)
```

`grid`, `law`, `addAt` and `Site` are those of [`arw-monotonicity`](../arw-monotonicity); `driven`, `mu`, `occ` and
`rhoC` are those of [`arw-density`](../arw-density).

## How the proof differs from the text

* The one-site bound (item 5) follows from monotonicity in the input and from the density theorem of `arw-density`: add
  one particle at every site, and the law is the wired law, whose one-site probabilities are at most `ρ_c`. The text
  mentions that the bound follows this way and gives a direct argument, which is not formalized.
* The mean number of particles after `⌊ρ_c L^d⌋` steps is bounded from below using Poisson input of mean below `ρ_c`,
  where almost nothing is lost (`lossBelow_holds` of `arw-density`), monotonicity in the number of steps and a variance
  bound for the Poisson number of particles. The text uses a result of Forien for input at `ρ_c` itself.
* The lemmas of the text which these two routes do not need are neither stated nor proved. Its proposition on finite
  comparisons is `inputMonotonicity` and `domainMonotonicity` of `arw-monotonicity`.

## What this does not say

* Nothing on the process in continuous time, and nothing on the equality of `rhoC` with its fixation threshold.
* No rate of convergence and no deviation bounds.
* Items 1 to 4 are on the boxes `{1, …, L}^d` only.
* Nothing is claimed for `lam = ∞`, for other jump laws, or for the torus.
* No claim of novelty is made.

## Relation to the literature

* The hockey-stick conjecture is Conjecture 17 of L. Levine and V. Silvestri, *Universality conjectures for activated
  random walk*, [arXiv:2306.01698](https://arxiv.org/abs/2306.01698). The curve `u ↦ min(u, ρ_c)` was proposed by
  Rolla, Sidoravicius and Zindy; see also Rolla's survey, section 1.3.
* Dimension one: C. Hoffman, T. Johnson and M. Junge, *The hockey-stick conjecture for activated random walk*,
  [arXiv:2411.02541](https://arxiv.org/abs/2411.02541), and N. Forien,
  [arXiv:2502.02579](https://arxiv.org/abs/2502.02579).
* Y. Shmalo, *The density and hockey-stick limits for activated random walk on lattice cubes*,
  [10.5281/zenodo.25160335](https://doi.org/10.5281/zenodo.25160335).

## Where to read

* `ArwHockey/Statements.lean`: the definitions and the statements.
* `ArwHockey/Root.lean`: the statements of the steps, and the proof that they give the theorem.
* `ArwHockey/OneSite.lean`, `ArwHockey/Below.lean`, `ArwHockey/Deficit.lean`: the two places where the route differs.
* [`ArwHockeyAudit/`](ArwHockeyAudit/README.md): the six statements restated using only Mathlib.
  `./scripts/run_comparators.sh` checks with [leanprover/comparator](https://github.com/leanprover/comparator) that the
  library proves them.

The theorems have no hypotheses beyond `d ≥ 1`, `λ > 0` and those written above. They use only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

## Libraries used

[`arw-density`](../arw-density), the folder beside this one, as a path requirement; it requires
[`arw-monotonicity`](../arw-monotonicity) in the same way. Mathlib at `065356127b1d`, and
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at commit
`22677ece398a7f064de9d76424a64e118ff97f79`.

## How this was made

The Lean code of this library was written with AI assistance, using models from Anthropic (Claude).
No person has read the argument, and no person has yet compared the Lean statements with the literature.

## Credit

The conjecture and the curve.

* L. Levine and V. Silvestri, *Universality conjectures for activated random walk*,
  [arXiv:2306.01698](https://arxiv.org/abs/2306.01698), Conjecture 17.
* L. T. Rolla, V. Sidoravicius and O. Zindy, *Universality and sharpness in activated random walks*, Ann. Henri
  Poincaré 20 (2019), 1823-1835.
* L. T. Rolla, *Activated random walks on Z^d*, Probab. Surv. 17 (2020), 478-544,
  [arXiv:1906.05037](https://arxiv.org/abs/1906.05037).
* R. Dickman, M. A. Muñoz, A. Vespignani and S. Zapperi, *Paths to self-organized criticality*, Braz. J. Phys. 30
  (2000), no. 1, 27-41.

Dimension one.

* C. Hoffman, T. Johnson and M. Junge, *The hockey-stick conjecture for activated random walk*, Proc. Amer. Math.
  Soc. 154 (2026), 3553-3566, [arXiv:2411.02541](https://arxiv.org/abs/2411.02541), and *The density conjecture for
  activated random walk*, [arXiv:2406.01731](https://arxiv.org/abs/2406.01731).
* N. Forien, *A new proof of superadditivity and of the density conjecture for Activated Random Walks on the line*,
  [arXiv:2502.02579](https://arxiv.org/abs/2502.02579).

The facts used from the libraries.

* The density theorem, and the two facts from Rolla's survey that it rests on: see the README of
  [`arw-density`](../arw-density), with L. T. Rolla and V. Sidoravicius, Invent. Math. 188 (2012), 127-150, and
  L. T. Rolla and L. Tournier, Ann. Inst. H. Poincaré Probab. Statist. 54 (2018), 938-951.
* Monotonicity and the limit: see the README of [`arw-monotonicity`](../arw-monotonicity), with the credit to
  M. Junge, T. Johnson, N. Forien, J. Richey and L. Levine and V. Silvestri.

## Build

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`.

From this folder:

```bash
lake exe cache get
lake build
python3 -I scripts/check_axioms.py
```

Apart from the intentional `sorry`s of `ArwHockeyAudit/Challenge.lean`, the files of this folder build without
warnings. The libraries it requires give three warnings, which are not changed here:
in `ArwMonotonicity/Sampling.lean` an unreferenced variable name, in `ArwMonotonicity/Root.lean` a deprecated lemma
name, and in `ArwMonotonicity/BeforeCone.lean` an unused simp argument.

## Licence

Apache 2.0, see `LICENSE`.
