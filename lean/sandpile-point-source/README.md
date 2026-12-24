# The ball and the odometer of the stochastic sandpile from a point source, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/sandpile-point-source.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/sandpile-point-source.yml)
[![Comparator](https://github.com/nitromannitol/ARW-Critical/actions/workflows/sandpile-point-source-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/sandpile-point-source-comparator.yml)

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee. It formalizes, from this text, the half of the main
theorem on the stochastic sandpile, in every dimension `d ≥ 2`:

> **AI-generated text, unverified.** *The point-source ball and odometer for activated random walk and the stochastic
> sandpile.* [PDF](../../results/06-point-source-shape/source.pdf),
> [source](../../results/06-point-source-shape/source.tex). Produced with AI agents run by A. Bou-Rabee. Version of
> 23 December 2026. Line numbers "l." below are those of `source.tex` at commit
> `3a349ca743da0fb055312cb5033cffef651ab37d`.

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder. The half of the theorem on activated
random walk is in [`arw-point-source`](../arw-point-source).

## The theorem

**The model.** The stochastic sandpile on `ℤ^d`. A site with at least two particles topples: two of its particles jump,
each independently to a uniformly chosen nearest neighbour. Here the system is read through stacks of directions, one
independent sequence of uniform directions at each site. Continuous time is not formalized.

Start `n` particles at the origin and let the system settle. Let `V_n` be the set made of the origin and of every site
to which a particle jumps, and `u_n(x)` the number of jumps made from `x`, two for each toppling. Let `ρ_c` be the
supremum of the Poisson means at which the sandpile started from independent Poisson numbers of particles makes, almost
surely, finitely many jumps from the origin. Let `ω_d` be the volume of the unit ball, `r = (ω_d ρ_c)^(−1/d)` and
`a_n = n^(1/d)`.

Let `d ≥ 2`. Then `0 < ρ_c ≤ 1`, and for every `n`, also `n = 0`, almost surely the set `V_n` is finite and `u_n` is
finite everywhere. Moreover:

* for every `ε` in `(0, 1)` there are `c > 0` and `C` such that for every `n ≥ 1`, with probability at least
  `1 − C e^(−c a_n)`, `V_n` contains the lattice ball of radius `a_n r (1−ε)^(1/d)` and lies in the lattice ball of
  radius `a_n r (1+ε)^(1/d)`;
* for every compact `K ⊂ ℝ^d` which does not contain `0` and every `δ > 0` there are `c > 0` and `C` such that for
  every `n ≥ 1`, with probability at least `1 − C e^(−c a_n)`,
  `|n^(−2/d) u_n(⌊a_n x⌋) − F(x)| ≤ δ` for all `x` in `K`.

Here `F(x) = (2/ω_d) ∫_{|x|}^{r} (t^(1−d) − t r^(−d)) dt` for `0 < |x| < r`, and `F(x) = 0` for `|x| ≥ r`.

## The statement in Lean

`MainSandpile` in [`SandpilePoint/Defs.lean`](SandpilePoint/Defs.lean);
[`SandpilePoint.mainSandpile_holds`](SandpilePoint/Main.lean) proves it, with no hypothesis.

```lean
def MainSandpile : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    0 < rhoCS d ∧ rhoCS d ≤ 1 ∧
      MainFor d (arrowMeasure d) (sVisited d) (fun n ins => sOdometer d (sSource d n ins)) (rhoCS d)
```

`MainFor`, `rhoCS`, `sVisited` and `sOdometer` are those of
[`ArwPoint/PointStatements.lean`](../arw-point-source/ArwPoint/PointStatements.lean). `mainSSM_holds` is the older
statement `MainSSM` of `arw-point-source`, whose premise `CFTPositive` the proof does not use. The bad events are
bounded in outer measure; no measurability is claimed. The value of `F` at `0` has no meaning and is not used.

The text takes the positivity of `ρ_c` from the literature. Here it follows from the lower bound `strictTwo_holds` of
[`critical-densities`](../critical-densities), and `ρ_c` is identified with the density of the driven sandpile by
`identSSM_holds` of the same folder.

## How the proof goes

1. At every site, write a list in which the entries number 0, 3, 6, … are sleep instructions and the other entries are
   the directions of the sandpile in order. Activated random walk on these lists has the same numbers of jumps and the
   same visited sites as the sandpile.
2. The proof of the half on activated random walk in [`arw-point-source`](../arw-point-source) is then repeated for the
   law of these lists, whose entries are independent but do not all have the same law. Where a statement of that proof
   asks for a sleep rate, it is taken equal to 1.
3. The steps without a counterpart in that folder are a bound for a pair of neighbouring sites, for the sites near the
   cluster, and the fact that the filling uses fresh directions.

## What of the text is formalized

Each step is a statement `X` of [`SandpilePoint/Pieces.lean`](SandpilePoint/Pieces.lean) which says that a conclusion
follows from named inputs; `X_holds` in the file of the same name proves it, and
[`SandpilePoint/Root.lean`](SandpilePoint/Root.lean) supplies the inputs. The files are in `SandpilePoint/`. The
statements are those for the woven lists and are not those of the text word for word.

| Text | Lean | File |
| --- | --- | --- |
| Theorem `t:main` (l.67-79), stochastic sandpile | `mainSandpile_holds` | `Main.lean` |
| the sandpile as activated random walk on woven lists (not in the text in this form) | `WovenMapPiece_holds`, `WovenLawPiece_holds`, `ReadBackPiece_holds`, `MainBackPiece_holds` | the files of the same names |
| the law of the entries (not in the text in this form) | `EntryIndepPiece_holds`, `FillFreshPiece_holds` | the files of the same names |
| `p:high` (l.667) | `HighWPiece_holds` | `HighWPiece.lean` |
| the facts about a model used for the growth of the odometer (l.904) | `ModelFactsPiece_holds` | `ModelFactsPiece.lean` |
| finite sets are stabilized (used for `p:killed_conv`) | `BoxFinitePiece_holds` | `BoxFinitePiece.lean` |
| `l:global_bound` (l.1078) | `GlobalBoundPiece_holds` | `GlobalBoundPiece.lean` |
| the noise of the directions of the point source (l.1106) | `ReadAzumaPiece_holds`, `GlobalNoisePiece_holds` | the files of the same names |
| `p:killed_conv` (l.1117) | `KilledBoxPiece_holds`, `KilledCompactPiece_holds`, `KilledPiece_holds` | the files of the same names |
| `l:pair` (l.985) and the mass balance before it | `CapBalancePiece_holds`, `CapPairPiece_holds` | the files of the same names |
| `p:empty_path` (l.1025) | `DKProbPiece_holds`, `CoverPiece_holds`, `PeierlsPiece_holds`, `EmptyPathPiece_holds` | the files of the same names |
| finite range (l.1072) | `FinitePiece_holds` | `FinitePiece.lean` |
| proof of the theorem (l.1174) | `SmallBallPiece_holds`, `NoCrossPiece_holds`, `MainPiece_holds` | the files of the same names |

The other statements which the proof uses, among them the concentration of the driven density and its identity with the
threshold, are theorems of the required libraries.

## What is not proved here

* Activity above `ρ_c`: `ρ_c` is defined as a supremum, and the statement does not say that for Poisson means above it
  the sandpile makes infinitely many jumps from the origin.
* Any process in continuous time. That `rhoCS` is the threshold of fixation of the continuous-time sandpile is not
  formalized.
* The identity of `ρ_c` with the density of the driven sandpile is not part of the statement here; it is
  `identSSM_holds` of [`critical-densities`](../critical-densities).
* Dimension one.
* No rate better than `exp(−c n^(1/d))`, and no values of `c` and `C`.
* No person has checked the text.

## Literature

The literature for the theorem and for the facts used about it is given in the README of
[`arw-point-source`](../arw-point-source#literature) and in the text.

## Where to read

* `SandpilePoint/Defs.lean`: the woven lists and the statement.
* `SandpilePoint/Pieces.lean`: the steps of the proof.
* `SandpilePoint/Root.lean`: how the steps give the theorem.
* [`SandpilePointAudit/`](SandpilePointAudit/README.md): the theorem restated using only Mathlib.
  `./scripts/run_comparators.sh` checks with [leanprover/comparator](https://github.com/leanprover/comparator) that the
  library proves it.

The theorem has no hypothesis beyond `d ≥ 2`. It uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Libraries used

[`critical-densities`](../critical-densities), the folder beside this one, as a path requirement; it requires
[`arw-point-source`](../arw-point-source), [`arw-thermodynamic`](../arw-thermodynamic), [`arw-stacks`](../arw-stacks),
[`arw-density`](../arw-density), [`arw-monotonicity`](../arw-monotonicity) and [`arw-paired-d1`](../arw-paired-d1).
Mathlib at `065356127b1d`.

## How this was made

The Lean code of this library was written with AI assistance, using models from Anthropic (Claude). No person has read
the argument, and no person has yet compared the Lean statements with the text or with the literature.

## Build

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`.

From this folder:

```bash
lake exe cache get
lake build SandpilePoint
python3 -I scripts/check_axioms.py
python3 -I scripts/check_pair.py
lake build SandpilePointAudit
```

## Licence

Apache 2.0, see `LICENSE`. See `NOTICE` for what is taken from other folders.
