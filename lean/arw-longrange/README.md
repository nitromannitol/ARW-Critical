# Seeded activated random walk with power-law steps as the exponent tends to zero (Lean 4)

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-longrange.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-longrange.yml)
[![Comparator](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-longrange-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-longrange-comparator.yml)

> **AI-generated text, unverified.** *Seeded activated random walk with power-law steps as the
> exponent tends to zero.* [PDF](../../results/11-long-range/longrange.pdf),
> [source](../../results/11-long-range/longrange.tex). Both theorems of this text are formalized here.

> **AI-generated text, unverified.** *Long-range seeded activated random walk: a survival threshold
> below one.* [PDF](../../supplementary/seeded-arw/below-one.pdf),
> [source](../../supplementary/seeded-arw/below-one.tex),
> [check file](../../supplementary/seeded-arw/below-one-check.md). Produced with AI agents run by
> A. Bou-Rabee. Version of 24 December 2026. It gives the argument which Lean follows for the bound
> below one.

This folder studies activated random walk on `Z^d` with power-law jumps of small exponent `α`,
started from one active particle among sleeping particles. It proves in Lean 4 that the survival
threshold is below one and has an expansion in powers of `α` to every order. Just above the threshold
it proves the mean-field survival probability and tails, in limits where `α` tends to zero. No result
from the literature is assumed as a hypothesis.

AI models wrote the two texts, and no person has verified their proofs. AI agents directed by Ahmed
Bou-Rabee wrote the Lean statements and proofs, and the Lean kernel checks every proof in this
folder. The Lean code is by Ahmed Bou-Rabee.

## The setting

- Particles live on the sites of `Z^d`. Each particle is active or sleeping.
- An active particle jumps at rate 1. It jumps by `y ≠ 0` with probability `P(y) = ε|y|^(−d−α)`, where
  `|y|` is the Euclidean norm and `ε` is the constant which makes `P` a probability. For small `α`
  long jumps are likely.
- An active particle tries to fall asleep at the sleep rate `λ`. It succeeds only if it is alone at
  its site.
- A sleeping particle does not move. It wakes when another particle arrives at its site.
- At the start there is one active particle at `0`. Every other site holds one sleeping particle with
  probability `r`, the density, and is empty otherwise, independently of the other sites.
- `J` is the number of jumps ever made, and `R` is the number of sites which ever hold an active
  particle.
- The walk survives when `R` is infinite, and `θ_α(r)` is the probability of this.
- The threshold `ρ⋆` is the infimum of the densities `r` in `[0,1]` at which `θ_α(r) > 0`.

## The main theorems in Lean

Below, `s = λ/(1+λ)`, `u = 1 − s`, `P^{*2}(0)` is the probability that two jumps return to their start, and `r_h` is
the critical density of a branching process which looks back `h` generations. `P_r` and `E_r` are
taken at density `r`.

Every statement holds for all `d ≥ 1` and `λ > 0`. Every clause of Theorem 1.1 is for `α` in
`(0, α₀]`. The number `α₀ > 0` and the constant `C` are chosen before `α`. They depend on `d`, `λ`
and, where they occur, on `q`, `h` or the order of the expansion.

### Theorem 1.1

| Clause of the text | In Lean |
|---|---|
| `\|ρ⋆ − r_h\| ≤ C ε^q` for `q ≥ 4`, `h ≥ q` | `LocalizationStatement` |
| `ρ⋆ = s + s u P^{*2}(0) + O(ε³)` | `SecondOrderStatement` |
| `ρ⋆` has an expansion in powers of `α` to every order | `AllOrdersStatement` |
| `ρ⋆ < 1`, and some density below one has survival, for small `α` | `BelowOneStatement` |
| `(r_h − C ε^q − r) E_r[R] ≤ (1 + C ε)\|β\|` for `\|r − s\| ≤ 2ε` and `r < r_h − C ε^q` | `SusceptibilityStatement` |

In the last row, `β` is a finite nonzero set of active particles, with multiplicity, added to sleeping
particles of density `r` on all of `Z^d`. The constants do not depend on `β` or `r`. No value of an
expansion coefficient is stated.

### Theorem 1.2

"As `α` tends to zero" is stated along every sequence `α_m` tending to `0` from above.

| Clause of the text | In Lean |
|---|---|
| `θ_α(ρ⋆ + δ) ∼ δ/s` when `δ → 0` with `δ ≥ ε^k`, for `k > 0` | `MeanFieldStatement` |
| `√n P_r(X ≥ x n)` has the limit (1.3) of the text, for `x > 0`, for `X = J` and `X = R`, when `n → ∞` with `n ≤ ε^(−2k)`, `k > 0`, and `√n (r − ρ⋆) → a` | `TailStatement` |
| `√n P(J ≥ n) → (π λ)^(−1/2)` at `ρ⋆`, for `n → ∞` with `n ≤ ε^(−2k)`, `k > 0` | `CriticalTailStatement` |
| `θ_α(ρ⋆) = o(α^j)` for every `j > 0` | `CriticalSurvivalStatement` |

The limit in the second row is `tailLimit lam a x`:

```
max(a,0)/s + (√(u/s) / (2√π)) ∫_x^∞ t^(−3/2) exp(−a² t / (4 s u)) dt
```

### The final theorem

```lean
def MainStatement : Prop :=
  LocalizationStatement ∧ SecondOrderStatement ∧ AllOrdersStatement ∧ BelowOneStatement ∧
    SusceptibilityStatement

def ScaleStatement : Prop :=
  MeanFieldStatement ∧ TailStatement ∧ CriticalTailStatement ∧ CriticalSurvivalStatement

theorem mainAndScale_holds : MainStatement ∧ ScaleStatement
```

The statements are in [`LongRange/Statements.lean`](LongRange/Statements.lean), the theorem
`ArwLongrange.StageB.mainAndScale_holds` in [`LongRange/StageBMain.lean`](LongRange/StageBMain.lean).

### How to read the statements

- The process is given by stacks of instructions at the sites and legal topplings. An instruction is
  a sleep attempt with probability `s`, and otherwise a jump with law `P`.
- `law d lam α r` puts independent sleeping particles of density `r` and independent stacks.
- `J` is the supremum of the number of jumps over finite legal lists of topplings, started from one
  active particle at `0` with no sleeper there. `R` is the number of sites which hold an active
  particle under some such list. Both may be infinite.
- `theta d lam α r` is the probability that `R` is infinite, and `rhoStar d lam α` is the infimum of
  the `r` in `[0,1]` at which it is positive.
- `rCrit d lam α h` is `r_h`: the infimum of the densities at which the branching process has
  infinite expected size.

### The density `r_h`

The text defines `r_h` as the unique zero near `s` of a function `A_h(1)` of the density. The statements above use the
infimum. The theorem `rCrit_unique_zero` in [`LongRange/RootUnique.lean`](LongRange/RootUnique.lean) says that the two
agree for all small `α`.

In Lean the function is 0 by convention where the linear system behind it has no bounded solution. For all small `α`
the system has exactly one bounded solution at each density near `s`, at `r_h` too, by
[`SystemPiece_holds`](LongRange/Tree/SystemPiece.lean) and [`CritPiece_holds`](LongRange/Tree/CritPiece.lean), so the
zero is a true one.

The text calls `r_h` the branching critical density but gives no argument that the expected size is finite for densities
far below `s`; the proof of Theorem 1.1 was not seen to use it, and for the infimum of the Lean statements it is proved,
in `CritPiece_holds`.

The theorem `rCrit_expansion` in [`LongRange/RootExpansion.lean`](LongRange/RootExpansion.lean)
says more about `r_h` alone, for every depth `h ≥ 1`: it has an expansion in powers of `α` to every
order, and `r_h = s + O(ε)`. For `h ≥ 4` it also gives the second order.

## All numbered results

Numbers are those of [longrange.pdf](../../results/11-long-range/longrange.pdf). All files are in
`LongRange/`.

| Step of the text | Lean theorem | File |
|---|---|---|
| Section 2, the model and the walk | `ModelEnds_holds` | `Model/ModelEnds.lean` |
| Section 3, the rank identities | `RankEnd_holds` | `StageBClosed.lean` |
| Lemma 3.1, the linear system | `AugEnd_holds` | `StageBClosed.lean` |
| Section 3, the function `A_h` and its zero | `AhEnd_holds` | `StageBClosed.lean` |
| Section 4, scaling at `r_h` and survival above it | `SeedEnds_holds` | `StageBSeedClosed.lean` |
| Section 5, from stacks on a torus to the threshold stabilization | `BridgeEnd_holds` | `StageBBridgeClosed.lean` |
| Proposition 5.1, the release expansion | `Release.ReleaseBlock_holds` | `StageBReleaseClosed.lean` |
| Lemma 6.1, first bound | `FarFirstPiece_holds` | `Forest/FarFirstPiece.lean` |
| Lemma 6.1, second bound | `FarMiddlePiece_holds` | `Forest/FarMiddlePiece.lean` |
| Lemma 6.1, third bound | `FarThirdPiece_holds` | `Forest/FarThirdPiece.lean` |
| Lemma 6.1, one particle | `FarSinglePiece_holds` | `Forest/FarSinglePiece.lean` |
| Lemma 6.2, local rewards | `LocalPiece_holds` | `Forest/LocalPiece.lean` |
| Section 6, the combined bound | `CombinePiece_holds` | `Forest/CombinePiece.lean` |
| Section 7, second order of `r_h` and independence of `h` | `RootEnd_holds` | `Ident/RootEnd.lean` |
| Section 7, the constant of the combined bound | `SeedIdentEnd_holds` | `Ident/SeedIdentEnd.lean` |
| Section 7, the limits on tori | `LimitsEnd_holds` | `StageBLimitClosed.lean` |
| Section 7, the passage from `r_h` to `ρ⋆` | `TransferEnd_holds` | `StageBLimitClosed.lean` |
| Section 8, the expansion of `r_h` to every order | `RootSeries_holds` | `StageBClosed.lean` |

### The bound below one

`ρ⋆ < 1` is proved by repeated boxes, without the expansion. It is the theorem
`ArwLongrange.Short.BelowOne_holds` in [`LongRange/ShortClose.lean`](LongRange/ShortClose.lean), and
it follows the text `below-one`. All files of this table are in `LongRange/`, each theorem in the file
of the same name without `_holds`.

| Step of `below-one` | Lean theorem | How Lean differs from the text |
|---|---|---|
| Lemma 1(a), (b), mass of the step law | `WalkMassPiece_holds` | proved for `α` in `(0, 1/4]`; shells of constant largest coordinate |
| Lemma 1(c), tail of the step law | `WalkTailPiece_holds` | proved for `α` in `(0, 1/4]`; cosets of `m Z^d` instead of dyadic shells |
| Choice of `α₀` | `SmallPiece_holds` | |
| Lemma 2, splitting | `SplitPiece_holds` | |
| Lemma 3, the marks have the law of the model | `EnvPiece_holds` | |
| Lemma 4, where a jump lands | `LandPiece_holds`, `EntrancePiece_holds` | |
| Lemmas 5, 10, 11, adaptive reading, queue, binomial | `PotentialPiece_holds` | one lemma on a potential |
| Lemma 6, one arrival | `ArrivalPiece_holds`, `HitPiece_holds` | |
| Lemma 7(a), where the processed sites lie | `ConfineOnePiece_holds`, `ConfineUpPiece_holds` | |
| Lemma 7, trials are well defined | `LocalOnePiece_holds`, `LocalUpPiece_holds` | |
| Lemma 8, same law everywhere | none | not formalized as stated: the induction carries a lower bound for every central entrance |
| Lemma 9, growth | `GrowthPiece_holds` | |
| Lemma 12, level one | `SurvivePiece_holds`, `LevelOneCountPiece_holds` | |
| Lemma 13, one level up | `BoxesPiece_holds`, `BoxesCountPiece_holds` | |
| Lemma 14, all levels | inside `belowOne_of_shortPieces` | |
| Lemma 15, the range is large | `RunOnePiece_holds`, `RunUpPiece_holds` | |
| Trials are measurable | `TrialMeasurablePiece_holds` | not a separate step in the text |
| Conclusion | `EndPiece_holds` | |

## Corrections

These points of `longrange.tex` were found while formalizing it. No clause of Theorems 1.1 and 1.2
changes. The text is left as it is, and no person has checked this list.

| Place | Point |
|---|---|
| Lemma 3.1, statement | Lemma 3.1 should name the range of `(r,p)` and that `ε` is small. |
| Lemma 3.1, proof | In the proof of Lemma 3.1 the term `−cQMW/(νW)` should have a plus sign. No bound changes. |
| Section 3, after Lemma 3.1 | The limit along tori uses errors `(Cε)^j` with `C` independent of `j`. The proof of Lemma 3.1 gives this. |
| Section 4.1 | The facts `q_0 ≤ q_z` and `q_z → q_0` as `z → 0` are used and not stated. |
| Section 4.1 | The subsolution needs `B(V_*,V_*) = 0` where `W = 0`. |
| Section 4.1 | The identity `ν_0 W → u` is stated without a derivation. |
| Section 4.1 | The limit measure should be identified and has no atom at `x`. The step from `J` to `R` needs more than equal explorations. |
| Section 4.2 | That the walk built from box trials has the right law needs a proof. |
| Section 6, opening | The order in which jumps are delivered, and the variables which the stabilizations read, should be said. They end for `p < 1`. |
| Lemma 6.1, proof | "Discovered" must include the targets of all jumps made and not yet delivered. |
| Lemma 6.1, proof | The constant of the walk bound depends on the power `ℓ`. The bound `sup P^{*ℓ}` does not increase in `ℓ`, which suffices. |
| Section 6, after Lemma 6.2 | The combined bound holds for `p` in `[1/16,1)`, `\|r−s\| ≤ C₀ε²`, finitely many added particles and large tori. |
| Section 7 | The first clause needs the identity for the constant at `r = s`. |
| Section 7 | Several facts should be stated before use, among them uniformity in the torus size and monotonicity of `θ` in `r`. |
| Section 7 | Section 4 has to be applied with the exponent `k + 1`. |

## Scope

- Continuous time is not formalized. The process is given by stacks of instructions.
- Nothing is proved at a fixed `α > 0` as `δ → 0` or `n → ∞`: no exponents and no constants.
- Nothing is proved beyond scales polynomial in `1/ε`. There is no statement `θ_α(ρ⋆) = 0`, no joint
  law of `J` and `R`, and no explicit value of a constant.
- Below `ρ⋆`, apart from the tails of Theorem 1.2 in their window (where `a < 0`), there is only the
  upper bound of Theorem 1.1 on the mean range, for `r < r_h − C ε^q` and `|r − s| ≤ 2ε`.
- The text also uses that `ε` and `α` are of the same order. This is not part of the two statements.
- That `r_h` is the zero of `A_h` is not part of `MainStatement`. It is the separate theorem
  `rCrit_unique_zero`.
- Lean proves some steps in another way than the text, and the points above are supplied. No clause of
  the two theorems changes.
- No person has compared the Lean statements with the text.

The text [step](../../supplementary/seeded-arw/step.tex) of this repository treats the same model. For
each fixed small `α` it claims exact asymptotics above, at and below the threshold. Those claims at a
fixed `α` are not formalized here.

## Checking the proofs

The workflow `arw-longrange` fails on a `sorry`, an `axiom` declaration or a `native_decide` in `LongRange/`, and on
any warning there. It also checks that the theorems use no axiom beyond `propext`, `Classical.choice` and
`Quot.sound`. The workflow `arw-longrange-comparator` runs `lake comparator`. It compares the theorems with
restatements in `LongRangeAudit/` which import only Mathlib. No person has read the argument.

## Building

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib at `065356127b1dc0016f66b7283ce0ce2c4055aa55`. The library requires
[`arw-density`](../arw-density), the folder beside this one. From this folder:

```bash
lake exe cache get
lake build LongRange
python3 -I scripts/check_axioms.py
./scripts/run_comparators.sh
```

The last command needs `bubblewrap`.

## Repository layout

| Path | Content |
|---|---|
| `LongRange/Statements.lean` | the model, the branching process and the statements |
| `LongRange/StageBMain.lean` | the final theorem |
| `LongRange/Model/`, `Tree/`, `Taylor/` | the walk, the branching process and the expansion of `r_h` |
| `LongRange/Seed/` | Section 4 |
| `LongRange/Release/`, `StepOne/`, `Bridge/` | Section 5 |
| `LongRange/Forest/` | Section 6 |
| `LongRange/Ident/`, `Limit/` | Section 7 |
| `LongRange/ShortPieces.lean`, `ShortRoot.lean`, `ShortClose.lean` | the bound below one |
| `LongRangeAudit/` | the theorems restated using only Mathlib |
| `scripts/` | the checks run by the workflows |
| [`NOTICE.md`](NOTICE.md) | code taken or adapted from other libraries, with commits and licences |
| [`formalization.yaml`](formalization.yaml) | description of the formalization in a standard form |

Comments in the files cite lines of `longrange.tex`.

## Related results

Expansions or rates for critical points in other models, from their abstracts:

- N. Kawamoto, arXiv:2306.13936: the rate at which the critical point of the self-avoiding walk with
  finite memory converges as the memory grows, for spread-out walks in dimensions above four.
- N. Kawamoto and A. Sakai, arXiv:2205.09451: the critical points of spread-out lattice trees and
  lattice animals in dimensions above eight, to second order in the range.
- M. Junge, H. Kaufman and J. Meisel, arXiv:2509.10616: for nearest-neighbor activated random walk,
  the critical density tends to the sleep probability as the dimension grows, with the first-order
  correction.
- H. Kaufman and J. Meisel, arXiv:2512.00720: the critical density of activated random walk as the
  sleep rate tends to zero or to infinity.

The following concern activated random walk with particles placed independently at a given density,
which is not the model with one active seed used here. From their abstracts:

- A. Asselah, N. Forien and A. Gaudillière, arXiv:2210.04779: for simple random walk on `Z^d`, the
  critical density is less than one in every dimension and for every sleep rate.
- N. Forien and A. Gaudillière, arXiv:2203.02476: the critical density on `Z^d` is less than one for a
  small sleep rate, in every dimension.
- L. Taggi, arXiv:1712.05292: it is less than one for every sleep rate on `Z^d` with `d ≥ 3`, and on
  graphs where the walk is transient.
- A. Stauffer and L. Taggi, arXiv:1512.02397: results on vertex-transitive graphs, among them that it
  is less than one for every sleep rate where simple random walk has positive speed.

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude), under the direction of
Ahmed Bou-Rabee. Every proof is checked by the Lean kernel. [`formalization.yaml`](formalization.yaml) records the tooling.

## Authors and citation

The Lean code is by Ahmed Bou-Rabee. The two texts are AI-generated and are cited as at the top of this page.

## License

Apache 2.0, see [`LICENSE`](LICENSE). See also [`NOTICE.md`](NOTICE.md).
