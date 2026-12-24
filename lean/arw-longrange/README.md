# Long-range activated random walk: a survival threshold below one, and the critical density of a branching process

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-longrange.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-longrange.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-longrange-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-longrange-comparator.yml)

A Lean 4 formalization of results from two texts:

> **AI-generated text, unverified.** *Long-range seeded activated random walk: a survival threshold
> below one.* [PDF](../../supplementary/seeded-arw/below-one.pdf),
> [source](../../supplementary/seeded-arw/below-one.tex),
> [check file](../../supplementary/seeded-arw/below-one-check.md). Produced with AI agents run by
> A. Bou-Rabee. Version of 24 December 2026.

> **AI-generated text, unverified.** *Seeded activated random walk with power-law steps as the
> exponent tends to zero.* [PDF](../../results/11-long-range/longrange.pdf),
> [source](../../results/11-long-range/longrange.tex).

AI models wrote the two texts, and no person has verified their proofs. AI agents directed by Ahmed
Bou-Rabee wrote the Lean statements and proofs, and the Lean kernel checks every proof in this folder.

In activated random walk, particles on a lattice move at random, fall asleep when alone, and wake when
another particle arrives. Start one moving particle among sleeping ones and let it jump very far: its steps
have a power law with a small exponent. This folder proves that the activity can then go on forever at some
density of sleepers below one, in every dimension and for every sleep rate. It also expands the critical
density of a related branching process in powers of the exponent. Both theorems are proved without any
assumed result. The expansion is for the branching process only, **not** for the particle system.

## The theorems

### The particle system

Fix a dimension `d ≥ 1`, a sleep rate `λ > 0` and an exponent `α > 0`. A particle on `ℤ^d` is active or
asleep. An active particle does one of two things, again and again:

* with probability `s = λ/(1+λ)` it tries to fall asleep, which succeeds only if it is alone at its site;
* otherwise it jumps by a random vector `y ≠ 0` with probability `P(y) = ε |y|^(-d-α)`.

Here `|y|` is the Euclidean norm and `ε` is the constant that makes the probabilities add up to one. It is of
order `α` for small `α`. A sleeping particle becomes active when another particle arrives.

At the start there is one active particle at the origin, the seed. Every other site holds one sleeping
particle with probability `r`, independently, and is empty otherwise. The *survival probability* `θ_α(r)` is
the probability that infinitely many sites ever hold an active particle. The *survival threshold* is

```text
ρ_⋆(α) = inf { r ∈ [0,1] : θ_α(r) > 0 }.
```

**Theorem 1 (a threshold below one).** For every `d ≥ 1` and `λ > 0` there is `α₀ > 0` such that for every
`α ∈ (0, α₀]`

```text
ρ_⋆(α) < 1,   and   θ_α(r) > 0 for some r < 1.
```

### The branching process

The second text compares the particle system with a random tree. Each vertex of the tree is a visit to a site
of `ℤ^d`, and the vertices are processed generation by generation. Fix a depth `h ≥ 1`. A visit does this:

* It reads a bit `a`. This is the bit stored by the most recent earlier visit to the same site, among the
  visits in the subtree rooted at its ancestor `h` generations up. That ancestor is included, and near the
  root the subtree is the whole tree. If there is no such visit, `a` is `1` with probability `r`.
* It stores a fresh bit `b`, which is `1` with probability `s`.
* It has `1 + a − b` children, so at most two. Each child is a visit one random step of law `P` away.

The *critical density* `r_h(α)` is the infimum of the `r ∈ [0,1]` at which the expected number of vertices is
infinite.

**Theorem 2 (expansion of the critical density of the tree).** Fix `d ≥ 1`, `λ > 0` and `h ≥ 1`. As `α → 0`:

1. `r_h(α)` has an asymptotic expansion in powers of `α` to every order;
2. `r_h(α) = s + O(ε)`;
3. if `h ≥ 4`, then `r_h(α) = s + s(1−s) P^{*2}(0) + O(ε³)`, where `P^{*2}(0)` is the probability that two
   steps return to the starting point.

The coefficients and the constants may depend on `d`, `λ` and `h`. In item 1 the constant and the range of `α`
also depend on the order.

## The main theorems in Lean

| Result | Lean declaration | Statement | Proof |
|---|---|---|---|
| Theorem 1 | `ArwLongrange.Short.BelowOne_holds` | `BelowOneStatement` in [`Statements.lean`](LongRange/Statements.lean) | [`ShortClose.lean`](LongRange/ShortClose.lean) |
| Theorem 2 | `ArwLongrange.rCrit_expansion` | `RCritExpansionStatement` in [`RootExpansionStatement.lean`](LongRange/RootExpansionStatement.lean) | [`RootExpansion.lean`](LongRange/RootExpansion.lean) |
| `r_h` is the root used in the text | `ArwLongrange.rCrit_unique_zero` | with the theorem | [`RootUnique.lean`](LongRange/RootUnique.lean) |

```lean
def BelowOneStatement : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
    rhoStar d lam α < 1 ∧ ∃ r ∈ Set.Ico (0 : ℝ) 1, 0 < theta d lam α r

def RCritExpansionStatement : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 1 ≤ h →
    (∃ c : ℕ → ℝ, ∀ q : ℕ, 1 ≤ q → ∃ α₀ C : ℝ, 0 < α₀ ∧ 0 < C ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      |rCrit d lam α h - ∑ k ∈ Finset.range q, c k * α ^ k| ≤ C * α ^ q) ∧
    (∃ α₀ C : ℝ, 0 < α₀ ∧ 0 < C ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      |rCrit d lam α h - sOf lam| ≤ C * eps d α) ∧
    (4 ≤ h → ∃ α₀ C : ℝ, 0 < α₀ ∧ 0 < C ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      |rCrit d lam α h -
          (sOf lam + sOf lam * (1 - sOf lam) * ∑' x : Site d, stepP α x * stepP α (-x))|
        ≤ C * eps d α ^ 3)
```

**How to read them.** `lam` is `λ`, `sOf lam` is `s`, `stepP α` is the step law `P`, and `eps d α` is `ε`.
`theta`, `rhoStar` and `rCrit` are `θ_α`, `ρ_⋆` and `r_h`. The infimum of an empty set is `0` in Lean. The second
half of `BelowOneStatement` shows that the set in the definition of `ρ_⋆` is not empty, so this convention
plays no part there.

## All numbered results

The Lean proof of Theorem 1 follows *a survival threshold below one*. The files are in `LongRange/`. Each
theorem is in the file of the same name without `_holds`.

| Step of the text | Lean theorem | How Lean differs from the text |
|---|---|---|
| Lemma 1(a), (b), mass of the step law | `WalkMassPiece_holds` | proved for `α` in `(0, 1/4]`; shells of constant largest coordinate |
| Lemma 1(c), tail of the step law | `WalkTailPiece_holds` | proved for `α` in `(0, 1/4]`; cosets of `m ℤ^d` instead of dyadic shells |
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
| Lemma 14, all levels | inside `belowOne_of_shortPieces`, in `ShortRoot.lean` | |
| Lemma 15, the range is large | `RunOnePiece_holds`, `RunUpPiece_holds` | |
| Trials are measurable | `TrialMeasurablePiece_holds` | not a separate step in the text |
| Conclusion | `EndPiece_holds` | |

Theorem 2 is taken from *Seeded activated random walk with power-law steps as the exponent tends to zero*. Each
theorem `X_holds` is in the file `X.lean` of the folder named, unless a file is given.

| Step of the text | Lean theorem | Folder |
|---|---|---|
| Section 2, convolution powers of the step law | `WalkBoundPiece_holds` | `LongRange/Model/` |
| Section 3, the mean tree read off a process on states | `TreeMarkPiece_holds`, `TreeStatePiece_holds`, `TreeNewPiece_holds` | `LongRange/Tree/` |
| Section 3, the mean operator | `OperatorPiece_holds` | `LongRange/Tree/` |
| Section 3, the rank identities | `RankPiece_holds` | `LongRange/Tree/` |
| Lemma 3.1, the linear system | `SystemPiece_holds`, `LaurentPiece_holds` | `LongRange/Tree/` |
| Section 3, the expansion of `A_h` and its derivative | `ExpansionPiece_holds`, `DerivativePiece_holds` | `LongRange/Tree/` |
| Section 3, the zero of `A_h`; tori | `RootPiece_holds`, `TorusLimitPiece_holds` | `LongRange/Tree/` |
| Section 3, the eigenvalue near `1` | `SpectrumPiece_holds`, `GammaRootPiece_holds` | `LongRange/Tree/` |
| Section 3, the zero is the critical density | `CritPiece_holds` | `LongRange/Tree/` |
| Section 7, the second order | `WindowPiece_holds`, `TreeSecondPiece_holds`, `InterpolatePiece_holds`, `RootEnd_holds` | `LongRange/Ident/` |
| Section 8, sums over graphs, analytic in `α` | `EpsAnalyticPiece_holds`, `BridgelessPiece_holds`, `GraphAnalyticPiece_holds` | `LongRange/Taylor/` |
| Section 8, the expansion of `r_h` to every order | `MomentPiece_holds`, `TruncationPiece_holds`, `AnalyticApproxPiece_holds`, `RootExpansionPiece_holds` | `LongRange/Taylor/` |
| Section 8, the same, assembled | `RootSeries_holds` (`StageBClosed.lean`) | `LongRange/` |

## Differences from the texts

* **The definition of `r_h`.** The text defines `r_h` as the unique zero near `s` of a function `A_h` of the density,
  built from the mean operator of the branching process. Lean uses the infimum above. The two agree for small
  `α`: `rCrit_unique_zero` gives `ρ > 0` and `α₀ > 0` such that, for `α ∈ (0, α₀]`, the infimum is the only
  zero of `A_h` within `ρ` of `s`.
* **The depth.** The text takes `h ≥ 4`. Items 1 and 2 of Theorem 2 are proved here for `h ≥ 1`.
* **The route to Theorem 1.** The text on power-law steps also claims `ρ_⋆ < 1`, as part of its Theorem 1.1. The proof
  here is not the proof of that text. It uses repeated boxes and no expansion of the threshold.

## Scope

**Nothing is proved here on the expansion of the survival threshold `ρ_⋆`.** Theorem 2 is about the branching
process. Of the text on power-law steps only the bound `ρ_⋆ < 1` and the statements on `r_h` are formalized. In
particular, these claims of the text are not proved here:

* that `ρ_⋆` is within `O(ε^q)` of `r_h`;
* that `ρ_⋆ = s + s(1−s) P^{*2}(0) + O(ε³)`;
* that `ρ_⋆` has an expansion in powers of `α`;
* the bound on the mean number of visited sites below the threshold;
* anything of Theorem 1.2: survival just above the threshold and the tails near it.

`LongRange/Statements.lean` writes these claims down as definitions, and nothing in this folder proves them. They are
`LocalizationStatement`, `SecondOrderStatement`, `AllOrdersStatement`, `SusceptibilityStatement`, `MainStatement`,
`MeanFieldStatement`, `TailStatement`, `CriticalTailStatement`, `CriticalSurvivalStatement` and `ScaleStatement`.
(`MainStatement` is a conjunction, and `BelowOneStatement` is one of its parts.) Several files with names beginning
`StageB` also state steps toward the threshold as definitions. No theorem here proves those on the threshold.

Two more limits:

* The particle system is defined by a stack of random instructions at every site and by finite sequences of
  allowed moves. The process in continuous time is not formalized. No values are given for `α₀` or for the constants.
* The text [step](../../supplementary/seeded-arw/step.tex) treats the same model. For each fixed small `α` it claims
  exact asymptotics of the survival probability just above the threshold, of the critical tails and of the
  subcritical means. What it claims beyond the text on power-law steps is not formalized here.

## Checking the proofs

* The library contains no `sorry`, no `axiom` declaration and no `native_decide`.
* The theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
* `LongRangeAudit/` restates Theorems 1 and 2 with Mathlib as the only import.
  [leanprover/comparator](https://github.com/leanprover/comparator) checks that the library proves exactly these
  statements. `rCrit_unique_zero` is not part of this audit.
* The CI workflow builds the library without warnings and checks the axioms. The comparator workflow runs
  `scripts/run_comparators.sh`.
* No person has read the argument, and no person has yet compared the Lean statements with the texts or with the
  literature.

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
| `LongRange/ShortPieces.lean`, `ShortRoot.lean`, `ShortClose.lean` | the steps of the proof of Theorem 1 and how they fit together |
| `LongRange/Tree/`, `Ident/`, `Taylor/`, `Model/` | the proof of Theorem 2 |
| `LongRangeAudit/` | the two theorems restated using only Mathlib |
| `scripts/` | the checks run by the workflows |
| [`NOTICE.md`](NOTICE.md) | code taken or adapted from other libraries, with commits and licences |
| [`formalization.yaml`](formalization.yaml) | description of the formalization in a standard form |

Two short lemmas under `LongRange/Tree/` have the same or nearly the same text as lemmas of
[`arw-high-dimension`](../arw-high-dimension). They are copied and that folder is not imported, since it requires
further libraries. `NOTICE.md` lists them.

## Related results

Expansions or rates for critical points in other models, from their abstracts:

- N. Kawamoto, [arXiv:2306.13936](https://arxiv.org/abs/2306.13936): the rate at which the critical point of the
  self-avoiding walk with finite memory converges as the memory grows, for spread-out walks in dimensions above four.
- N. Kawamoto and A. Sakai, [arXiv:2205.09451](https://arxiv.org/abs/2205.09451): the critical points of spread-out
  lattice trees and lattice animals in dimensions above eight, to second order in the range.
- H. Kaufman and J. Meisel, [arXiv:2512.00720](https://arxiv.org/abs/2512.00720): the critical density of activated
  random walk as the sleep rate tends to zero or to infinity.

The following concern activated random walk with particles placed independently at a given density, which is not the
model with one active seed used here. From their abstracts:

- A. Asselah, N. Forien and A. Gaudillière, [arXiv:2210.04779](https://arxiv.org/abs/2210.04779): for simple random
  walk on `ℤ^d`, the critical density is less than one in every dimension and for every sleep rate.
- N. Forien and A. Gaudillière, [arXiv:2203.02476](https://arxiv.org/abs/2203.02476): the critical density on `ℤ^d` is
  less than one for a small sleep rate, in every dimension.
- L. Taggi, [arXiv:1712.05292](https://arxiv.org/abs/1712.05292): it is less than one for every sleep rate on `ℤ^d`
  with `d ≥ 3`, and on graphs where the walk is transient.
- A. Stauffer and L. Taggi, [arXiv:1512.02397](https://arxiv.org/abs/1512.02397): results on vertex-transitive graphs,
  among them that it is less than one for every sleep rate where simple random walk has positive speed.

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude), under the direction of
Ahmed Bou-Rabee. Every proof is checked by the Lean kernel. [`formalization.yaml`](formalization.yaml) records the tooling.

## Authors and citation

The Lean code is by Ahmed Bou-Rabee. The two texts are AI-generated and are cited as at the top of this page.

## License

Apache 2.0, see [`LICENSE`](LICENSE). See also [`NOTICE.md`](NOTICE.md).
