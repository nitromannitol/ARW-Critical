# Activated random walk from a point source: the radial gap, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-excursions.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-excursions.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-excursions-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-excursions-comparator.yml)

A Lean 4 formalization, with Mathlib, of the main theorem of this text:

> **AI-generated text, unverified.** *A logarithmic lower bound on the radial gap for activated random walk from a point
> source.* Produced with AI agents run by A. Bou-Rabee. Version of 15 December 2026.
> [PDF](../../supplementary/point-source/excursions.pdf) ·
> [source](../../supplementary/point-source/excursions.tex)

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

Start `n` particles at the origin of `ℤ^d`. They jump at random, fall asleep when alone, and wake each other, until all
of them sleep. The set of visited sites is close to a ball. The theorem says that its boundary is not too smooth: the
largest and the smallest distance from the origin to the boundary differ by at least a constant times `log n`, with
probability tending to one. Nothing is assumed beyond dimension `d ≥ 2` and a positive sleep rate.

The question is [entry 1 of `CONJECTURES.md`](../../CONJECTURES.md#1-fluctuations-of-the-point-source-shape-disproved-in-dimensions-three-and-higher-open-in-dimension-two), posed by
Ahmed Bou-Rabee: are the fluctuations of this set of the same order as for internal DLA?

## The theorem

**The model.** This is activated random walk. An active particle jumps to a uniformly chosen nearest neighbor at rate 1.
When it is alone on its site, it also falls asleep at rate `λ > 0`. A sleeping particle does not move, and it wakes when
another particle arrives. Here `n` active particles start at the origin.

**The randomness and the visited set.** Lean uses an equivalent description without a clock. Every site carries an
independent sequence of instructions, each a sleep attempt or a jump, and a site with an active particle uses its next
instruction. The odometer counts the instructions used at each site until every particle sleeps. The visited set `A` is
the set of sites where it is not zero.

**The threshold.** For `s ≥ 0` put independent Poisson numbers of active particles of mean `s` on the sites of the box
`[−k, k]^d` and let the system settle, with particles removed when they leave the box. The threshold `ρ_c` is the
supremum of the `s` for which the number of instructions used at the origin is tight in `k`.

**The radii.** Let `ω_d` be the volume of the unit ball, and let `F` be the set `A` together with the finite components
of its complement, that is, `A` with its holes filled. Write `|x|` for the Euclidean norm, and put

* `R = max_{x ∈ A} |x|`, the outer radius;
* `I(D) = min_{x ∉ D} |x|`, the inner radius of a set `D`;
* `v(D) = (#D / ω_d)^{1/d}`, the radius of the ball with the volume of `D`;
* `r = (n / (ρ_c ω_d))^{1/d}`, the radius of the ball of volume `n/ρ_c`.

**The constants.** For a unit vector `u` let `a(u) > 0` solve `(1/d) Σ_i cosh(a(u) u_i) = 1 + λ`, and let `b = 1/a`.
Let `b̄` be the average of `b` over the unit sphere, and let `b_* = 1 / arcosh(1 + dλ)`, the value of `b` at the
coordinate vectors.

Let `d ≥ 2` and `λ > 0`. Then `0 < ρ_c ≤ 1`, and there are `c > 0`, `C` and `n_0` such that for every `n ≥ n_0`, with
probability at least `1 − exp(−c (log n)^3)`:

1. **Inner radius.** `R − I(A) ≥ R − I(F) ≥ (d−1) b_* log r − C log log r`.
2. **Volume radius.** `R − v(A) ≥ R − v(F) ≥ (d−1) b̄ log r − C log log r`.
3. The same two bounds hold with `R` in place of `r` on the right.

So the gap between the outer and the inner radius is at least of order `log n`, also after all holes are filled.

## The main theorems in Lean

The statement is `PointSourceGapStatement` in [`ArwExcursions/Statements.lean`](ArwExcursions/Statements.lean), in the
namespace `ArwExcursions`. The proof is `pointSourceGap_holds` in [`ArwExcursions/Main.lean`](ArwExcursions/Main.lean).

| Theorem 1 of the text | Part of the Lean statement |
| --- | --- |
| item 1, inner radius | the bounds of `Good` with `inRad` and `Real.log r` |
| item 2, volume radius | the bounds of `Good` with `volRad` and `Real.log r` |
| item 3, with `R` in place of `r` | the last two bounds of `Good` |
| the probability of failure | the last inequality of `PointSourceGapStatement` |

```lean
def Good (C : ℝ) (n : ℕ) (ins : Site d → ℕ → Instr d) : Prop :=
  let A := visited d n ins
  let F := filled d A
  let r : ℝ := ((n : ℝ) / ((rhoC d lam : ℝ) * ballVol d)) ^ ((d : ℝ)⁻¹)
  let R := outRad d A
  A.Finite ∧ F.Finite ∧
  R - inRad d F ≤ R - inRad d A ∧ R - volRad d F ≤ R - volRad d A ∧
  (d - 1) * bStar d lam * Real.log r - C * Real.log (Real.log r) ≤ R - inRad d F ∧
  (d - 1) * bBar d lam * Real.log r - C * Real.log (Real.log r) ≤ R - volRad d F ∧
  (d - 1) * bStar d lam * Real.log R - C * Real.log (Real.log R) ≤ R - inRad d F ∧
  (d - 1) * bBar d lam * Real.log R - C * Real.log (Real.log R) ≤ R - volRad d F
```

```lean
def PointSourceGapStatement : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam →
    0 < rhoC d lam ∧ rhoC d lam ≤ 1 ∧
    ∃ c : ℝ, 0 < c ∧ ∃ (C : ℝ) (n0 : ℕ), ∀ n : ℕ, n0 ≤ n →
      instrMeasure d lam {ins | ¬ Good d lam C n ins}
        ≤ ENNReal.ofReal (Real.exp (-c * (Real.log n) ^ 3))
```

How to read the statement:

* `instrMeasure d lam` is the law of the instructions, and `visited d n ins` is `A`.
* `filled`, `outRad`, `inRad` and `volRad` are `F`, `R`, `I` and `v`, and `ballVol d` is `ω_d`.
* `bStar` and `bBar` are `b_*` and `b̄`, and `rhoC` is `ρ_c`.
* The bound is on the outer measure of the set where `Good` fails. No measurability is claimed.
* That `A` and `F` are finite is part of `Good`, since the radii mean nothing otherwise.

The definitions `visited`, `instrMeasure` and `ballVol` are in [`PointSource.lean`](PointSource.lean). The definitions
`rhoC` and `odometer` are in [`arw-density`](../arw-density).

## All numbered results

The text has two numbered statements. The other rows are steps of its proof. All names are in the namespace
`ArwExcursions`. An asterisk marks a theorem that takes other statements of this table as hypotheses. All of these are
proved, and `ArwExcursions/Main.lean` supplies them.

| Text | Lean declaration | Content |
| --- | --- | --- |
| Theorem 1 | `pointSourceGap_holds` | the main theorem |
| Lemma 2 | `shell_holds`* | many visited sites in a thin shell inside the outer radius are unlikely. Lean has every real radius and `d ≥ 1` |
| step, instructions | `run_holds` | the next unused instruction is independent of the past of a run |
| step, runs | `runLink_holds` | a run is a legal sequence of topplings |
| step, least action | `leastAction_holds` | a legal sequence that ends without active particles gives the odometer |
| step, finitely many particles | `stabilizes_holds`* | almost surely `A` and the odometer are finite, and `A` has at least `n` sites |
| step, the rate `a` | `rateRoot_holds` | `a` is positive and bounded on the unit sphere, and `b` is integrable there |
| step, the function `b` | `rateLipschitz_holds` | `b` is Lipschitz on the unit sphere and equals `b_*` at the coordinate vectors |
| step, the constants | `rateFacts_holds` | `b_*` and `b̄` are positive |
| step, few visits | `fewVisits_holds`* | outside a small probability the shell contains few visited sites |
| step, filling the holes | `fill_holds`* | filling the holes multiplies the number of visited sites in the shell by at most `C log m`, for large outer radius `m` of the shell |
| step, volume radius | `volume_holds`* | the bound on `R − v(F)` |
| step, inner radius | `inner_holds`* | the bound on `R − I(F)` |
| step, conclusion | `deterministic_holds`* | few visited sites in the shell imply both bounds, for large `n` |

## Scope

What the theorem does not cover:

* The process in continuous time is not constructed. The text speaks of the fixation threshold for the system on `ℤ^d`
  in continuous time. **That this number equals `rhoC` is read off the literature and is not formalized.** The source is
  L. T. Rolla, [arXiv:1906.05037](https://arxiv.org/abs/1906.05037), Theorem 2.7 with Corollary 2.8, and Theorem 2.13.
* There is no upper bound on the gap.
* The short proof of the logarithmic gap with a smaller constant, which opens the second section of the text, is not
  formalized on its own.
* That `b_*` is the maximum of `b` is neither stated nor used.
* The conjecture in `CONJECTURES.md` expected the order `√(log r)` in dimensions three and higher. That item 1 disproves
  this order is not stated in Lean. In dimension two the order of the gap is open.
* The theorem checked is the one stated above, and not every remark of the text. No claim of novelty is made.

Where the proof differs from the text:

* **Visits to the shell** (`ArwExcursions/Shell.lean`). The text bounds the chance of leaving the ball during a trial by
  an exponential martingale, and multiplies one factor for each trial. The martingale is stopped when the particle
  sleeps or crosses a level.
* The Lean proof uses one potential instead. It is the exponential of `s` times the number of reached shell sites,
  times, while a trial is running, a function of the starting site and the present site of its particle. It is zero once
  a reached site leaves the ball. Its mean does not increase at any single instruction.
* **Union over the radius.** The union over the radius `m` is bounded by comparison with `Σ m⁻²`. The text groups the
  terms dyadically.
* **Inner radius.** The text compares volumes over a cap around a coordinate vector. The Lean proof counts lattice
  points of the same layer over the same cap.
* **Unit cubes.** The cubes around the sites are half open, so that the cubes of a finite set of `N` sites have volume
  exactly `N`.
* **Stabilization** (`ArwExcursions/Stabilizes.lean`). That finitely many particles stabilize, which the text cites from
  Rolla's survey, is proved here. So is the form of least action that is used.

Relation to the literature:

* L. T. Rolla, *Activated random walks on Z^d*, Probab. Surv. 17 (2020), 478-544,
  [arXiv:1906.05037](https://arxiv.org/abs/1906.05037): the site-wise representation, least action and abelianness,
  and `0 < ρ_c ≤ 1`.
* R. Dickman, L. T. Rolla and V. Sidoravicius, *Activated random walkers: facts, conjectures and challenges*,
  J. Stat. Phys. 138 (2010), 126-142, [arXiv:0910.2725](https://arxiv.org/abs/0910.2725): the sleep rule.
* L. Levine and V. Silvestri, *Universality conjectures for activated random walk*, Probab. Surv. 21 (2024), 1-27,
  [arXiv:2306.01698](https://arxiv.org/abs/2306.01698): the point source and the ball of volume `n/ρ_c`.
* For internal DLA the upper bounds are of order `log r` in the plane and `√(log r)` above it: D. Jerison, L. Levine and
  S. Sheffield, [arXiv:1010.2483](https://arxiv.org/abs/1010.2483) and
  [arXiv:1012.3453](https://arxiv.org/abs/1012.3453); A. Asselah and A. Gaudillière,
  [arXiv:1011.4592](https://arxiv.org/abs/1011.4592). Lower bounds for internal DLA:
  [arXiv:1111.4233](https://arxiv.org/abs/1111.4233).
* The bibliography of the text has the full list. The credit for the facts used from the libraries is in the READMEs of
  [`arw-density`](../arw-density/README.md) and [`arw-monotonicity`](../arw-monotonicity/README.md).

## Checking the proofs

* The library contains no `sorry`. The theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`;
  `scripts/check_axioms.py` checks this.
* [`ArwExcursionsAudit/`](ArwExcursionsAudit/README.md) restates the theorem using only Mathlib, together with the fact
  that `instrMeasure` is a probability law. Its file `Challenge.lean` contains two intentional `sorry`s, in place of the
  two proofs.
* `./scripts/run_comparators.sh` checks with [leanprover/comparator](https://github.com/leanprover/comparator) that the
  library proves these restated theorems. The workflow behind the second badge runs it.
* The workflow behind the first badge builds the library, scans it for forbidden tokens and checks the axioms.
* No person has read the argument, and no person has yet compared the Lean statements with the literature.

## Building

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`. From this folder:

```bash
lake exe cache get
lake build
python3 -I scripts/check_axioms.py
```

The folder `arw-density` is a path requirement. It requires `arw-monotonicity` in the same way. The other dependency is
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at commit
`22677ece398a7f064de9d76424a64e118ff97f79`.

Apart from the intentional `sorry`s, the files of this folder build without warnings. The library `arw-monotonicity`
gives three: an unreferenced variable name in `ArwMonotonicity/Sampling.lean`, a deprecated lemma name in
`ArwMonotonicity/Root.lean`, and an unused simp argument in `ArwMonotonicity/BeforeCone.lean`.

## Repository layout

* `PointSource.lean`: the point source, the instructions and the visited set.
* `ArwExcursions/Statements.lean`: the definitions and the theorem.
* `ArwExcursions/Root.lean`: the steps give the theorem.
* `ArwExcursions/Main.lean`: the theorem without hypotheses.
* `ArwExcursions/Shell.lean`: the probability estimate, few visits to the shell.
* `ArwExcursions/GeometryFill.lean`, `GeometryVolume.lean`, `GeometryInner.lean`: from few visits to the two radii.
* `ArwExcursionsAudit/`: the theorem restated over Mathlib, for the comparator.
* `scripts/`: the checks named above.

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude), under the direction of Ahmed
Bou-Rabee. Every proof is checked by the Lean kernel.

## Authors and citation

The Lean code is by Ahmed Bou-Rabee. The text is AI-generated and unverified, as said at the top. To cite the
formalization, give this folder of the repository [ARW-Critical](https://github.com/nitromannitol/ARW-Critical) and the
commit.

## License

Apache 2.0, see [`LICENSE`](LICENSE).
