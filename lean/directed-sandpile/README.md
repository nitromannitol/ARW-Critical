# Convergence of directed sandpiles

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/directed-sandpile.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/directed-sandpile.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/directed-sandpile-comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/directed-sandpile-comparator.yml)

> **AI-generated text, unverified.** *Convergence of directed sandpiles.*
> Produced with AI agents run by A. Bou-Rabee. Version of 23 December 2026.
> [PDF](../../supplementary/abelian-sandpile/directed-limit.pdf) ·
> [source](../../supplementary/abelian-sandpile/directed-limit.tex) ·
> [file of AI readings](../../supplementary/abelian-sandpile/directed-limit-check.md), which is not a verification

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

Drop `n` chips at one point of a random landscape of chips, in `d` space dimensions and one time dimension. Every site
with too many chips passes them on to its neighbours, always one step forward in time. Suppose that the landscape is
stationary, ergodic and bounded, with at most `2d − 1` chips at every site. This folder contains a Lean 4 proof that the
result then has a nonrandom shape after rescaling, as `n` grows. The limit is the least solution of a parabolic obstacle
problem. Nothing is assumed from the literature.

## The theorem

**The model.** Points are `(t, x)`, with a time `t` in `ℤ` and a place `x` in `ℤ^d`. A site with more than `2d` chips
*topples*: it loses `2d + 1` chips, one goes to `(t+1, x)`, and one goes to each `(t+1, y)` with `y` a neighbour of `x`.

**The start.** The *background* `η(t, x)` is a random integer at every site, possibly negative. To it we add `n` chips
at the origin, and we let the sites with `t ≥ 0` topple. The *odometer* `v_n(t, x)` is the number of times that `(t, x)`
topples, and `s_n(t, x)` is the number of chips left there at the end.

**The scaling.** Let `Φ_n` be the odometer of the linear problem, in which chips can be divided and there is no
background: `n/(2d+1)` times the probability that a random walk is at `x` at time `t`. The steps of the walk are uniform
on `0` and the `2d` unit vectors. Put `R_n = n^{1/(d+2)}`. Space is rescaled by `R_n` and time by `R_n²`:

```
w̄_n(t, x) = (v_n − Φ_n)(⌊R_n² t⌋, ⌊R_n x⌋) / R_n²,        s̄_n(t, x) = s_n(⌊R_n² t⌋, ⌊R_n x⌋).
```

The rescaled `Φ_n` converge to an explicit function `Φ`, a multiple of the heat kernel.

**The constraint.** A set `Σ` of pairs `(M, h)`, with `M` a real symmetric `d × d` matrix and `h` a real number, is
*monotone* if lowering `M` or raising `h` never leads out of it. For a function `v` the condition
`(D²v, ∂_t v) ∈ Σ` is a parabolic differential inequality. It is meant in the viscosity sense: it is tested with smooth
functions that touch `v` from below.

**Theorem 1.1.** Let `d ≥ 1`. Suppose that the background is stationary and ergodic under all translations of
`ℤ × ℤ^d`, and that its values lie between two constants `ηmin` and `ηmax` with `ηmax ≤ 2d − 1`. Then there are a
nonrandom closed monotone set `Σ̄` and a nonrandom continuous function `w̄` on `[0, ∞) × ℝ^d` without the origin, such
that:

1. Almost surely `w̄_n → w̄`, uniformly on every compact set that does not contain the origin.
2. `w̄` is the least continuous function `w` with these three properties: `w ≥ −Φ`;
   `(D²(w+Φ), ∂_t(w+Φ)) ∈ Σ̄` for `t > 0`; and the lower limit of `w` at the origin is at least 0.
3. Where `t > 0` and `w̄ + Φ > 0`, the pair `(D²(w̄+Φ), ∂_t(w̄+Φ))` lies on the boundary of `Σ̄`.
4. Almost surely `s̄_n → s̄` weakly-*, where `s̄ = (Δ − (2d+1)∂_t) w̄ + E η(0,0)` in the sense of distributions.

The function `w̄ + Φ` is the limit of the rescaled odometers. The three properties in part 2 are the *obstacle problem*.

**Example 1.2.** The theorem asks for at most `2d − 1` chips at every site. If `2d` chips are allowed, a limit need not
be the least solution. The example has `d = 1`. Its background takes the values 0, 1 and 2, is periodic, and is shifted
by a uniform random vector. Almost surely, subsequences of `w̄_n` converge, every such limit solves the obstacle
problem of part 2, and none is the least solution. Here part 2 is meant with the set `Σ̄` of the text, which is defined
for this background too.

**Related results.** The text follows the method of Armstrong and Smart (2014) for elliptic equations in nondivergence
form, which Lin and Smart (2015) extended to parabolic equations. For undirected sandpiles with a random background the
method was used by A. Bou-Rabee, *Convergence of the random Abelian sandpile*, Ann. Probab. 49 (2021), 3168–3196. For
undirected sandpiles started from `n` chips at the origin, convergence is due to W. Pegden and C. K. Smart, *Convergence
of the Abelian sandpile*, Duke Math. J. 162 (2013), 627–642.

## The main theorems in Lean

The statements are in [`DirectedSandpile/Statements.lean`](DirectedSandpile/Statements.lean), and the theorems are in
[`DirectedSandpile/Root.lean`](DirectedSandpile/Root.lean).

| Result | Lean statement | Lean theorem |
| --- | --- | --- |
| Theorem 1.1, with some closed monotone set | `MainTheorem` | `DirectedSandpile.mainTheorem` |
| Theorem 1.1, with the set `Σ̄` that the text defines | `MainTheoremSigma` | `DirectedSandpile.mainTheoremSigma` |
| Theorem 1.1, for a random field on any probability space | `MainTheoremField` | `DirectedSandpile.mainTheoremField` |
| Example 1.2 | `CriticalExample` | `DirectedSandpile.criticalExample` |
| The lemma on the two densities of slopes | (stated with the theorem) | `DirectedSandpile.notBoth` |

The last line is the lemma on which the definition of `Σ̄` rests. For a pair `(M, h)` and a number `s`, the text defines
two densities. Both measure how much a function can bend away from the quadratic function given by `(M, h)` and `s`: the
first is for subsolutions of the toppling equation, the second for supersolutions. For `s₀ < s₁`, the first density
vanishes at `s₁` or the second vanishes at `s₀`.

The first statement is

```lean
/-- **Theorem 1.1.** -/
def MainTheorem : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (P : Measure (Config d)) (ηmin ηmax : ℤ), Hyp P ηmin ηmax →
    ηmax ≤ 2 * (d : ℤ) - 1 →
    ∃ (S : Set (SymMat d × ℝ)) (w s : ℝ × Rd d → ℝ),
      IsClosed S ∧ MonotoneConstraint S ∧ ContinuousOn w (Dom d) ∧
      Measurable s ∧ (∃ C : ℝ, ∀ z, |s z| ≤ C) ∧
      -- (i)
      (∀ᵐ η ∂P, ConvergesLocally η id w) ∧
      -- (ii)
      Obstacle S w ∧
      (∀ w' : ℝ × Rd d → ℝ, ContinuousOn w' (Dom d) → Obstacle S w' →
        ∀ z ∈ Dom d, w z ≤ w' z) ∧
      -- (iii)
      (InSet S {z | 0 < z.1 ∧ 0 < w z + Phi z} (fun z => w z + Phi z) ∧
        OffInterior S {z | 0 < z.1 ∧ 0 < w z + Phi z} (fun z => w z + Phi z)) ∧
      -- (iv)
      (∀ᵐ η ∂P, WeakStar (sbar η) s) ∧
      SolvesDistribution s w (∫ η, (η 0 : ℝ) ∂P)
```

The names in it stand for the following.

| Lean | Meaning |
| --- | --- |
| `Config d` | Backgrounds: functions from `ℤ × ℤ^d` to `ℤ`. |
| `Hyp P ηmin ηmax` | `P` is the law of a stationary ergodic background with values in `[ηmin, ηmax]`. |
| `SymMat d`, `Rd d` | Real symmetric `d × d` matrices, and `ℝ^d` with the Euclidean norm. |
| `Dom d` | `[0, ∞) × ℝ^d` without the origin. |
| `ConvergesLocally η id w` | `w̄_n → w` uniformly on compact subsets of `Dom d`, for the background `η`. |
| `Obstacle S w` | The three properties in part 2, with `S` in place of `Σ̄`. |
| `InSet S U v` | `(D²v, ∂_t v) ∈ S` in `U`, in the viscosity sense. |
| `OffInterior S U v` | Smooth functions that touch `v` from above have their pair outside the interior of `S`. With `InSet`, this is the boundary condition of part 3. |
| `Phi`, `sbar η` | The function `Φ`, and the sequence `s̄_n`. |
| `WeakStar` | Weak-* convergence in `L^∞((0, ∞) × ℝ^d)`. |
| `SolvesDistribution s w m` | `s = (Δ − (2d+1)∂_t) w + m` in the sense of distributions for `t > 0`. |

How to read the statements, where they differ from the text:

- **The background.** `MainTheorem` and `MainTheoremSigma` speak of the law `P` of the background.
  `MainTheoremField` speaks of a random field on any probability space. The text allows `ηmax ≤ 2d` throughout; in Lean
  the bound on `ηmax` stands in each theorem and not in `Hyp`.
- **Negative times.** `v_n` and `s_n` are defined on all of `ℤ × ℤ^d`, with `v_n = 0` at negative times. `Φ` is set to 0
  for `t ≤ 0`.
- **Test functions.** They are smooth on the open set in question. The matrix of second derivatives is symmetrised,
  which changes nothing for smooth functions.
- **The limit `s̄`.** It is a measurable function bounded by a constant.
- **The densities.** Lean defines them as upper limits of expected means over the boxes `(0, k²] × (0, k]^d`. The text
  takes the almost sure limit over any box. Lean also proves that the two agree.
- **The set `Σ̄`.** It is the set of pairs `(M, h)` with `F̄(M, h) ≤ 0`, where `F̄(M, h)` is the infimum of the numbers
  `s` at which the first density vanishes. Lean proves that this infimum is not a default value.
- **The lemma on the two densities.** Lean puts no upper limit on `ηmax` here, so it says more than the text.
- **Example 1.2.** Lean says in addition that `Σ̄` does not contain every pair, and that convergent subsequences exist.

## Scope

- **Backgrounds with `ηmax = 2d`.** Convergence is not formalized in this case. The text leaves it open.
- **Two facts about `Σ̄`.** It is not formalized that `(0, 0)` lies in `Σ̄`, nor that the boundary of `Σ̄` is the set
  where `F̄ = 0`. Neither is used later.
- **Lemmas of the text.** They are formalized in the forms that the theorems use. Some are narrower than in the text:
  - the contact lemma is for one box, where the text allows several;
  - a killed walk takes the place of the stopped walk in one estimate;
  - the linear Dirichlet problem is shown to have a solution, and the exit estimate for the walk has `>` for `≥`;
  - one inequality of the maximum principle is stated on its own, and the other forms where they are used;
  - the compactness lemmas are on compact sets away from the origin and state no modulus of continuity for the limit;
  - the lemma on good points gives smooth test functions, not polynomials;
  - in the example the comparison function is a supersolution, not a solution;
  - the lemma that fixes one event of full probability keeps the flat inequalities, not the limits.
- **Comparison with the text.** No person has compared the Lean statements with the text.

## Checking the proofs

- **No `sorry`.** The library `DirectedSandpile` has none. The four in
  [`DirectedSandpileAudit/Challenge.lean`](DirectedSandpileAudit/Challenge.lean) are intentional: that file states the
  theorems without proof.
- **Standard axioms only.** [`scripts/check_axioms.py`](scripts/check_axioms.py) fails if a theorem of the library uses
  an axiom other than `propext`, `Classical.choice` and `Quot.sound`.
- **Theorems from the literature.** Those that are used are proved in Lean. Among them are Aleksandrov's theorem on
  second derivatives of convex functions and the ergodic theorem of Akcoglu and Krengel.
- **Independent check of the statements.** The folder [`DirectedSandpileAudit/`](DirectedSandpileAudit/README.md)
  restates Theorem 1.1, in its three forms, and Example 1.2 on Mathlib alone.
  [leanprover/comparator](https://github.com/leanprover/comparator) checks that the library proves these statements. The
  lemma on the two densities is not part of this check.
- **Extreme cases.** [`DirectedSandpile/Tests.lean`](DirectedSandpile/Tests.lean) proves that every constant background
  satisfies `Hyp`, and that no continuous function satisfies the constraint if `Σ` is empty.
- **Continuous integration.** The **CI** workflow builds the library, allows no warning and checks the axioms. The
  **Comparator audit** workflow runs the comparator.

## Building

Install [elan](https://github.com/leanprover/elan). The toolchain is Lean
`leanprover/lean4:v4.35.0-rc2`, pinned in [`lean-toolchain`](lean-toolchain). The libraries are pinned in
[`lakefile.toml`](lakefile.toml) and [`lake-manifest.json`](lake-manifest.json). In this folder, run

```bash
lake exe cache get                    # prebuilt Mathlib
lake build                            # the library
python3 -I scripts/check_axioms.py    # the axioms of every theorem
./scripts/run_comparators.sh          # the comparator; needs bubblewrap
```

| Library | Commit |
| --- | --- |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | `065356127b1d` |
| [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) | `0b1a0e62b55d` |
| [Random-Abelian-Sandpile](https://github.com/nitromannitol/Random-Abelian-Sandpile) | `2b5dd9ac523d` |

## Repository layout

| File | Contents |
| --- | --- |
| [`Statements.lean`](DirectedSandpile/Statements.lean) | The model, the set `Σ̄` and the statements. |
| [`Root.lean`](DirectedSandpile/Root.lean) | The theorems of the table above. |
| [`Defs.lean`](DirectedSandpile/Defs.lean), [`FbarDefs.lean`](DirectedSandpile/FbarDefs.lean), [`NotBothDefs.lean`](DirectedSandpile/NotBothDefs.lean) | Definitions used by the lemmas, among them the second density. |
| [`Proofs/`](DirectedSandpile/Proofs) | The lemmas. Those on the model, the walk and the slopes hold in every dimension and can be imported on their own. |
| [`Tests.lean`](DirectedSandpile/Tests.lean) | The extreme cases. |
| [`DirectedSandpileAudit/`](DirectedSandpileAudit/README.md) | The statements on Mathlib alone, and the comparator setup. |

## How this was built

The Lean code was written with AI assistance, under the direction of Ahmed Bou-Rabee. Every proof is checked by the Lean
kernel.

## Authors and citation

The author of the Lean code is Ahmed Bou-Rabee; to cite it, use [`CITATION.cff`](CITATION.cff). To cite the text, use the
form at the top of this page: it is an AI-generated text, not a paper by Bou-Rabee.

## License

Apache 2.0, see [`LICENSE`](LICENSE). The libraries, their commits and their licences are listed in [`NOTICE`](NOTICE).
