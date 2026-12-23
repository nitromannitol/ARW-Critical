# A divisible sandpile on a lattice cone

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/cone-stabilizability.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/cone-stabilizability.yml) [![Comparator](https://github.com/nitromannitol/ARW-Critical/actions/workflows/cone-stabilizability-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/cone-stabilizability-comparator.yml)

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee.

> **AI-generated text, unverified.** *A sharp stabilizability threshold for a divisible sandpile on a lattice cone.*
> Version of 25 September 2026. [PDF](../../supplementary/abelian-sandpile/cone-stabilizability.pdf) ·
> [source](../../supplementary/abelian-sandpile/cone-stabilizability.tex) ·
> [report of a reader](../../supplementary/abelian-sandpile/cone-stabilizability-check.md)

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

## The model

Put a mass `s(z) ≥ 0` on every site `z` of the square lattice `ℤ²`. A site with mass larger than 1 may *topple*: it
sends some or all of its excess over 1, in four equal parts, to its neighbours. The *odometer* `u(z)` records how much
`z` has sent to each neighbour, so the mass at `z` afterwards is `s(z) + Δu(z)`, where `Δu(z)` is the sum of
`u(w) − u(z)` over the four neighbours `w` of `z`. The configuration `s` **stabilizes** if the sites can topple in such
a way that every odometer stays finite and every mass ends at most 1.

A finite amount of mass spreads out and stabilizes. Infinitely much mass may have nowhere to go: mass `m > 1` on every
site of `ℤ²` does not stabilize. A cone is in between, since the excess can leave it through the sides. The question is
how narrow the cone must be.

## The theorem

Put mass `m` on every site of the cone `{(x, y) : y ≥ a |x|}` and no mass elsewhere, with `a, m > 0`. This
configuration stabilizes exactly when

```
m ≤ 1,    or    m > 1 and a ≥ m + √(m² − 1).
```

For mass 2 the threshold is `a ≥ 2 + √3`. At equality the configuration stabilizes.

Levine, Murugan, Peres and Ugurcan study the cone `{x ≥ 0, |y| ≤ b x}` with `b ∈ (0, 1]`. In their form the threshold
is `2 m b / (1 + b²) ≤ 1`. That this condition suffices is their Lemma 6.3; that it is necessary is the part of their
Conjecture 6.4 about the cone. The other part of the conjecture, about mass on a half-line, is **not** proved here.

## The statements in Lean

All are in [`ConeSandpile/Statements.lean`](ConeSandpile/Statements.lean), and all are proved by `cone_main` in
[`ConeSandpile/Main.lean`](ConeSandpile/Main.lean).

| Statement | What it says |
| --- | --- |
| `SupersolutionCriterion` | `s` stabilizes if and only if some `u ≥ 0` has `s + Δu ≤ 1`. |
| `ParallelCriterion` | `s` stabilizes if and only if the odometer of parallel toppling stays bounded at every site. |
| `LegalCriterion` | Asking that no site sends more than its excess does not change which `s` stabilize. |
| `ConeTheorem` | The theorem above, for the cone `{y ≥ a \|x\|}`. |
| `ConeTheoremTwo` | Mass 2 stabilizes if and only if `a ≥ 2 + √3`. |
| `PaperConeHalf` | For the cone `{x ≥ 0, \|y\| ≤ b x}`, `b ∈ (0, 1]`: stabilizes if and only if `2 m b / (1 + b²) ≤ 1`. |

The main one reads

```lean
def ConeTheorem : Prop :=
  ∀ a m : ℝ, 0 < a → 0 < m →
    (Stabilizes (coneConfig a m) ↔ m ≤ 1 ∨ (1 < m ∧ m + Real.sqrt (m ^ 2 - 1) ≤ a))
```

`Stabilizes` is the definition of Levine, Murugan, Peres and Ugurcan by toppling procedures (their Definitions 2.1 and
2.4). The text defines stabilizable as the existence of `u ≥ 0` with `s + Δu ≤ 1`; `SupersolutionCriterion` says that
the two agree.

## How the proof differs from the text

The theorem is checked, not the lemmas of the text.

* **If the cone is narrow enough.** Lean writes down one function `u` at the critical slope `a = m + √(m² − 1)`, built
  from squares of positive parts of linear functions, and checks `u ≥ 0` and `s + Δu ≤ 1` site by site. Narrower
  cones carry less mass, so the same `u` serves them.
* **If the cone is too wide.** The text uses a random walk reflected in the sides of a quarter plane, its heat kernel
  and a local limit theorem. Lean uses none of these. It takes the test function
  `G = P · max(N⁻² + 20 N⁻³ − c, 0)` on `{y > |x|}`, where `P = y² − x²` and `N = x² + y²`. The Laplacian of `G` is
  nonnegative except on a finite set which does not depend on `c`. Summation by parts then bounds the sum of
  `G (s − 1)` uniformly in `c` if some `u ≥ 0` has `s + Δu ≤ 1`, while below the threshold the same sum, taken row by
  row, is at least a positive multiple of `log (1/c)` minus a constant, for `c = 1/(16 M⁴)` with `M = 1, 2, …`. This argument is not in the text, and no person has read it.

## What this does not say

* Nothing about mass on a half-line (the other part of Conjecture 6.4, and the second sentence of Lemma 6.3).
* Theorem 2 of the text (finite cones: the rescaled odometers converge to the solution of an obstacle problem) and
  Theorem 3 (an obstruction for configurations with a given limit in each direction) are not formalized.
* Only the square lattice, and only cones with vertex at the origin whose axis is a coordinate axis.

## Where to read

| File | Contents |
| --- | --- |
| [`ConeSandpile/Statements.lean`](ConeSandpile/Statements.lean) | The definitions and the six statements. |
| [`ConeSandpile/Main.lean`](ConeSandpile/Main.lean) | `cone_main`, which proves all six. |
| [`ConeSandpile/Root.lean`](ConeSandpile/Root.lean) | How they follow from eight intermediate statements. |
| `Procedure.lean`, `Parallel.lean` | The equivalent forms of "stabilizes". |
| `Barrier.lean` | The function `u` at the critical slope. |
| `Subharm.lean`, `Parts.lean`, `Row.lean`, `Sum.lean` | The test function, summation by parts and the sum over rows. |
| `Swap.lean` | The cone of Levine, Murugan, Peres and Ugurcan. |
| [`ConeSandpileAudit/`](ConeSandpileAudit/README.md) | The six statements restated on Mathlib alone, and the comparator setup. |

The only library used is Mathlib.

## How this was made

The Lean code of this library was written with AI assistance, using models from Anthropic (Claude). No person has read
the argument, and no person has yet compared the Lean statements with the literature.

## Credit

The conjecture, Lemma 6.3 and the definitions of toppling procedures are due to L. Levine, M. Murugan, Y. Peres and
B. E. Ugurcan, *The divisible sandpile at critical density*, Ann. Henri Poincaré 17 (2016), 1677–1711
([arXiv:1501.07258](https://arxiv.org/abs/1501.07258)). The statements here were compared with version 2 on arXiv.

## Build

```
lake exe cache get
lake build
python3 -I scripts/check_axioms.py
```

## Licence

Apache 2.0, see [`LICENSE`](LICENSE).
