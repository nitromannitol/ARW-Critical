# A divisible sandpile on a lattice cone

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/cone-stabilizability.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/cone-stabilizability.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/cone-stabilizability-comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/cone-stabilizability-comparator.yml)

> **AI-generated text, unverified.** *A sharp stabilizability threshold for a divisible sandpile on a lattice cone.*
> Produced with AI agents run by A. Bou-Rabee. Version of 25 September 2026.
> [PDF](../../supplementary/abelian-sandpile/cone-stabilizability.pdf) ·
> [source](../../supplementary/abelian-sandpile/cone-stabilizability.tex) ·
> [report of a reader](../../supplementary/abelian-sandpile/cone-stabilizability-check.md)

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

Put the same mass `m > 1` on every site of a cone in the square lattice, and let every site pass its mass above 1 to its
neighbours. If the cone is narrow, the excess escapes through the sides and all masses settle at or below 1. If the cone
is wide, they never do. This folder contains a Lean 4 proof of the exact threshold between the two cases. It includes the
part about cones of a conjecture of Levine, Murugan, Peres and Ugurcan. Nothing is assumed from the literature.

## The theorem

**The model.** Put a mass `s(z)`, a real number, on every site `z` of the square lattice `ℤ²`. A site *topples* by
sending mass to its four neighbours, in equal parts. The *odometer* `u(z)` is the total that `z` has sent to each
neighbour. So the mass at `z` afterwards is `s(z) + Δu(z)`, where `Δu(z)` is the sum of `u(w) − u(z)` over the four
neighbours `w` of `z`.

**Stabilizing.** A *toppling procedure* lets the sites topple in any order and any number of times. The configuration `s`
*stabilizes* if some procedure has a finite odometer at every site and leaves mass at most 1 at every site.

A finite total mass spreads out and stabilizes. Mass `m > 1` on every site of `ℤ²` does not stabilize, because the excess
has nowhere to go. A cone lies between these cases.

**Theorem 1.** Let `a > 0` and `m > 0`. Put mass `m` on every site of the cone `{(x, y) : y ≥ a |x|}` and no mass
elsewhere. This configuration stabilizes exactly when

```
m ≤ 1,    or    m > 1 and a ≥ m + √(m² − 1).
```

A larger `a` means a narrower cone. At equality the configuration stabilizes. For `m = 2` the condition is
`a ≥ 2 + √3`, that is, an angle of at most 15 degrees between the axis and each side.

**The conjecture.** L. Levine, M. Murugan, Y. Peres and B. E. Ugurcan, *The divisible sandpile at critical density*,
Ann. Henri Poincaré 17 (2016), 1677–1711 ([arXiv:1501.07258](https://arxiv.org/abs/1501.07258)), study the cone
`{(x, y) : x ≥ 0, |y| ≤ b x}` with `0 < b ≤ 1`. In their form the threshold is

```
2 m b / (1 + b²) ≤ 1.
```

Their Lemma 6.3 says that this condition is sufficient, and their Conjecture 6.4 says that it is necessary. Both
directions are proved here for cones. The other part of the conjecture is about mass on a half-line, and it is **not**
proved here.

**Equivalent forms.** For every configuration `s` of real masses, each of the following holds exactly when `s`
stabilizes.

- Some function `u ≥ 0` satisfies `s + Δu ≤ 1` at every site. The text uses this as its definition.
- *Parallel toppling* has a bounded odometer at every site. In parallel toppling, every site sends its whole excess
  above 1 in every round.
- Some *legal* procedure stabilizes `s`. A procedure is legal if no site sends more than its excess above 1.

## The main theorems in Lean

The statements are in [`ConeSandpile/Statements.lean`](ConeSandpile/Statements.lean). The theorem `cone_main` in
[`ConeSandpile/Main.lean`](ConeSandpile/Main.lean) proves all six.

| Result | Lean statement | Content |
| --- | --- | --- |
| Theorem 1 | `ConeTheorem` | Mass `m` on `{y ≥ a \|x\|}` stabilizes if and only if `m ≤ 1`, or `m > 1` and `a ≥ m + √(m² − 1)`. |
| Theorem 1, last sentence | `ConeTheoremTwo` | Mass 2 stabilizes if and only if `a ≥ 2 + √3`. |
| Lemma 6.3 and Conjecture 6.4 of Levine, Murugan, Peres and Ugurcan, for cones | `PaperConeHalf` | Mass `m` on `{x ≥ 0, \|y\| ≤ b x}`, `0 < b ≤ 1`, stabilizes if and only if `2 m b / (1 + b²) ≤ 1`. |
| First equivalent form | `SupersolutionCriterion` | `s` stabilizes if and only if some `u ≥ 0` has `s + Δu ≤ 1`. |
| Second equivalent form | `ParallelCriterion` | `s` stabilizes if and only if the odometer of parallel toppling is bounded at every site. |
| Third equivalent form | `LegalCriterion` | `s` stabilizes if and only if a legal procedure stabilizes it. |

The main statement and the configuration in it are

```lean
/-- Theorem 1 of the text: mass `m` on `C_a = {y ≥ a |x|}` and 0 elsewhere. -/
noncomputable def coneConfig (a m : ℝ) : Site → ℝ :=
  fun z => if a * |(z.1 : ℝ)| ≤ (z.2 : ℝ) then m else 0

/-- Theorem 1 of the text (`thm:main`), with LMPU's definition of "stabilizes". -/
def ConeTheorem : Prop :=
  ∀ a m : ℝ, 0 < a → 0 < m →
    (Stabilizes (coneConfig a m) ↔ m ≤ 1 ∨ (1 < m ∧ m + Real.sqrt (m ^ 2 - 1) ≤ a))
```

How to read them: `Site` is `ℤ × ℤ`, and `z.1`, `z.2` are the two coordinates of `z`. LMPU stands for Levine, Murugan,
Peres and Ugurcan. `Stabilizes` is their definition by toppling procedures (Definitions 2.1 and 2.4). There the times of
the topplings form a closed, well-ordered set of nonnegative real numbers, so infinitely many topplings may come before
a given one. The definition does not ask that a procedure be legal; by the third equivalent form this makes no
difference.

## Scope

- **The half-line.** Nothing is proved about mass on a half-line. This is the other part of Conjecture 6.4, and the
  second sentence of Lemma 6.3.
- **Other theorems of the text.** Theorems 2 and 3 of the text are not formalized. Theorem 2 says that for finite cones
  the rescaled odometers converge to the solution of an obstacle problem. Theorem 3 is an obstruction for configurations
  with a given limit in each direction.
- **Lattice and cones.** Only the square lattice is treated, and only cones with vertex at the origin whose axis is a
  coordinate axis.
- **The proof is not that of the text.** Lean checks the theorem, not the lemmas of the text.
  - For narrow cones, Lean writes down one function `u` at the critical slope and checks `u ≥ 0` and `s + Δu ≤ 1` at
    every site. A narrower cone carries less mass, so the same `u` serves it.
  - For wide cones, the text uses a reflected random walk, its heat kernel and a local limit theorem. Lean uses none of
    these. It sums `s + Δu ≤ 1` by parts against explicit finitely supported functions that are subharmonic outside one
    fixed finite set. This bounds a sum which, taken row by row, grows like a logarithm: a contradiction. This argument
    is not in the text, and no person has read it.

## Checking the proofs

- **No `sorry`.** The library `ConeSandpile` has none. The six in
  [`ConeSandpileAudit/Challenge.lean`](ConeSandpileAudit/Challenge.lean) are intentional: that file states the theorems
  without proof.
- **Standard axioms only.** [`scripts/check_axioms.py`](scripts/check_axioms.py) fails if a theorem of the library uses
  an axiom other than `propext`, `Classical.choice` and `Quot.sound`.
- **Independent check of the statements.** The folder [`ConeSandpileAudit/`](ConeSandpileAudit/README.md) restates the
  six theorems, with every definition they use, on Mathlib alone.
  [leanprover/comparator](https://github.com/leanprover/comparator) checks that the library proves these statements. To
  read what is claimed, that file and [`Vocabulary/Cone.lean`](ConeSandpileAudit/Vocabulary/Cone.lean) are enough.
- **Continuous integration.** The **CI** workflow builds the library, allows no warning and checks the axioms. The
  **Comparator audit** workflow runs the comparator.

## Building

Install [elan](https://github.com/leanprover/elan). The toolchain is Lean
`leanprover/lean4:v4.35.0-rc2`, pinned in [`lean-toolchain`](lean-toolchain). The only library used is Mathlib, at commit
`065356127b1d`, pinned in [`lakefile.toml`](lakefile.toml). In this folder, run

```bash
lake exe cache get                    # prebuilt Mathlib
lake build                            # the library
python3 -I scripts/check_axioms.py    # the axioms of every theorem
./scripts/run_comparators.sh          # the comparator; needs bubblewrap
```

## Repository layout

| File | Contents |
| --- | --- |
| [`ConeSandpile/Statements.lean`](ConeSandpile/Statements.lean) | The definitions and the six statements. |
| [`ConeSandpile/Main.lean`](ConeSandpile/Main.lean) | The theorem `cone_main`. |
| [`ConeSandpile/Root.lean`](ConeSandpile/Root.lean) | How the six statements follow from the intermediate ones. |
| [`Procedure.lean`](ConeSandpile/Procedure.lean), [`Parallel.lean`](ConeSandpile/Parallel.lean) | The equivalent forms of "stabilizes". |
| [`Barrier.lean`](ConeSandpile/Barrier.lean) | Narrow cones: the function `u` at the critical slope. |
| [`Subharm.lean`](ConeSandpile/Subharm.lean), [`Parts.lean`](ConeSandpile/Parts.lean), [`Row.lean`](ConeSandpile/Row.lean), [`Sum.lean`](ConeSandpile/Sum.lean) | Wide cones: the test function, summation by parts and the sum over rows. |
| [`Swap.lean`](ConeSandpile/Swap.lean) | The cone of Levine, Murugan, Peres and Ugurcan. |
| [`ConeSandpileAudit/`](ConeSandpileAudit/README.md) | The six statements on Mathlib alone, and the comparator setup. |

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude), under the direction of Ahmed
Bou-Rabee. Every proof is checked by the Lean kernel. No person has read the argument, and no person has yet compared the
Lean statements with the literature.

## Authors and citation

The author of the Lean code is Ahmed Bou-Rabee. To cite the text, use the form at the top of this page: it is an
AI-generated text, not a paper by Bou-Rabee.

The conjecture, Lemma 6.3 and the definitions of toppling procedures are due to L. Levine, M. Murugan, Y. Peres and
B. E. Ugurcan, *The divisible sandpile at critical density*, Ann. Henri Poincaré 17 (2016), 1677–1711
([arXiv:1501.07258](https://arxiv.org/abs/1501.07258)). The statements here were compared with version 2 on arXiv.

## License

Apache 2.0, see [`LICENSE`](LICENSE).
