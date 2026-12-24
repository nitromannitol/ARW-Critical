# Fluctuations of the stationary driven odometer on a line, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-interface.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-interface.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-interface-comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-interface-comparator.yml)

> **AI-generated text, unverified.** *Fluctuations of the stationary driven odometer on a line.*
> [PDF](../../results/08-driven-odometer-on-a-line/interface.pdf),
> [source](../../results/08-driven-odometer-on-a-line/interface.tex). Produced with AI agents run by A. Bou-Rabee.
> Version of 13 December 2026.

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

Particles of activated random walk are added one at a time to an interval of `n` sites whose two ends absorb them. After
`n` additions, count the jumps made from each site. This library proves that these counts have a simple mean, a central
limit theorem at every site, and an explicit Gaussian limit as a random function on `[0, 1]`. The fluctuations are of
order `n^(3/2)` in the bulk. The theorem holds at every sleep rate `λ > 0` and assumes nothing else.

The theorem covers Theorem 1.2 of the text, and Theorem 1.3 without two of its statements, which [Scope](#scope) names.

## The theorem

**The model.** In activated random walk every particle is active or asleep. An active particle jumps at rate 1 to a
uniformly chosen neighbour. When it is alone on its site, it also falls asleep at rate `λ > 0`. A sleeping particle does
not move, and it wakes when another particle arrives. Here the sites are `1, …, n`, and particles that jump to `0` or to
`n + 1` disappear.

**The driven chain.** Add one active particle at a uniformly chosen site, and let the system run until every particle
sleeps or is gone. Repeating this gives a Markov chain on the sets of sleeping particles, with one stationary law.

**The odometer.** Start from the stationary law and make `n` such additions, at independent uniform sites. Let `u_i` be
the total number of jumps made from site `i`. Write

* `L = n + 1`, `m_i = i (L − i)` and `s_i = min(i, L − i)`;
* `G_ij = 2 min(i, j) (L − max(i, j)) / L`, and `a_ij = 2·1{j < i} + 1{j = i} − 2i/L`;
* `H_j` for the number of additions at `j`, and `M_j` for the jumps from `j` to the right minus those to the left.

The *remainder* is what is left of the odometer after its mean and two explicit noise terms are subtracted:

```
R_i = (u_i − m_i) − Σ_j G_ij (H_j − 1) − Σ_j a_ij M_j,        D_k = R_(k+1) − R_k.
```

**The exponent.** Let `β` in `(0, 1/2)` be an exponent for which the number of sleeping particles in an interval of `m`
sites deviates from its mean density times `m` by order `m^β`, with exponential tails. Theorem 1.1 of the text says that
there is one. It is proved in [`arw-hyperuniformity-d1`](../arw-hyperuniformity-d1). It concerns a conjecture of L. Levine
and V. Silvestri on small number fluctuations in dimension one.

**Theorem.** Let `λ > 0`.

1. *Finite runs.* Almost surely all `n` stabilizations end.
2. *Mean.* `E u_i = m_i`.
3. *Variance.* Uniformly in `1 ≤ i ≤ n`,
   `Var u_i = (4/L − 1/n) m_i² − m_i + O((m_i²/n) n^(−(1/2 − β)))`.
4. *Central limit theorem.* For every sequence of sites `1 ≤ i(n) ≤ n`, `(u_i − m_i) / √(Var u_i)` converges in
   distribution to a standard normal variable.
5. *Fixed site.* For fixed `i ≥ 1`, `Var u_i / n` converges to `3i² − i`.
6. *Remainder.* For every `p ≥ 1` there is `C` such that `‖D_l − D_k‖_p ≤ C (l − k)^β` for `0 ≤ k < l ≤ n`, and
   `‖R_i‖_p ≤ C s_i n^β` for `1 ≤ i ≤ n`.
7. *Profile.* Interpolate `(u_i − m_i) / n^(3/2)` linearly between the points `i/L` of `[0, 1]`. The resulting random
   function converges in law to

   ```
   2 P ( ∫_0^· √(t(1−t)) dW(t) − ∫_0^· B(t) dt ),        (P f)(x) = f(x) − x f(1),
   ```

   where `W` is a Brownian motion and `B` an independent Brownian bridge. The convergence holds uniformly, and in the
   little Hölder space of every exponent `γ < 1/2`. That space is the closure of the smooth functions in the `γ`-Hölder
   norm. The limit at `x` is centred with variance `3x²(1−x)²`. Almost surely it is `1/2`-Hölder on no nontrivial
   interval.
8. *Exponent.* An exponent `β` as in 3 and 6 exists.

## The main theorems in Lean

| Text | Lean declaration | File |
| --- | --- | --- |
| Theorem 1.2, and Theorem 1.3 in part | `ArwInterface.finalStatement : FinalStatement` | [`ArwInterface/Closed.lean`](ArwInterface/Closed.lean) |

The statement is in [`ArwInterface/Final.lean`](ArwInterface/Final.lean):

```lean
def FinalStatement : Prop :=
  Terminates ∧ MeanStatement ∧ VarStatement ∧ CLTStatement ∧ FixedSiteStatement ∧ RemStatement ∧
    ProfileStatement ∧ ∀ lam : ℝ, 0 < lam → ∃ β : ℝ, Exponent lam β
```

Its parts, in the order of the list above:

| Part | Lean definition | File |
| --- | --- | --- |
| 1 | `Terminates` | [`ArwInterface/Model.lean`](ArwInterface/Model.lean) |
| 2 | `MeanStatement` | [`ArwInterface/Statements.lean`](ArwInterface/Statements.lean) |
| 3 | `VarStatement` | [`ArwInterface/Statements.lean`](ArwInterface/Statements.lean) |
| 4 | `CLTStatement` | [`ArwInterface/Statements.lean`](ArwInterface/Statements.lean) |
| 5 | `FixedSiteStatement` | [`ArwInterface/Statements.lean`](ArwInterface/Statements.lean) |
| 6 | `RemStatement` | [`ArwInterface/Statements.lean`](ArwInterface/Statements.lean) |
| 7 | `ProfileStatement` | [`ArwInterface/Root.lean`](ArwInterface/Root.lean), with [`ArwInterface/Limit.lean`](ArwInterface/Limit.lean) |
| 8 | `Exponent` | [`ArwInterface/Facts.lean`](ArwInterface/Facts.lean) |

For example, the mean and the variance read:

```lean
def MeanStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ n i : ℕ, i ≤ n + 1 →
    Integrable (fun ω => (modelU n i ω : ℝ)) (sampleLaw lam n) ∧
      ∫ ω, (modelU n i ω : ℝ) ∂sampleLaw lam n = m n i

def VarStatement : Prop :=
  ∀ lam β : ℝ, 0 < lam → Exponent lam β → ∃ C : ℝ, ∀ n : ℕ, ∀ i ∈ Finset.Icc 1 n,
    MemLp (fun ω => (modelU n i ω : ℝ)) 2 (sampleLaw lam n) ∧
      |variance (fun ω => (modelU n i ω : ℝ)) (sampleLaw lam n)
          - ((4 / ((n : ℝ) + 1) - 1 / n) * m n i ^ 2 - m n i)|
        ≤ C * (m n i ^ 2 / n) * (n : ℝ) ^ (-(1 / 2 - β))
```

Here `sampleLaw lam n` is the joint law of the first state, the `n` addition sites and the instructions, and `modelU n
i` is `u_i`. The numbers `m_i`, `s_i`, `G_ij`, `a_ij` and the variables `H`, `M`, `R`, `D` are defined in `Facts.lean`.

**How to read the statement.**

* **The first state.** Its law is defined as the law of the stable state after one active particle at every site is
  stabilized. That this is the stationary law of the driven chain, and the only one, is not part of `finalStatement`. It
  is the theorem `ArwDensity.driven_stationary` of [`arw-density`](../arw-density).
* **The density in the exponent.** The tail bound used here is centred at `rhoC`, the threshold of fixation. The density
  in the text is the probability that a site is occupied in the infinite-volume limit. The two agree by
  `ArwDensity.density_conjecture_holds`.
* **Instructions.** The process is given by independent stacks of instructions at the sites, not in continuous time. The
  leftmost site with an active particle always moves first. That the numbers of jumps do not depend on this order is not
  part of the statement.
* **The Wiener integral** in the limit is written as a Brownian motion at the time `x²/2 − x³/3`, which has the same law.
* **The constants.** `β` is any exponent in `(0, 1/2)` for which the tail bound and the variance bounds of Theorem 1.1
  hold. The constants in 3 and 6 depend on `λ`, on `β` and, in 6, on `p`.

## All numbered results

| Text | Lean declaration | Content |
| --- | --- | --- |
| Theorem 1.1 | `ArwHyper.Wired.fluctuations_closed`, in [`arw-hyperuniformity-d1`](../arw-hyperuniformity-d1) | the number of particles in an interval, with an exponent `β < 1/2` |
| Theorem 1.2 | `finalStatement`, parts 2 to 5 and 7 | the mean, the variance, the central limit theorem and the limit of the profile |
| Theorem 1.3 | `finalStatement`, part 6 | the bounds for the remainder; two statements are left out |

The text uses part 1 without a number, and part 8 comes from Theorem 1.1. The later sections of the text prove
Theorem 1.1, which is the subject of the other folder.

## Scope

* **Two statements of Theorem 1.3 are left out.** The first is the formula
  `E[(D_l − D_k)²] = 8 Var(N_I) + O(|I|² e^(−cn))`, with the constant `c(λ)` which belongs to it. Here `N_I` is the
  number of particles in `I = {k+1, …, l}`. The second is the last sentence of the theorem, which compares the best
  exponents for the variance of `N_I` and for the slopes. In the text only these two use a theorem from the literature,
  Theorem 1.3 of Johnson, Junge and Meisel.
* **No value of `β`** is given, and no constants.
* **The process in continuous time** is not formalized.
* **No person has read the argument**, and no person has compared the Lean statements with the text or with the
  literature.

The literature which the text cites for this theorem:

* L. Levine and V. Silvestri, *Universality conjectures for activated random walk*,
  [arXiv:2306.01698](https://arxiv.org/abs/2306.01698): the stationary law is the law after one particle at every site is
  stabilized.
* T. Johnson, M. Junge and J. Meisel, [arXiv:2609.31843](https://arxiv.org/abs/2609.31843): the theorem behind the two
  statements which are left out.

## Checking the proofs

* The library has no `sorry`, and its theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
* The CI workflow scans the sources for forbidden tokens, builds the library, and checks the axioms of every theorem.
* [`ArwInterfaceAudit/`](ArwInterfaceAudit/README.md) restates the theorem using only Mathlib. Its `Challenge.lean`
  contains the one intentional `sorry`. The second workflow checks with
  [leanprover/comparator](https://github.com/leanprover/comparator) that the library proves the restated theorem.

## Building

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`. From this folder:

```bash
lake exe cache get
lake build
python3 -I scripts/forbidden.py ArwInterface
python3 -I scripts/check_axioms.py
./scripts/run_comparators.sh
```

The folder requires [`arw-hyperuniformity-d1`](../arw-hyperuniformity-d1) by path and, through it,
[`arw-stacks`](../arw-stacks), [`arw-density`](../arw-density) and [`arw-monotonicity`](../arw-monotonicity).
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) is pinned at commit
`22677ece398a7f064de9d76424a64e118ff97f79`.

## Repository layout

| Path | Contents |
| --- | --- |
| `ArwInterface/Model.lean`, `ArwInterface/Facts.lean` | the model, and the numbers and variables made from it |
| `ArwInterface/Statements.lean`, `ArwInterface/Limit.lean` | the statements at a site, and those on the profile |
| `ArwInterface/Final.lean`, `ArwInterface/Closed.lean` | the statement of the theorem, and its proof from the parts |
| `ArwInterface/` | the proofs of the parts |
| `ArwInterfaceAudit/` | the theorem restated using only Mathlib |
| `scripts/` | the checks that the workflows run |

The instructions and `rhoC` are defined in `ArwDensity/Defs.lean` of [`arw-density`](../arw-density). The law `wired` of
the first state is in `ArwMonotonicity/Statements.lean` of [`arw-monotonicity`](../arw-monotonicity). The tail bound is
in `HyperuniformD1/Statements.lean` of [`arw-hyperuniformity-d1`](../arw-hyperuniformity-d1).

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude), under the direction of Ahmed
Bou-Rabee. Every proof is checked by the Lean kernel. Details are in [`formalization.yaml`](formalization.yaml).

## Authors and citation

The author of the Lean formalization is Ahmed Bou-Rabee; see [`CITATION.cff`](CITATION.cff). The text it follows is
AI-generated and is cited as in the notice at the top.

## License

Apache 2.0, see [`LICENSE`](LICENSE). [`NOTICE`](NOTICE) names the definitions that the audit restates from other
folders.
