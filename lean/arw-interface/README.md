# Fluctuations of the stationary driven odometer on a line, in Lean

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-interface.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-interface.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-interface-comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-interface-comparator.yml)

> **AI-generated text, unverified.** *Fluctuations of the stationary driven odometer on a line.* Produced with AI agents
> run by A. Bou-Rabee. Version of 13 December 2026. Not posted.

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this repository. The text is
[`interface.tex`](../../results/08-driven-odometer-on-a-line/interface.tex).

## The statement

Activated random walk on `{1, ..., n}` with sinks at `0` and `n + 1`, at sleep rate `lam > 0`. The first state has the
stationary law of the driven chain (see (a) below), `n` particles are added at independent uniform sites and
stabilized, `u_i` is the number of jumps from site `i`, and `m_i = i (n + 1 - i)`. The theorem
`ArwInterface.finalStatement` (`ArwInterface/Closed.lean`) says, with no hypothesis:

1. every run of the `n` stabilizations ends almost surely;
2. `E u_i = m_i`;
3. `Var u_i = (4/(n+1) - 1/n) m_i^2 - m_i + O((m_i^2/n) n^(-(1/2 - beta)))`, uniformly in `1 <= i <= n`;
4. for every sequence of sites `i(n)`, `(u_i - m_i) / sqrt(Var u_i)` converges in distribution to a standard normal
   variable;
5. at a fixed site, `Var u_i / n` converges to `3 i^2 - i`;
6. the `L^p` bounds of Theorem 1.3 of the text: the increments of the slopes of the remainder `R` over an interval of
   length `h` are at most `C h^beta`, and `R_i` is at most `C min(i, n + 1 - i) n^beta` (`R` and its slopes `D` are
   defined in `ArwInterface/Facts.lean`);
7. the interpolation of `(u_i - m_i) / n^(3/2)` converges in law, in the uniform topology and in every little Hoelder
   space of exponent `gamma < 1/2`, to `2 P (int sqrt(t (1-t)) dW - int B)`, where `P f(x) = f(x) - x f(1)`, `W` is a
   Brownian motion and `B` an independent Brownian bridge; the limit at `x` has variance `3 x^2 (1-x)^2`, and almost
   surely it is `1/2`-Hoelder on no nontrivial interval;
8. for every `lam > 0` there is an exponent `beta` as in 3 and 6.

The whole statement is `FinalStatement` in [`ArwInterface/Final.lean`](ArwInterface/Final.lean). Its parts are in
[`ArwInterface/Statements.lean`](ArwInterface/Statements.lean), [`ArwInterface/Root.lean`](ArwInterface/Root.lean) and
[`ArwInterface/Limit.lean`](ArwInterface/Limit.lean), the model is in
[`ArwInterface/Model.lean`](ArwInterface/Model.lean), and `m_i`, `R` and `Exponent` are in
[`ArwInterface/Facts.lean`](ArwInterface/Facts.lean). The instructions and `rhoC` are defined in
`ArwDensity/Defs.lean` of [`arw-density`](../arw-density), `wired` in `ArwMonotonicity/Statements.lean` of
[`arw-monotonicity`](../arw-monotonicity), and the tail bound in `HyperuniformD1/Statements.lean` of
[`arw-hyperuniformity-d1`](../arw-hyperuniformity-d1). The bounds on the number of particles, Theorem 1.1 of the
text, which give `beta`, are the theorem `ArwHyper.Wired.fluctuations_closed` of the same folder.

## What is left out, and how to read the statement

Left out are the first formula of the display `eq:der` in Theorem 1.3 of the text, with the constant `c(lambda)`
which belongs to it, and the last sentence of that theorem.

- (a) The law of the first state is defined as the law of the stable state after one particle at every site is
  stabilized. That this is the stationary law of the driven chain, and the only one, is not part of `finalStatement`;
  it is the theorem `ArwDensity.driven_stationary` of [`arw-density`](../arw-density).
- (b) The tail bound which is used is centred at `rhoC`, the threshold of fixation. The density in the text is the
  probability that a site is occupied in the infinite-volume limit; the two agree by the density theorem
  (`ArwDensity.density_conjecture_holds`).
- (c) The process is given by independent stacks of instructions at the sites and one order of legal topplings, the
  leftmost active site first, not in continuous time. That the numbers of jumps do not depend on the order is not part
  of the statement.
- (d) The Wiener integral in the limit is written as a Brownian motion at the time `x^2/2 - x^3/3`, which has the same
  law.
- (e) `beta` is any exponent in `(0, 1/2)` for which the tail bound and the variance bounds of Theorem 1.1 hold
  (`Exponent`), and the theorem says that there is one. The constants in 3 and 6 depend on `lam`, on `beta` and, in 6,
  on `p`.

## Checking

```
lake exe cache get
lake build
python3 scripts/forbidden.py ArwInterface
python3 scripts/check_axioms.py
./scripts/run_comparators.sh
```

The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The folder
[`ArwInterfaceAudit`](ArwInterfaceAudit) restates the theorem with Mathlib only. The libraries used by path are
`arw-hyperuniformity-d1` and, through it, `arw-stacks`, `arw-density` and `arw-monotonicity`;
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) is pinned in `lakefile.toml`.
