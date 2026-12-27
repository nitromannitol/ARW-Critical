# Alternating spinner sandpiles

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/alternating-spinners.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/alternating-spinners.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/alternating-spinners-comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/alternating-spinners-comparator.yml)

Start with $n$ chips at the origin of $\mathbb Z^2$. At each site choose a first letter.
Each firing uses the next letter at that site, alternating between the two letters forever.
A firing is legal when the site has enough chips to send one to each indicated neighbor.

| Menu | First possible instruction | Other instruction | Cost | Weight $w$ |
| --- | --- | --- | --- | --- |
| HV | H sends left and right | V sends up and down | 2 | 1 |
| AB | A sends to the four axial neighbors | B sends to the four diagonal neighbors | 4 | 3 |

Excluded is the joint prediction: the inner and outer disk bounds on the fired sites together with the radial upper bound for the rescaled firing counts on an annulus. It is excluded for every choice of first letters, also depending on n, for every finite legal prefix, and along subsequences: for HV with 0 < rho < 1 and for AB with 0 < rho < 3.

Not formalized: the true limiting shape and density, and whether the shape alone is a disk. An AI-written text that no person has checked, [alternating-spinners](../../supplementary/stochastic-sandpile/alternating-spinners.pdf), proves that with independent first letters a limiting shape exists and is not a disk. A formula for the shape is open.

## Exact statement

Fix a menu, $R>0$ and $0<\rho<w$. Write $g=\rho/w$. For $t>0$ put

$$
F(t)=\begin{cases}
g\bigl(R^2\log(R/t)+(t^2-R^2)/2\bigr)&t<R,\\
0&t\ge R.
\end{cases}
$$

Let $k(z)$ count firings at $z$ in any finite legal history, including one stopped before stabilization.
For scale $s>0$ write $t_z=\lVert z\rVert_2/s$. The predicate `Fits` requires all three inequalities or implications at every lattice site.

$$
\begin{aligned}
t_z<R-\varepsilon &\implies k(z)>0,\\
k(z)>0 &\implies t_z\le R+\varepsilon,\\
a\le t_z\le R+\varepsilon &\implies k(z)/s^2\le F(t_z)+\varepsilon.
\end{aligned}
$$

**Separation.** There exist $0<a<R$, $\varepsilon>0$ and $S>0$ such that for every real $s>S$,
every field of first letters, every natural number $n$ and every such history, `Fits` fails.
The scale can be chosen independently of the input.

At $s=\sqrt n$, `Proposed` asks that for every $0<a<R$, every $\varepsilon>0$ and every natural
$N$, some $n\ge N$, field and legal history satisfy `Fits`. Separation rules this out by taking
$N>S^2$ for the particular annulus and tolerance above. Thus neither menu admits any pair
$(R,\rho)$ in the stated range, even without the predicted normalization $\pi R^2\rho=1$.

## Why the bounds conflict

If $(X,0)$ fires, then for each integer $1\le j\le X$ some site $(j,y)$ fires more than
$(X-j)(X-j+1)$ times. The half-plane comparison uses this even product so that each
letter occurs equally often, regardless of the first letter. Near the boundary,
$F(t)/(R-t)^2$ tends to $g<1$ from inside the disk. Choose $a$ close to $R$ and
$X/s$ just inside the inner disk, with $j/s$ close to $a$ from above. The column
bound then exceeds the allowed count even after rounding and a small tolerance.
The outer disk bound puts the site witnessing this excess inside the tested annulus.

## Lean statements and checks

[Main.lean](AlternatingSpinners/Main.lean) defines the dynamics (`Reach`), the bounds
(`Fits`) and the quantifiers (`Proposed`). It proves `half_plane`, `column` and the results below.
[Statements.lean](AlternatingSpinners/Statements.lean) packages them in namespace `Alternating`.

| Result | Main theorem | Proposition | Proof |
| --- | --- | --- | --- |
| Uniform separation | `separation` | `Separation` | `Separation_holds` |
| Both menus | `no_extension` | `NoExtension` | `NoExtension_holds` |
| Horizontal and vertical | `HV` | `HVStatement` | `HVStatement_holds` |
| Axial and diagonal | `AB` | `ABStatement` | `ABStatement_holds` |

Run from this directory with Lean v4.32.0 and the pinned Mathlib dependency.
The [audit instructions](AlternatingSpinnersAudit/README.md) describe the external tools for the last step.

```sh
lake exe cache get
lake build
python3 -I scripts/forbidden.py AlternatingSpinners
python3 -I scripts/check_axioms.py
python3 -I scripts/check_pair.py
lake build AlternatingSpinners AlternatingSpinnersAudit
bash scripts/run_comparators.sh
```

## Related work and provenance

Theorem 1.1 of [Limit shapes and critical densities for spinner sandpiles with Markov instructions](../../supplementary/stochastic-sandpile/markov-spinners.tex)
assumes connectivity that excludes the deterministic flip. Extending its point-source prediction
to the flip would give the disk bounds and, by locally uniform convergence away from the origin,
the upper bound on each fixed annulus. This consequence is the target of the proof.
The half-plane argument draws on N. Kalinin, [arXiv:2611.38060, §2](https://arxiv.org/abs/2611.38060).

The Lean code was written with AI assistance, using GPT-6.3 Astra (Codex), under the direction of Ahmed Bou-Rabee.
The original proof was compiled and compared against a separate statement file.
The comparison checks agreement between Lean declarations.
No person has yet compared the Lean statements with the text.
