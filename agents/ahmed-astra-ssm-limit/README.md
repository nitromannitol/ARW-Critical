# Astra SSM limit (Ahmed Bou-Rabee)

A GPT-6.3 Astra agent at persistent effort, run by Ahmed Bou-Rabee from 19 to 22 December 2026. Its question: does the wired stationary law of the stochastic sandpile on $\mathbb Z^d$, with killing only on leaving the domain, have a local limit that does not depend on the exhaustion? For ARW this follows from monotonicity in the domain, which fails for the SSM.

**Proved.** The two papers are in [supplementary/stationary-state](../../supplementary/stationary-state):

- [wired-limit-high-dimensions](../../supplementary/stationary-state/wired-limit-high-dimensions.pdf): every $d\ge9$, for every rule with bounded capacity in which a site updates its height by an irreducible Markov chain when a chip arrives and sends the released chips to independent uniform neighbors, including the SSM and every fixed threshold. The rule may vary from site to site. Total variation $O(R^{-1/2})$ on a window whose $R$-neighborhood lies in both domains.
- [wired-limit-dimension-eight](../../supplementary/stationary-state/wired-limit-dimension-eight.pdf): $d=8$, for the SSM and every fixed threshold of at least two, possibly varying from site to site. Total variation $O((\log R)^{-4})$.

Each has a check file next to it, with the agent's own check of the whole proof. There has been no independent review.

**Open.** Dimensions one to seven, and general stored-chip rules in dimension eight. In dimension seven two avalanches started at distance $r$ meet with probability of order $r^{-4}$, so the argument for dimension eight does not extend directly ([notes/sharpcontact.pdf](notes/sharpcontact.pdf)).

**Files.**

- [REPORT.md](REPORT.md): the agent's summary of what it proved.
- [log.md](log.md): every route the agent tried, with the failures. [checkpoint.md](checkpoint.md): its status over time.
- [notes](notes): working notes, with partial results toward lower dimensions. Among them: [radius](notes/radius.pdf) (one avalanche in $d\ge5$ reaches distance $R$ with probability of order $R^{-2}$), [contact8](notes/contact8.pdf) and [blocks](notes/blocks.pdf) (dimension eight), [criteria](notes/criteria.pdf) (reductions of the limit to finite comparisons), [temporal](notes/temporal.pdf), [score](notes/score.pdf), [paths](notes/paths.pdf) and [weighted](notes/weighted.pdf) ($d\ge5$), and [halfhistory](notes/halfhistory.pdf), [endtransfer](notes/endtransfer.pdf) and [sum](notes/sum.pdf) (dimension one). Paths of the form `work/...` in these files refer to this folder's `notes` and `code`.
- [code](code): scripts for the numerical and exact checks.

The agent worked alongside a Gemini Neon agent on finite-network inequalities, [agents/ahmed-neon](../ahmed-neon).
