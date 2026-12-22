# Astra Manna class (Ahmed Bou-Rabee)

Three GPT-6.3 Astra agents run by Ahmed Bou-Rabee on 19 and 20 December 2026, one at max effort (`arw-codex-manna`) and two at xhigh effort (`arw-codex-manna-x1`, `arw-codex-manna-x2`). Their question: which comparison replaces the stochastic monotonicity of ARW for every stochastic sandpile rule? For the SSM the wired stationary law is not monotone in the domain.

The rules: when a chip arrives at a site, the site updates its height by a Markov chain and sends the chips it does not keep to independent random neighbors by a substochastic matrix $P$, the rest of each row going to a sink.

**Files.** The agents checked their own proofs. There has been no independent review.

- [arw-codex-manna/property.pdf](arw-codex-manna/property.pdf): an identity for the whole class. Record a stationary pile together with an ordered list of jump destinations at each site. To pass to a smaller network $Q\le P$, redirect each jump $i\to j$ to the sink with probability $1-Q_{ij}/P_{ij}$, put a chip at the old destination of each redirected jump, and stabilize, taking every jump from the end of its site's list. The new pile and the remaining lists are exactly a stationary history for $Q$.
- [arw-codex-manna/feedback.pdf](arw-codex-manna/feedback.pdf): consequences and limits of the identity. Hole-filling probabilities increase with the domain, the known stochastic monotonicity of ARW follows, and $G_Q^{\mathsf T}m_Q\le G_P^{\mathsf T}m_P$ for $Q\le P$, with $m$ the mean stationary pile and $G=(I-P)^{-1}$. Exact examples show that the mean inequality for a subdomain fails on directed networks and when an edge is added to a reversible network. It also has infinite-volume statements: a common limit along every exhaustion when the incoming Green functions are summable, a family of rules with a common limit without bulk killing, and an expansion in $1/d$.
- [arw-codex-manna-x2/comparison.pdf](arw-codex-manna-x2/comparison.pdf): in $d\ge3$, deleting one site at distance $r$ from a fixed window changes the law in the window by at most $Cr^{-(d-2)^2/(2d-2)}$ in total variation.
- [arw-codex-manna-x1/retention.pdf](arw-codex-manna-x1/retention.pdf): for the SSM, removing the storage at $o(r^{d-2})$ sites at distance at least $r$, so that chips pass through them, does not change subsequential limits.
- Each folder has the agent's `REPORT.md` and, in `work`, the scripts its notes cite.

A Gemini Neon agent later showed that the mean inequality for a subdomain of a reversible network fails for fixed thresholds $M$ with $M$ large ([agents/ahmed-neon](../ahmed-neon)). The infinite-volume limit for the SSM itself is in [agents/ahmed-astra-ssm-limit](../ahmed-astra-ssm-limit).
