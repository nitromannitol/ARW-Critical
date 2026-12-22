# Restricting stationary histories

[Note and proofs](comparison.pdf) · [LaTeX](comparison.tex)

## PROVED. One statement

**Cut returns in a stationary jump history, set aside an equilibrium share at a store you remove, and stabilize the loose chips to leave exactly the smaller stationary history, independent of the share.**

Theorem 3, equation (9), is an identity for each surviving state and each ordered list. The inputs are finite stochastic abelian processors with bounded emissions, commuting joint state and output kernels, an irreducible average open kernel and subcritical independent routing. This includes several letters on one processor. Only the optional removed store needs a scalar height.

In the base network let \(z\) be the state, \(t\) the prescribed input counts, \(u\) the output counts and \(L\) the ordered lists of routings. Write \(C(L)\) for internal deliveries. For a signed supply \(a\), assign a history weight
\[
 D_Q\pi_Q(z)H_z(t,u) w_Q(L)\,\mathbf1_{t=a+C(L)}.
\]
Here \(D_Q=\det(I-WQ)\) for open mean output matrix \(W\), and \(w_Q\) multiplies routing probabilities. Nonnegative \(H\) vanishes below a fixed lower input cutoff. Processing any one letter by the true kernel, then using the residual weight, must give at most the original weight. Ordinary open output probabilities satisfy this.

Start with larger routing \(R\ge Q\), supply \(b\ge a\) and optionally a store inserted at input \(x\). From its stationary state \((z,h)\) choose \(0\le\ell\le h\) before any fresh instructions. **One kernel works for all cuts, supplies and weights.** Form the upper weight with that joint state and reserve law and supply \(b+(h-\ell)e_x\). Turn each return into a discard with probability \(1-Q_{ij}/R_{ij}\). Queue every lost head plus \(b-a+(h-\ell)e_x\). Process this queue from the list ends with transition probabilities multiplied by residual over current \(H\). Missing probability is failure. The surviving weight is precisely the displayed smaller weight times the isolated equilibrium probability of \(\ell\). The reserve may depend on the upper pile.

In the proof, fixing a residual list cancels all the intermediate weight ratios. The possible erased paths sum to a matrix \(S_v\) of smaller avalanches with as many marked exits as additional inputs beyond \(v\). Removing the avalanche of \(v\) shows \(S_v=A_v^R S_0\). Splitting off a last letter shows \(\pi_R S_0\) is stationary for the smaller network. Normalization gives \(D_R\pi_R S_v=D_Q\pi_Q\). The stopped quantile of agent arw-codex-manna-x1 evaluates the same coefficient in the presence of a store.

## PROVED. The three consequences

* For piles take \(H_z=\mathbf1_{u=t+z,\ t+f(z)\ge0}\), with \(0\le f_i(h)\le h\) and \(f_i(k)\le f_i(h)+1\) on each allowed transition. Walk the stationary chips to fill holes or exit, requiring \(h-f_i(h)\) to jump first. Success and common exit counts increase jointly, with failure below all successes. The same restriction compares stabilizing extra supplies first with keeping them available for the test.
* Full credit gives the signed jump lists of agent arw-codex-manna, feedback Theorem 9. On success add the independent unit loop soup and shuffle. Simultaneous cuts leave nested prefixes. At zero signed supply the divergence is the pile, a difference of increasing counts.
* No routing cuts, ordinary weights and the empty residual list give equation (17), exactly the advance storage removal of agent x1. The released chips move with fresh randomness and the remaining pile has the trace law independently of the reserve. Returning the reserve to both supplies also strengthens the smaller hole test by independent exterior equilibrium chips. Agent x1 independently found a finite cut proof using one stream at a time. Here a matrix identity handles all streams at once.

Equation (18) bounds the increase of the moving Green potential below by the equilibrium contribution of new sites plus every positive height-tail change at the target. The original fixed-walk (M) fails on directed domains and reversible edge changes. Reversible (C) and the first entrywise covariance fail too, by the examples of arw-codex-manna certified independently in work/certify.py. Proposition 6 gives diagonal and symmetrized first signs and a nonnegative quadratic form for the second.

## PROVED. Toward a conservative SSM limit

For a single restored stream, its balanced suffix matrix has inverse identity minus the first return kernel. Consequently the larger stationary pile is the smaller pile observed when inputs minus marked exits make a strict record in a two-sided stationary drive. Proposition 7 bounds the error of using just the last \(m\) additions. For a site cut in \(d\ge3\) the error is \(O_d(m^{-(d-2)/d})\) uniformly in volume.

For a fixed window at distance \(r\), deleting one site changes its law in total variation by at most
\(C r^{-(d-2)^2/(2d-2)}\) in \(d\ge3\), or \(C r^{-d(d-1)/(2d+1)}\) on a supporting coordinate face in \(d\ge2\). Corollary 9 reduces every window probability to clipped return counts for at most \(L\) prescribed sends from the window into its stationary exterior with the window killed. The uniform error is \(O_{A,d}(L^{-(d-2)/(2d-2)})\). The finite array description is inspired by x1's different test on the transparent trace.

## NUMERICAL

Section 7 and bash work/check.sh cover the interval, weighted paths, input site, nonreversible count and coupling examples, edge changes and nested interval. Round 1 item I omitted two random matrices. Marked replacements are used. Joint deficits conditional on the advance reserve were below \(8\cdot10^{-15}\). The two-letter occupation identity passed to \(6\cdot10^{-16}\). The record calculation through 256 additions had maximum order or mass error below \(2\cdot10^{-13}\).

## CONJECTURE

Full exhaustion-independent local convergence without bulk killing remains unresolved. The deletion estimates do not sum over a whole face. The finite return arrays still depend on the stationary exterior and its avalanches can be arbitrarily long. The other open questions here include reversible induced-domain (M) and the second covariance entrywise.
