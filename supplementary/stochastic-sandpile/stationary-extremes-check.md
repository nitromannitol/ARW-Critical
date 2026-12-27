# stationary-extremes: check of the text

This report is by an AI model. No person has checked the proof.

[stationary-extremes.tex](stationary-extremes.tex): source that was reviewed `2a4e33ba5fc54948964dbbc55382fcdb1a6a82bbc42cf376ef89543c3176109b`, file here `17589ec12e1ada85216c1906f643d9bd74de7e06020f022be99af32dc297992a`. Line numbers in the report refer to the source.

The file here differs from that source as described in its section "Provenance of this text". No theorem and no step of a proof is changed.

Links in the report to files that are not in this repository are removed. Nothing else is changed in its wording, except that lines naming private folders are left out.

---

## Report of the referee (GPT-6.3 Astra), 27 December 2026

## Referee report on `snapshot/extrema.tex`

**Overall verdict — CORRECT.** For every $L\ge2$, distinct stable states with $\eta\le\zeta$ coordinatewise satisfy $\pi_L(\eta)<\pi_L(\zeta)$. Thus the empty state is the **unique minimum** and the full state the **unique maximum**. At $L=1$ both states have mass $1/2$ and both attain both extremes. I find no proof gap requiring repair. The separate limit in A3 is **UNDECIDED** by this paper.

| Claim | Verdict | Basis |
|---|---|---|
| Model, sink convention and earlier weak ordering (lines 16–24) | CORRECT | Original definitions and cited papers |
| Almost sure stabilization and order independence (34–42) | CORRECT | Stopped drift and a pathwise count comparison |
| Successive additions and commuting kernels (42–44) | CORRECT | Postponement and fresh stack tails |
| Irreducibility, full support and fixed-site stationarity (46–52) | CORRECT | Explicit paths and uniqueness for the uniform drive |
| Strict increase for every one-bit fill at $L\ge2$ (54–67) | CORRECT | A distinct predecessor with positive stationary inflow |
| Comparable pairs, uniqueness and the one-site tie (26–31, 68–69) | CORRECT | Iteration and the two-state toggle |
| Frozen finite examples | CORRECT | Exact independent computation for $1\le L\le5$ |
| A finite strictly positive normalized log-ratio limit | UNDECIDED | Separate question, outside the theorem |

### Scope and prior results

I read Ahmed Bou-Rabee's original `conjectures/physics-conjectures.md`, §A and §§A2–A3 (lines 27–55), before the note. The frozen copy is identical. For positive integer $L$, each step adds one grain at an independent uniform site in $\{1,\dots,L\}$ and stabilizes completely. A site of height at least two can send two grains, each independently left or right with probability $1/2$. The endpoints $0,L+1$ absorb. Write $A_i(\sigma,\tau)$ for the transition probability from $\sigma$ to $\tau$ on $\{0,1\}^L$ given addition at $i$, and $P$ for the uniform mixture.

- [Sadhu and Dhar, model A, §2, (5), (30)–(31), Fig. 2 and §7](https://arxiv.org/pdf/0809.2615v1) give the same rule, commuting additions, the uniform drive and the length-three vector. The identification of the extremes and the fit with leading coefficient $0.94$ use finite-size data through $L=12$.
- [Campailla, Kaiser, Sava-Huss and Überbacher, §1.1 and Lemma 4.6, pp. 20–21](https://arxiv.org/pdf/2612.07571v1) already prove **weak pointwise order**. Their interval has $m=L+1$ and two additional sink choices. Thus $P_m=(LP+2I)/(L+2)$, and $\mu P_m=\mu$ iff $\mu P=\mu$. Their lemma settles the displayed weak inequalities in A3. Its proof keeps the deterministic predecessor below. The extra inflow in the note establishes strictness and resolves the possible ties at the extremes.
- [Campailla and Forien, Theorem 2.3, the following remark and §4](https://arxiv.org/pdf/2507.01572v2) give exact sampling by half-topplings and invariance under changing the drive, including a fixed site. The sampler itself gives no comparison of individual output probabilities. The local public `supplementary/stationary-state/wired-mixing.tex`, lines 116–132, also treats reordering and fixed-site invariance. The density concentration theorem in `supplementary/stochastic-sandpile/stored-chips.tex`, lines 56–73, does not give the required empty-state asymptotic.

### Whole-proof audit

**Termination and order.** Give each site a stack of direction pairs, independent across sites and levels. Fix one rule, for instance toppling the leftmost unstable site, and reveal only the next pair used. Write $h(x)=x(L+1-x)$, with zero values at the sinks, and let $V$ sum $h$ over the grains. Even at a boundary site,
$$
\frac{h(x-1)+h(x+1)}2=h(x)-1.
$$
For the stabilization time $T$, summing conditional expectations gives
$\mathbb E V_{T\wedge n}=V_0-2\mathbb E(T\wedge n)\ge0$.
Monotone convergence gives $\mathbb E T\le V_0/2$. This supplies a finite legal stabilization almost surely.

Fix such stacks and let $u$ count that stabilization. Just before any other legal sequence first exceeds $u$ at $x$, it has used exactly $u_x$ pairs there and at most $u_y$ at every other site $y$. Identical prefixes give the same outflow at $x$ and at most the reference inflow. Its height is therefore at most one, contradicting legality. Every legal prefix has length at most $\sum_x u_x$. Two completed legal stabilizations dominate each other in counts and hence agree in result. This pathwise step extends the conclusion to every legal order.

**Commutation.** With both additions present initially, replay the first stabilization while withholding the second grain. At each prefix the actual pile equals the replayed pile plus that grain, so every step is legal. Finish by stabilizing the enlarged result. A particular finite history under the rule above tests only used stack prefixes. Conditional on that history, all remaining tails are independent with the original law. Thus the two-stage law is $A_iA_j$, and reversing the additions on the same stacks gives $A_jA_i$ with the same final pile. This justifies both the pathwise and probabilistic parts of lines 42–44.

**Support and stationarity.** Given an occupied site $i$, adding there creates a pair. Sending both grains left at each of $i,i-1,\ldots,1$ has conditional probability $4^{-i}$. At each transit site a bit $b$ goes to $b+2$ and back to $b$, including when $b=1$. Repetition reaches empty, and adding once at each desired site builds any stable state. Every specified finite drive sequence has positive probability.

The finite irreducible chain has a unique stationary law by [Levin and Peres, *Markov Chains and Mixing Times*, 2nd ed., Corollary 1.17](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf). Every state receives positive mass by stationarity along a path from a state of positive mass. With row laws and $P=L^{-1}\sum_j A_j$,
$$
(\pi_L A_i)P=(\pi_L P)A_i=\pi_L A_i.
$$
Uniqueness for $P$ gives $\pi_L A_i=\pi_L$. Neither aperiodicity nor uniqueness for each $A_i$ is needed.

**The exact gap.** Fix $\zeta_i=1$ and $\eta=\zeta-e_i$. Among starts with bit $i$ empty, only $\eta$ can reach $\zeta$ on adding at $i$, and it does so surely. Therefore
$$
\pi_L(\zeta)-\pi_L(\eta)
=\sum_{\sigma:\,\sigma_i=1}\pi_L(\sigma) A_i(\sigma,\zeta).
$$
Full support alone would leave open whether this sum is positive. Lines 55–63 supply a term for every target.

Choose a nonsink neighbor $j=i+d$, $d=\pm1$, possible for $L\ge2$. Let $k=i+2d$. Start from $\xi=\zeta$ with only bit $k$ flipped if it exists. Thus $\xi_i=1$ and $\xi\ne\eta$. After the addition, $i$ sends both grains to $j$ with probability $1/4$. Site $j$ now has $\zeta_j+2$ grains. Its split, of probability $1/2$, leaves $\zeta_j$ there and restores $i$ to one.

| Destination of the other grain | Result |
|---|---|
| $k$ is a sink | It exits. Here $\xi=\zeta$, a valid self-transition distinct from the contribution of $\eta$. This covers both choices of $i$ at $L=2$. |
| $k$ is a nonsink and $\zeta_k=1$ | It fills the initial zero at $k$. |
| $k$ is a nonsink and $\zeta_k=0$ | It produces height two at $k$. Send the pair in direction $d$ to the sink. This empties $k$ and restores every intervening bit by the same transit calculation as above. |

Let $r=0$ in the first two cases. In the third, count the topplings from $k$ through the last nonsink, so $r=k$ for $d=-1$ and $r=L+1-k$ for $d=1$. The gap is at least $\pi_L(\xi)4^{-r}/8>0$. This uses the fixed-site kernel and requires no drive factor. Filling successive differing bits proves strictness for every distinct comparable pair. Since empty and full are comparable with every state, this proves both uniqueness claims. Incomparable states can tie, as $01$ and $10$ do at $L=2$. At $L=1$ both jumps always exit, the chain toggles, and the gap is zero.

**Repairs.** None required. For clarity at lines 34–38 one could insert “For the drift calculation, always topple the leftmost unstable site, exposing only the next pair used.” The count comparison then handles all legal orders without assuming a conditional drift for choices made with advance knowledge of the stacks. At line 63 one could make the quantitative step explicit by writing $A_i(\xi,\zeta)\ge (1/4)(1/2)4^{-r}$, with $r$ as above.

### Finite checks

The supplied `exact.py` topples the first unstable site and uses left counts $0,1,2$ with probabilities $1/4,1/2,1/4$. The loss at a sink can only decrease total mass, so solving absorption equations by increasing mass through $L+1$ is valid. The within-layer transient blocks have invertible $I-Q$ by almost sure absorption on a finite state space. The script then solves the transposed stationary equations with one row replaced by normalization. The replay passed its assertions and matched `exact.txt` byte for byte.

Independently, work/check.py sends **all pairs present at the start of a round**, enumerating each moving grain's direction. This is a legal sequence in any order within a round, since arrivals only increase available heights. It eliminates states by redirecting each transition through a removed state $x$ according to its exit law $K(x,y)/(1-K(x,x))$ for $y\ne x$. Back-substitution recovers absorption laws, then the same elimination on the uniform drive recovers stationary masses from incoming flux. All arithmetic through comparison of the probabilities is rational. The frozen numbers are read only after the independent solve.

| $L$ | Stable states | Unstable states, first-site / rounds | $\pi_L(\mathbf0)$ | $\pi_L(\mathbf1)$ | Smallest one-bit increase |
|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 1 / 1 | 1/2 | 1/2 | 0 |
| 2 | 4 | 6 / 6 | 7/48 | 5/16 | 1/24 |
| 3 | 8 | 24 / 25 | 13/392 | 3/14 | 3/112 |
| 4 | 16 | 89 / 90 | 8665159227/1477631133440 | 1654653/10690816 | 813225291/147763113344 |
| 5 | 32 | 323 / 313 | 124667281/142721047040 | 2668575/23082496 | 30381424637087171779/41578582095946920024000 |

Intermediate state counts depend on the schedule. All **62** stable probabilities in lexicographic order and the ratios printed in `exact.txt` agreed. At $L=3$ the vector is $(26,49,94,147,49,104,147,168)/784$, also agreeing with Sadhu and Dhar (31) by state. The independent check verified commutation, fixed-site stationarity, the one tied edge and all **128** strict one-bit increases. Trying each available direction gave **196** legal witness paths (60 exits on the split, 68 fills, 68 onward pairs). All reached their target and the exact kernels satisfied the path lower bound.

Reproduction from the task root, with no writes to `snapshot/`, uses

```sh
nice -n 19 python3 -B snapshot/exact.py | cmp - snapshot/exact.txt
nice -n 19 python3 -B work/check.py
(cd snapshot && sha256sum -c SHA256SUMS)
```

### What remains of A3

For $L\ge2$ write $R_L=\max_\eta\pi_L(\eta)/\min_\eta\pi_L(\eta)$. The theorem identifies $R_L=\pi_L(\mathbf1)/\pi_L(\mathbf0)$. Since the largest of $2^L$ masses lies in $[2^{-L},1]$,
$$
0\le
\frac{-\log\pi_L(\mathbf0)}{L\log L}-\frac{\log R_L}{L\log L}
\le\frac{\log 2}{\log L}.
$$
Thus the precise missing result is $-\log\pi_L(\mathbf0)=(c+o(1))L\log L$ for some $0<c<\infty$, or a disproof. No convergence or value of $c$ follows from strictness. For example, comparison laws proportional to $t_L^{\sum_i\eta_i}$ with $t_L>1$ have the same strict order and normalized log-ratio $\log t_L/\log L$. Taking $t_L=2$, $L$, or alternating between $L$ and $L^2$ gives zero limit, unit limit, or no limit. These examples only test what follows from order. The fitted $0.94$ remains numerical evidence.

### SHA-256 record


```text
f9eb706581fef3d30a9e1bab50d78b58e9b7bd807248589780f5129cdce03682  BRIEF.md
ad9a69f3a440a6cb236a080ea22b49931b683e385ee5183f1973aae5e96ad7ad  snapshot/SHA256SUMS
2a4e33ba5fc54948964dbbc55382fcdb1a6a82bbc42cf376ef89543c3176109b  snapshot/extrema.tex
17650860ef2b2fa0ba55dc799add3b64ca943c8ec3d403014c272524a96e2604  snapshot/exact.py
1fa772df26015fe6a40a57258eb4db16dd9ee06ffeb8fa54bff13c5e70cf7941  snapshot/exact.txt
ecf8232f014eab947d5df84dcc5037ca424b4cb9d9d2638764226cdd57a7802d  snapshot/physics-conjectures.md
ecf8232f014eab947d5df84dcc5037ca424b4cb9d9d2638764226cdd57a7802d  conjectures/physics-conjectures.md
bd6b767b592a930c57a6fd6bb029b020e27f2bc5423d8229fb5bd29343833ec5  supplementary/stationary-state/wired-mixing.tex
cc23be6927767deab72470f487b5d5f4ea2db31e18d673b5156bcd19c73f31bc  supplementary/stochastic-sandpile/stored-chips.tex
18283facfb1e93d889b44ea288d389d60bc2892f7c2c5cc9bd027cd5514e4b9f  arXiv:0809.2615v1 PDF
bcca195ad1d3a8783b6ba494ba2ec0666d64936972755d1eb3735f45542cb424  arXiv:2507.01572v2 PDF
29aa43f822db984f57198a1afac2e06b3d1d682daae33d109c4ae0b4a8d62ab7  arXiv:2612.07571v1 PDF
9ef39f9467d9647ff3f5e8747b9ce24b7a90d13be2f8156fbd827b95b661a772  Levin and Peres mcmt2e.pdf
f9ff3030188745a53ddb2fb84de076b536e32863eb4839d7900b9e65458ad89b  work/check.py
```
