# Estimates by displacement in an absorbed trial

This is a working verification of the hypotheses in notes/arrival-paths.md for a trial starting with one pending emission at an old site $x$. Use the assumptions and flexible moment orders of notes/late-rewards.md, with an arbitrarily small further killing allowed in a fresh trial. Let $t$ be a large dyadic heat time, $S=t^\epsilon$ with $\epsilon$ fixed and small, and call a displacement near if its graph length is at most $S^6$. We work well inside a box large enough for all local tests. A source within distance $t^{1/3}$ of any application of a test can be used, for example, if that application is at distance $\ge 2t^{C_{\rm box}-1}$ from the external boundary of a box of radius $t^{C_{\rm box}}$.

## Profile of a single input

Write $\bar J(y)$ for the expected jumps from $y$ in the ordinary trial from zero. Use the following upper bounds on the mean profiles, with no dependence on the extra absorbing set. They also apply to $\bar J$ shifted by one or two steps and to $T$ in place of $\bar J$. For a ball of radius $R\ge1$ at an arbitrary translate the sum is at most $C R^2$. For any $a>0$ the mass at any one site at distance at least $l_a$ is $\le C_a D^{-a}$ for sufficiently large fixed $l_a$. With $G=P*\bar J*P$ one has
$$
                 G(0)\le C/D,\qquad
                 \sup_{z\ne0}G(z)\le C D^{-2+1/48}.                   \tag{1}
$$
Indeed cut the bridge into the block of the indicated source if not the root block, replacing the far end in the prefix by a leaf, and sum over the root of that last block. This gives $\bar J\le C T*L$ with $L$ the expected departures in the root block, a nonnegative invariant measure of bounded mass with any required fixed displacement moments, and $O(1/D)$ mass off zero. Apply (5) of notes/late-rewards.md for the first assertion. For (1) use $P^2=\tau\delta+P_2$, where $\sup P_2\le C\tau^2$. Convolution with $T-\delta$ uses its $\ell^{48/47}$ bound and orbital supremum $C/D$. Interpolation gives $\|P_2\|_{48}\le C D^{-2+2/48}$, and the mass bound on $L$ gives (1).

For the fixed-power bound at large distance, any path of at least $n$ bridges can be cut at its first $n$, retaining one distinguished outgoing bridge per piece as in the proof of (2)–(3) of notes/late-rewards.md. Ignore disjointness at these cuts. The kernel of those steps is bounded by $(C P+L')^{*n}$ with $\|L'\|_1\le C/D$. Its convolution with $\bar J$ has supremum $\le C_n D^{-\lfloor n/2\rfloor/48}$ by the elementary even-walk bound and the $\ell^{48/47}$ norm of $\bar J$. For the remaining bounded number of levels, if the distance exceeds $(n+1)(1+l)$ some block on the path has at least $l$ internal edges. Use the fixed tail (1) of notes/late-rewards.md at that displayed block, with the indicated source weight in the last piece. Choose $n,l$ for $a$. This proof works with arbitrarily high fixed powers requested in advance, before dimension.

Here is a useful form of the smoothing assertion. Fix $A$ and consider a dyadic shell $R<|z|\le2R$ with $R$ large, $R\le S^6$. On this shell each of the profiles just considered has a majorant
$$
                 H_{\sqrt[4]R}*L_R+E_R,
 \quad L_R,E_R\ge0,\quad \|L_R\|_1\le C R^3,\quad
                 \|E_R\|_1\le C_A R^{-A},                            \tag{2}
$$
where $L_R$ may be supported within $4R$ of zero. Constants are uniform for these radii with $N$ sufficiently large compared to $t$, say $N\ge t^{10}$. For the support bound, after finding an unrestricted mixture, removing shifts longer than $4R$ has cost bounded by the mass times the Poisson tail of making at least $2R$ steps by time $R^{1/4}$. Split off an extra dyadic rounding if the heat time desired is the dyadic time just below $R^{1/4}$.

To prove (2), ignore levels of depth up to $R^{1/2}$, since their mass in the shell is $O(R^{-A})$ by the high path moment bound in (1) of notes/trial-depth.md, using $|z|$ bounded by the last generation plus two. At successive dyadic bands $[h,2h]$ up to depth $R^3$ use the repeated-cut bound (4) and its consequence there, extracting a simple heat time of at least $R^{1/4}$. The discarded part is at most $C_k h (2R^{1/4}/h)^k$. This sums as required for large enough fixed $k$.

For all levels beyond $R^3$ use (5) of notes/trial-depth.md with $h$ of order $R^3$. The bound is $C T$ convolved with a bounded mixture of shifted heat kernels. Those with time below $R^{5/2}$ cost $O(R^{-k/2})$ in mixture mass, giving a bound $O(R^{2-k/2})$ by the ball estimate. For the rest one needs a ball estimate for $T*H_v$ with $v\ge R^{5/2}$. As in (5) of notes/late-rewards.md project onto $j$ coordinate groups and integrate the heat majorant of $T$. The sum in the ball is at most
$$
  C_j R^j \int_0^\infty [(1+v+l)^{-j/2}+N^{-j}] e^{-c l/\chi}\,dl
       \le C_j[R^{5/2-j/4}+R^j \chi/N^j].
$$
Both terms are small enough for large $j$. This completes (2). All depth statements for a proposal without its final step have the same bounds by using the measures for the sites with departure multiplicity, as in the proof of notes/trial-depth.md. In particular the large constant $A$ in (2) need not bear any relation to $d$ once it is fixed before $d$.

For visits, jump destinations or sources at displacement larger than $S^6$ in a trial with absorption $F$, one has the different bound
$$
                    C T_F * H_{2 S} * L_* + E_*(\cdot-o),
 \qquad \|L_*\|_1\le C,\quad \|E_*\|_1\le C_A S^{-A},                 \tag{3}
$$
where $o$ is the trial root, and $L_*$ can be supported within radius $S^5$. There is an important qualification here. The small-time part of (5) of notes/trial-depth.md has mass $O_k(S^{-k})$ **times** $T_F$. To include it in $E_*$ one uses the polynomial upper bound in $t$ on the mass of the unrestricted trial with the artificial killing and takes $k$ sufficiently large depending on $A,\epsilon$ and this polynomial. Alternatively retain the term $S^{-A}T_F*L$ with $L$ of bounded mass. For the shallow part through $2S^2$ use the ordinary trial, the depth monotonicity and displacement moment in (1) of notes/trial-depth.md. The suffix in the remaining bound uses depths $S^2$ to $2S^2$. Its normalized displacement measure has arbitrarily high fixed moment of order $S^{2m}$ for power $m$ by that note. Thus one can truncate the actual suffix majorant first to radius $S^4$ and then discard shifts longer than $S^5$ after extracting the heat, again by the Poisson tail. The latter is a restriction on the **extra** kernel after separating heat time $2S$ from the other random shifts. This argument uses the simultaneous minimum with the displacement majorant in notes/trial-depth.md. The errors lost in the truncation can always be taken with translation-invariant total upper bounds from the ordinary trial or its visit kernel, independently of $F$.


## The choices at an old source

Process one pending jump from an old source $x$, exposing the direction at processing. Count as children the pending jumps emitted when its delivery lands on the old set $F$. If it hits a fresh site, run one absorbed trial from that site and instead count the pending jumps emitted by the subsequent hits at $F$. In this description one can process the hits in a batch after the trial, each producing at most two pending jumps, without revealing their directions. When a trial reaches a size cutoff, treat any interrupted work separately. In the interior the set $F$ is the union of past visit sets. For the initial step require the usual physical retention. All upper bounds below can ignore this requirement, and the terminal emitted steps in the trials have mean profile bounded by convolving the source profile with $P$ (direction and survival independent given a proposed step). Given the history before processing the jump from $x$, the mean child measure at $x+z$ is bounded by
$$
             [2P(z)+2G(z)]\,1_F(x+z).                                \tag{4}
$$
This is a bound at the unmodified law, also after a predictable interruption rule which only removes children. The number of times an old site gives rise to such a pending jump is bounded by its departure count, as these are actual outgoing slots. The estimate uses the fresh instructions at unvisited sites, not independence of the active state on $F$.

Separate the nearest-neighbor $P$ term as its own type. For $G$ use the three regimes below. We aim, at an unmarked site, for upper bounds $a_i$ on the total child mass in each type $i$ and $M_i$ on the mass of the corresponding unrestricted column majorant. For any prescribed large $L$, in addition to the $P$ term with $a_i$ an arbitrarily small fixed constant and $M_i=2$, they can be taken as follows:
$$
\begin{array}{c|c|c}
 |z|\le D^{1/4}& D^{-1/8}& C D^{1/2}\\
 D^{1/4}<|z|\le D^C &D^{-B}& C' D^{2C}\\
 R< |z|\le 2R,\quad R\ge D^C&R^{-B'}& C'R^2 .
\end{array}                                                            \tag{5}
$$
Round the switch to a dyadic scale. Take $B'$ as large as needed depending on $L$, the density exponent $b$ in the induction much larger than $B'$, then $C$ sufficiently large for the first large annulus, and $B$ sufficiently large depending on $C,L$. Only near ranges are included, and a last annulus can be shortened. The column bounds are immediate by the ball bound. More generally these row bounds only require that the indicated kernel integrated against the current $1_F$ be small. This is known before processing, even though a validating exceptional mark may be read much later.

Use an exponent $p=32$. For the good cases choose a fixed multiplier $e$ (the base of natural logarithms) at the $P$ term and in the first regime, $(2+D^C)^L$ in the second regime and $(2+2R)^L$ in an annulus. For fallback at the $P$ term and first regime use $c_* D^{-4}$, in the second $c_*D^{-4C}$, and in the last $c_* R^{-4}$ with sufficiently small fixed $c_*$. Use the good multiplier when the row test holds, and the fallback otherwise, with $a_i=M_i$ in the latter case. For all choices simultaneously,
$$
        \sum_i b_i^2 a_i<1/20,\qquad
        \sum_i b_i\, a_i^{1-1/p} M_i^{1/p}<1/20,                      \tag{6}
$$
where $b_i$ is the chosen multiplier. Indeed for the first regime $-(1-1/p)/8+1/(2p)<0$, and all other inequalities follow by the order of choices and sufficiently large $D$, taking the constant at the $P$ term small enough in advance. The constants in the first small-radius exceptions do not depend on $L$. We now construct the exceptional marks for (5).

## Large jump counts and earlier local heat estimates

Suppose the current experiment has one possible interior input, any number of inputs confined to the external boundary, and deterministic budgets $t^{B_0}$ where $B_0$ is fixed. All assertions on the following marks refer to the interior. Use the large-count test of fuel.tex and its covering argument in dilute.tex. With $k\ge D^{200}$ dyadic, a site with at least $k$ departures and no site within radius $d(k^2+1)$ with more than $2k$ must pass a local test on that ball of probability $\le e^{-k^{1/10}/2}$. The same applies to a prefix. For a dyadic site count choose its largest eligible $k$. Move to such a larger count whenever necessary. The scales increase by factors at least two, so the final successful test is within $C d(k_{\rm final}^2+1)$ and gives a mark whose effective ball can be enlarged by any fixed polynomial in $k_{\rm final}$. Its cost still dominates $d^2\log r$ for any such radius $r$. If $k\ge t^\nu$ for a small $\nu>0$, discard this event globally in the polynomial interior. Its probability including the union over sites and scales is at most $\exp(-t^{\nu/10}/4)$, if $t\ge D^H$ with sufficiently large $H$. This is also enough after tilting by $\exp(t^c)$ if $c<\nu/20$. The test box must be sufficiently large to contain the required neighborhoods up to the largest budget. The same argument applies if jumps are killed following the original physical loss coins. Thus the fixed-rank exception in notes/arrival-paths.md holds with a constant rank exponent essentially $200$.

For a large annulus of radius $R$ in (5), use the dyadic heat time $v$ in $[R^{1/4}/2,R^{1/4}]$. The inductive input needed is a test for the event
$$
                  (H_v I)(z)> C v^{-b}                              \tag{7}
$$
using only data in a ball of radius $v^{C_{\rm box}+2}$, with cost at least $c' v^c$. For clarity, the induction concerns a test with a prescribed large boundary drive and a deterministic budget $v^{B_0}$ on a box of maximum-norm radius $v^{C_{\rm box}}$. If all counts in its one-step neighborhood are $\le v^{B_0}$, the original measure of visited sites inside is bounded by that of the local test, with at most $D v^{B_0}$ prescribed arrivals per boundary site and the one interior input if present. Indeed conditionally on the incoming counts the local prefix can be compared with the maximal such deterministic drive by delaying outside deliveries, exactly as in fuel.tex. A union over all choices of the possible interior input is permitted. Losing the outer part of the heat costs the tail of a Poisson variable of mean $v$ at $v^{C_{\rm box}}$, and one may use the bound on the sum of jumps and visit indicators in the comparison test. If a count is excessive instead, use the earlier jump-count mark enlarged to cover the whole neighborhood and the distance $4R$ to $x$. This enlargement costs a fixed power of its own jump-count scale. Cover a failure of (7) at any point within distance $4R$ of $x$ by a large mark with polynomial radius in $R$. Taking $C$ sufficiently large in (5) (in particular $C c/4>5$), these marks have cost much larger than $d^2\log r$, even after the spatial union. Equation (2) with $A>B'+2$ proves the last row estimate for $b>4(B'+5)$ outside the marks. All radii here can be made at most $t^\rho$ by choosing $\nu$ and then $\epsilon$ sufficiently small in terms of the exponents of enlargement. For a jump-count mark at $k\ge v^{B_0}/2$ arising in the local test, the necessary expansion uses only the exponent $4(C_{\rm box}+3)$ if $B_0\ge1$. One can use the smaller of this polynomial in $k$ and the bound from $R\le S^6$, adding $C d k^2$ to cover the test itself.


## Fixed and intermediate displacements

We need the following consequence of the small-budget-occupation estimate in fuel.tex. For any fixed $B_1>0$ and $C_1>0$, choose an even $\ell$ sufficiently large. Outside large-radius marks one has
$$
                P^\ell J(z)\le D^{-B_1}
                \qquad(|z-x|\le D^{C_1}) .                          \tag{8}
$$
One can also enforce this in a dominating local capped trial on a polynomial box around $x$ with at most $D^{200}$ departures per site and $D^{201}$ boundary arrivals per site, enlarging the polynomial box as necessary. Here is a construction. The constants $A,L$ for the estimate in Theorem 1.1 of fuel.tex with budget $D^{200}$ and accuracy $B_1+3$ are fixed before choosing $\ell$. Apply it with $f=P^\ell(z,\cdot)/P^\ell(0,0)$. The norm is at least $c_\ell D^{\ell/2}$ and the supremum at most one. The mass of $P^\ell$ against the interior input at any time is at most $C_\ell D^{-\ell/2}$ by contraction. The boundary contribution to its heat integral up to $D^L$ is negligible on taking the boundary farther than $D^{C_1+L+5}$. Use a comparison torus large enough, with the cell experiment killed at its outer boundary dominated by this unrestricted calculation, and increase deterministic caps to the random caps there. Choose $\ell$ with $\ell/2>A+B_1+L+20$. The probability of failure is at most $\exp(-D^5)$ even after taking a union over the indicated positions and all possible single inputs in the comparison box. The required density condition follows in the susceptibility window for sufficiently large $N$ depending on $D,\ell$, as in cycles.tex. As before, sites of the original history that might receive more than $D^{200}$ departures in this box are covered by the high-count marks. Enlarge their effective radii to cover the comparison box (by adding a fixed polynomial in $D$ to their natural radii). Its size is fixed before choosing $H$, so all the tests still have radii at most $t^\rho$ in the induction. For counts $k\ge D^{200}$ the costs $k^{1/10}/2$ absorb even this enlargement.

For a nonnegative kernel $k$ consider the actual jumps ever proposed in the indicated system. With $0\le k\le a$, put $Z_k$ equal to the sum of $k$ at all proposed destinations (including any physical losses), and $V_k$ equal to the sum of $Pk$ at the corresponding sources, hence $\langle Pk,J\rangle$. Before consuming each direction the conditional distribution is uniform. Therefore at every prefix
$$
            \exp((v Z_k-(e^v-1)V_k)/a)
$$
is a nonnegative supermartingale for $v>0$, by convexity on $[0,a]$. The kernel here is in absolute coordinates, centered at $x$ when appropriate. Its disclosures occur only within one step of its support. We can use any finite selection of such martingales by averaging. Whenever the support is in the interior, with no boundary inputs, there are deterministic bounds
$$
         \langle k,I\rangle\le a+Z_k,\qquad
         \langle k,J\rangle\le 2a+2Z_k,                             \tag{9}
$$
since each arrival creates at most two departures. The same formulas apply in the dominating capped trial, counting a jump toward the exterior with its proposed direction.

For the $P$ term of (4), choose a small fixed $e_0>0$ so that $P1_F(x)\le e_0$ suffices for (6). Use (8) with $B_1=4$ at $x$, and a fixed $\ell\ge4$.

The estimate $(P^2-\tau\delta)J(x)\le D^{-1/4}$ except for a fixed-radius mark. Indeed this kernel has supremum at most $2D^{-2}$ and its $\ell$-step propagated compensator is at most $P^{\ell+2}J(x)\le D^{-4}$ by (8) at neighbors of order two. At each intermediate power its supremum cannot increase. Apply (9) successively with $v=1$. If $Z_k\le 2V_k + a_0$ for all these kernels with $a_0=10^{-2\ell}D^{-1/4}$, the bound follows by the finite recursion. A violation gives log cost at least $a_0/(2D^{-2})$.

Omit all proposals **from $x$** in the martingale at $P(x,\cdot)$, writing $Z'$ for the reduced destination sum. Its compensator is exactly $(P^2-\tau\delta)J(x)$. Using $v=(\log D)/8$ gives a fixed-radius mark of cost $\ge c_0d\log D$ if $Z'\ge e_0/16$, outside the exceptions already found. Otherwise (9) gives
$$
 P I(x)\le \tau+J_x/D+Z',\qquad
 P J(x)\le2(\tau+J_x/D+Z').
$$
If $P I(x)>e_0$ then $J_x\ge e_0D/2$ and $P J(x)\le4 J_x/D$. Use (9) at $\mathbf1_x$ with $v=(\log D)/4$ to obtain the same cost. A fixed finite mixture covers all these martingales. In particular this proof does not require a $D\log D$ exponent for counts of order $D^{3/4}$ at one site. The high-cost test applies when the required number of occupied neighbors is a fixed fraction of $D$.

For the first regime of $G$, omit the diagonal, costing just $C/D$. Truncate also at the fixed radius $l_5$ of the preceding fixed-power bound. On this fixed ball use (9) at the kernel $2G$ off the diagonal, using the supremum in (1) and (8) on the ball with $B_1=4$. Propagate through $\ell$ steps as for $P^2-\tau\delta$, now with $a_0=c_\ell D^{-1/8}$ sufficiently small, to give row cost $\le D^{-1/8}/4$ outside a fixed-radius mark. The compensator after the $\ell$ steps costs $C D^{-4}$ since the total kernel mass in this fixed ball is bounded independently of $D$. This gives tests of fixed radius and cost $\ge c_0 d\log D$. The constants $c_0,r_0$ needed in the path argument have now been chosen.

For the rest up to $D^{1/4}$ the supremum is $\le C D^{-5}$. Do this comparison in the dominating capped trial used for (8), with $C_1\ge1$. The same argument gives a local-test cost $\ge D^4$ outside the exceptions already found, using $B_1=4$ to overcome the mass $C D^{1/2}$. The mark radius is a polynomial in $D$, not necessarily fixed, and this cost suffices. A union over possible single input positions in the dominating trial has logarithm $O(d\log D)$. For the second regime of (5), the kernel supremum can be taken $\le D^{-B-10}$, since $D^{1/4}$ is beyond any required fixed cutoff. Use (8) with $B_1>B+2C+5$ and $C_1=C+2$, and the same argument with additive slack $c_\ell D^{-B}$. This again costs at least $D^4$ in log and the mark has polynomial radius. Include the test failure for (8) itself. These large-radius marks can be padded to radius at least $D^C$ for the second regime, and the constants can be chosen so their cost dominates $d^2\log r$ and a fixed small power of $r$. This completes (5). In the fixed neighborhood tests we use actual adaptive reveals of the jump directions, not those of an auxiliary exploration. The tests in a polynomial-size neighborhood with cost at least $D^4$ instead use the conditional probabilities of the static events in the auxiliary comparisons. Thus at each step their supermartingales require only the single-site disclosures of the corresponding local data, and disjoint tests can be multiplied.

