# From the local estimates to the block moment

This is a working proof conditional on the heat estimate in notes/spatial-induction.md and the earlier estimates referenced below. No change of law will be used for this step. Constants and moment orders are fixed before dimension unless otherwise stated.

## Setup

Use odd tori of side $N$ and killing $1/N$ as in lace.tex, the extra particle on top of iid Bernoulli$(r)$ sleepers including at zero, $s/2\le r\le r_+$, and **only require** $\chi\le\log N$. All uses of the cutoff in bridges.tex work for this diverging cutoff. Expectation of the range is $\chi$. Let $B$ be the number of vertices in the component of the seed left by deleting all bridges of the multigraph of surviving jumps. Assume temporarily $\mathbb E B^p\le 2$ with $p$ a sufficiently large fixed integer. Use the estimate at each preceding density too, if required by continuity of the spatial norm estimates. The target is an improvement to $\mathbb E B^p<3/2$. It suffices to treat $s+su/D+O(D^{-2})$ in the window of notes/spatial-induction.md as there. We may take $N$ arbitrarily large depending on $D$.

Use an exploration with pending outgoing jumps. Each processed node involves the delivery (if retained) of a single jump from an old site $x$, with its direction selected only then. If the target belongs to the past set $F$ of visited sites, process an arrival there, obtaining at most two ordinary children. Otherwise on a retained step the target becomes the root of a trial with absorption at $F$, using only new sites. It starts with an extra input on the iid sleeper field. The retained jumps of this trial into $F$ and the associated arrivals there are deferred until the end of that trial. Each such arrival creates at most two ordinary children. Include a node without offspring in case of zero output at an old hit, so the number of contacts is at most the number of nodes created. The initial seed input makes its site's jumps new roots. We also permit:

* A trial can be stopped after a prescribed number of emissions, overshooting by at most one at the last arrival. Keep all unprocessed proposals as new roots with directions and physical retention still undrawn. The trial's already generated hits to $F$ are processed at its end as usual.
* Additional independent coins can postpone some trial emissions before drawing physical retention or direction. They are processed separately as new roots without another postponement test.
* Ordinary children in a batch may be declared roots instead, based on the batch, before revealing their outgoing directions. Specify the rules below.

Use the arrival-indexed independent sleep variables and the departure-indexed direction and killing variables. The monotonicity and abelian property for the same initial state show that every actual edge is still drawn once and the final graph does not depend on these extra decisions. A killed jump needs no delivery. Tentative directions into $F$ can be tested on the fly but regarded as **edges added last**, after all internal edges of this trial, in the chronological graph. This gives a connected graph at every prefix, with a new edge introducing at most one new vertex. The trial begins with a single attachment edge to new sites. A trial with immediate old hit has no new sites and can be handled as a contact only.

## Multipliers and the floor of the weights

Use the predictable row tests and multipliers in (4)–(6) of notes/annuli.md. Here the largest possible displacement of ordinary children is at most the trial cutoff plus three. For the large annuli take the heat estimates whenever $R$ is below this cutoff, with $N$ larger than the power of it required for the local comparison boxes and annular smoothing. We need not have the deterministic budgets assumed in that note. At any fixed large count threshold $k_{\max}\le N^{1/4}$, the first site reaching the largest dyadic threshold below it forces a large-count test of fuel.tex, and above $D^{200}$ use the increasing scale argument in dilute.tex. In particular if $k_{\max}=n^e$ for fixed $e>0$ with $N$ a sufficiently large power of $n$, the probability of a violation anywhere up to the first $n^K$ visited sites is $O(n^{-A})$ for any fixed $A,K$, if $n\ge D^H$ for sufficiently large fixed $H$. Use the ball of radius $n^K$ and the bound $\exp(-c n^{e/10})$. For $n=N^\xi$ and fixed $D$ this is negligible to every power of $N$ even on the whole torus. Thus the effective radii for high counts may be bounded by a polynomial in $k_{\max}$ plus the fixed polynomial in $D$ of the intermediate tests. For annular failures the large marks arising directly from the local comparison test have cost $\ge c R^{c/4}$ and polynomial radius in $R$. Each mark has a supermartingale test as in notes/arrival-paths.md.

For each node let the ordinary multiplicative contribution to the weight of a child be $\min(n^\delta,b_i q)$, with parent weight $q$ and type $i$ at its displacement. Root contributions are one. Include the transfers of notes/arrival-paths.md within each ordinary tree (or within the whole forest), and take the maximum of all contributions and $n^{-\delta}$, capped at $n^\delta$. Assign in order of creation, using a fixed order within simultaneous batches and ranks among all nodes at each site. A future delivery cannot change its weight. Conditional on the history before processing a node,
$$
 \mathbb E\sum_{\text{ordinary children}}\min(n^\delta,b_i q)\le q/10. \tag{1}
$$
This uses (4) and $\sum_i b_i a_i\le 1/20$ by (6). For a nonemitting dummy node there is no processing. The sum of transfer contributions to all later nodes from a given node is deterministically bounded by $q/10$.

Call a node deficient if the contributions excluding the floor would give less than $n^{-\delta}$. Such an occurrence requires a **suffix** of the path in notes/arrival-paths.md with charged cost at least $m_*=\delta d\log n/[10(1+C_4)]$. Indeed in the compression from its ordinary root all lower bounds still use the attained weights, including previous floors. The last lower bound uses the pre-floor quantity. Even from a root of weight one or from a cap the total negative logs must be at least $\delta\log n$. Thus the root alternative of smaller total cost is impossible. The suffix argument after (1) in that note gives a test at the endpoint of cost at least $c_1\delta d\log n$.

Here are two precise ways of using this test, without a union over the torus. For suffix cost between $m_*$ and $4m_*$ the support of the combined test can be taken in a deterministic translate $x+Z$ with $|Z|\le \exp(\eta_0 m_*)$ for any fixed small $\eta_0$ (take $L$ sufficiently large and then $D$ large). This is the count of actual possibilities in that proof, including the support of each mark. For an overshoot by one large mark put its cost into a dyadic bin $[m,2m)$, $m\ge m_*$, allowing a change in the first bin by a bounded factor. Count the later portion using cost $O(m_*)$. Keep only the large mark for probability, charging the location of its center and its test support as in that proof. For each resulting bin the cost is at least $c_2 m$ and $|Z|\le\exp(\eta_0 m)$. One can take $c_2>0$ fixed in advance of choosing $\eta_0$ small. These assertions use the cost assumptions and the counting proof, so require no smallness condition on the power of $n$ bounding all radii. For a given bin, the expected number of successful endpoint tests through the first $h$ visited sites is at most
$$
                        h |Z| e^{-c_2 m}.                             \tag{2}
$$
Indeed before first disclosure in its support each test starts at one, at most $h|Z|$ tests are activated, and success has conditional probability at most $e^{-c_2 m}$ at activation. Stopping for each such test may be at the end. Only site data of visited sites are ever disclosed. In particular when $h=n^K$ and $\delta$ fixed small, taking $d$ large in terms of $K,\delta,A$ excludes any deficient node except at probability $O(n^{-A})$, by summing (2). It is enough for the rank and effective-mark assertions in this argument to hold on the event under consideration. The tests themselves are defined unconditionally.

## The largest scales

Take a sufficiently small fixed $\xi>0$ so $n=N^\xi$ permits the local estimates up to every annular radius $2n$ and permits the high-count test with $k_{\max}\le n$. We show that
$$
                       \mathbb P(R\ge n)=O_{D,A}(N^{-A})              \tag{3}
$$
for **every** $A$ at fixed sufficiently large $d$. There is no thinning for this step. Use $\delta=\gamma/d$ with $\gamma>0$ fixed sufficiently small, chosen after the cost constants. Exclude all large marks of radii exceeding $n^{\gamma/d}$, with failure probability negligible to every power of $N$ at fixed $d$. To do so, discard all high counts $\ge n^{e}$ for a fixed $e=e(d)>0$ sufficiently small that even after all prescribed enlargements of the tests the radius is $\le n^{\gamma/d}$. Take $e$ also so small that all ranks are at most $n^{2e}$. This holds since arrivals at any site are bounded by one plus the sum of the neighboring departure counts. For the larger annuli with natural radii exceeding the bound, use the stretched exponential cost and union over the torus. Fixed powers of $D$ fit for sufficiently large $N$.

Combine all tests for the suffix alternative at a given endpoint. By the radius estimate in the counting proof their support is in the ball of radius $n^{C\gamma/d}$ (increase $C$ for polynomial factors and fixed constants). In the case of one large overshoot this uses the imposed radius bound only for that mark, since the others have total cost at most $m_*$. The cost after summing is $\ge c_3\gamma\log n$ for fixed $c_3>0$. Write $\kappa=c_3\gamma$. Decrease $\gamma$ so that the support has size at most $n^{1/20}$, and take $e<\kappa/20$. In fact to use (2) efficiently we need the size of the support to be less than $n^{\kappa/2}$. This is obtained by excluding all large marks of radii exceeding $n^{\gamma'/d}$ with $\gamma'\ll\kappa$ instead, decreasing $e$ accordingly. For the suffix with total cost $O(m_*)$ and the portion after an overshooting mark use the support count $\exp(\eta_0 m_*)\le n^{\kappa/8}$. The extra support of a possible single overshoot at any of its possible positions costs at most $(C n^{C\gamma'/d})^d\le n^{\kappa/8}$ at fixed $d$. Their unions fit in $|Z|\le n^{\kappa/2}$. Take $0<\kappa<1/20$. By (2) of notes/rare-arrivals.md, now for unweighted counts (rescale the constant weight), except with probability at most $(1+|Z|^2)e^{-n^{1/4}}$,
$$
       \#\{\text{sites passing this test}\}
         \le C n^{-\kappa}|Z|R+C(1+|Z|^2)n^{1/4}.
$$
It follows that the number of deficient nodes on $R\ge n$ is at most $n^{-\kappa/4}R$, counting ranks as well. All the preceding exclusions are negligible to every power of $N$.

Take a trial size cutoff $n^\sigma$ with fixed $0<\sigma<\kappa/20$, and $d$ large enough that $\delta<\sigma/10$. By the marked tree bound with three marks (or more) and $\chi\le\log N$, the mean number of unfinished proposals made new roots per processed node is $\le C n^{-2\sigma}(\log N)^5=o(n^{-\delta})$. The bound follows by comparing with the unabsorbed unconstrained trial which has $\mathbb E (1+J)^3\le C(1+\chi)^5$ by the block cut, using also the departure moment in a block. Thus the sum $X$ of the ordinary capped contributions at that node plus the number of its new interruption roots has conditional mean at most $q/5$. It is bounded by $C n^{\sigma+\delta}$. The exponential supermartingale for bounded nonnegative increments gives, with error probability at most $\exp(-n^{1/3})$,
$$
                   \sum X\le (2/5)\sum q + C n^{1/3+\sigma+\delta}.
$$
For example exponentiate each increment divided by the upper bound, subtracting twice its conditional mean in those units, and use the maximal inequality at the final processing time. The sum of weights is at most two plus this left hand side, the transfers and the contribution of deficient nodes. Hence if $R\ge n$,
$$
 \tfrac12\sum q\le 2+C n^{1/3+\sigma+\delta}
                              +n^{-\delta-\kappa/4} R .
$$
But $R\le 1+C n^\sigma \#\{\text{nodes}\}\le 1+C n^{\sigma+\delta}\sum q$. This contradiction proves (3). In particular even $\mathbb E[B^p;R>N^\xi]$ tends to zero by $B\le N^d$, for fixed $d$.


## Smaller scales

Fix $a=1/100$ and $\eta=a/50$. Take an integer $k>100/\eta$ and $\omega=\eta/20$. Require the local heat exponent $b$ sufficiently large in terms of these. All these choices precede the high block moment $p$ and the dimension. Take $p$ sufficiently large for the preceding work and $p>1000/\eta$ and large enough to allow all powers through $k$ of departures in a block, with outgoing slots. Write $K=2p+12$. We prove for $D^{H_*}\le n\le N^\xi$, $H_*$ fixed sufficiently large, that
$$
                     \mathbb P(n\le B<2n)\le C n^{-p-2}.             \tag{4}
$$
The dimension can depend on $H_*$, and $\xi$ can be decreased for all comparisons. Use separate schedules at different $n$.

Exclude $R>h=\lceil n^K\rceil$ by the range tail in mergers.tex at cost $O(n^{-p-5})$. Also exclude departure counts above $n^\eta$ up to this number of sites using the large-count estimate above (take $H_*$ sufficiently large). Use the trial cutoff $n^{1/4}$ and postpone trial proposals independently with probability $n^{-a}$. Use the floor and cap with $\delta=\eta/4$. By (2) with $d$ sufficiently large and $n\ge D^{H_*}$ there are no deficient nodes except at probability $O(n^{-p-5})$. The ordered transfer rule operates within each ordinary tree only. The ranks can always be global.

At the dyadic heat time $v$ just below $n^\omega$, we can require
$$
                   \sup_z H_v * 1_F(z)\le 2 v^{-b}                   \tag{5}
$$
throughout, at cost $O(n^{-p-5})$. Indeed for earlier sites $F$ in the ball of radius $h$ it suffices to use poles within distance $v^2$ of that ball, by the Poisson tail. Compare to the local experiments of notes/spatial-induction.md as for (7) of notes/annuli.md using the jump bound, with $\omega B_0>\eta$ and $\xi$ sufficiently small. The union over $(C(h+v^2))^d$ possible poles is paid by the stretched exponential. This only concerns $F$ made of previously visited sites, with no exterior.

### Conditional bounds for a trial

Use $T_0$ for the unabsorbed trial with both physical killing and postponements counted as losses, and $\chi_0$ for its mean range. Then $\chi_0\le C n^a$. Indeed a site in the trial without postponements at bridge depth $i$ can still be reached after thinning only when all its $i$ ancestral bridges survive. The expected number of sites per level before thinning is bounded by intrinsic.tex. The same argument, or the tree of cuts, gives
$$
            \mathbb E(1+J_0)^j\le C_j (1+\chi_0)^{2j-1},\qquad
                         1\le j\le k .                               \tag{6}
$$
Here $J_0$ counts even the proposals lost to thinning. In this cut bound display each block carrying marks and each branching block. Their number is at most $2j-1$ since each leaf carries a mark and each unmarked block branches. The displacement from the initial site or a distinguished outgoing bridge endpoint to the entrance of the next displayed block has cost at most $a_0^{-1}T_0$ by the leaf cut, with $a_0=(1-r)s$. This includes the possibility of zero intervening displacement. At the displayed block the total mass including the choice of marked departures and outward slots is bounded using the block moment and the departure bound. Dropping all disjointness at the cuts gives (6).

For any past set $F$ satisfying (5), the number $O$ of hits to it from a trial has
$$
                         \mathbb E O^k\le C_k n^{2k\omega}.            \tag{7}
$$
For the comparison, ignore the size cutoff and restore absorption hits in the unconstrained thinned trial. The number of arrivals at a site is at most one plus departures there when visited. Thus each of $k$ ordered marks in the same diagram as in (6) requires membership in $F$, with multiplicity bounded by one plus departures at that site. Fix the bounded joint measures at the displayed blocks first. Assign each free displacement kernel to a path to a descendant marked slot, by continuing at each fork through the first child toward a mark, stopping when reaching a block carrying a mark. This partitions the free kernels into paths of positive lengths $j_\ell$ ending at marks, $\sum j_\ell\le2k-1$. Sum paths starting with those hanging off others, retaining just their terminal membership requirements. Each costs at most
$$
   \sup_z T_0^{*j_\ell}*1_F(z)
           \le C_k\big(v^{j_\ell}+\chi_0^{j_\ell} v^{-b}\big)
           \le C_k n^{\omega j_\ell}.
$$
The estimate is the positive heat integral in (5) of notes/late-rewards.md, applied to the extra killing. For combined heat time below $v$ integrate the simplex volume, elsewhere extract $H_v$ and use (5). This needs $b\omega>2ka+1$. The product proves (7), also for a random initial step of the pending node at a given source. A direct old hit gives just one.

Call a batch exceptional in any of the following cases:

1. The trial reaches its size cutoff.
2. It has a block of size greater than $n^\eta$ in the internal retained graph on new sites.
3. There are more than $n^\eta$ ordinary children, including the nonemitting ones.

On an exceptional batch reclassify all ordinary children as new roots. By the size cutoff this makes at most $C n^{1/4}$ such roots and unfinished proposals together, with the same upper bound on the number of new vertices. The decision requires only the outcome of the batch before descendant processing. Given the past satisfying (5), the conditional probability of an exceptional batch is at most $n^{-20}$. The size probability follows from (6) with room. For the internal blocks, the graph is contained in the unconstrained thinned trial, so a block remains inside some block of the larger graph. Cutting at the entrance of any such large block bounds the probability by
$$
             C\chi_0 \mathbb P(B>n^\eta)\le C n^{a-p\eta}.
$$
The absorption and size comparison uses the thinned trial, and for the root-block probability monotonicity then permits the full test. Finally the last case follows by (7) and Markov's inequality, since the number of children is at most twice the number of contacts.

### Counting exceptional batches and ordinary nodes

Every processed node whose source will be in the final seed block has depth at most $2n$ at processing on $n\le B<2n$. This follows by taking a simple path to its source in the current graph. The path cannot cross a final bridge, since both endpoints are in the same final block. Its length is less than $2n$. The event that the current depth is at most $2n$ is known before the processing. Such a source lies in the final $W_{2n}$ in the notation of intrinsic.tex. By the $p$th moment bound there,
$$
               \mathbb P(|W_{2n}|>n^4)\le C n^{-2p-1}.
$$
With the count bound, at most $n^5$ actual pending jumps can be processed from these sources. Apply the conditional probability bound at the first $n^5$ attempts passing both the depth and (5) tests. By iterated conditioning the probability of at least $\lceil n^{1/10}\rceil$ exceptional batches among them is at most
$\binom{\lfloor n^5\rfloor}{\lceil n^{1/10}\rceil} n^{-20\lceil n^{1/10}\rceil}$,
which is negligible. These trials need not be selected by final membership.

Within one ordinary tree sum the capped ordinary contributions in (1), denoting their sum on processing one node by $X$. It is always zero on an exceptional batch and otherwise bounded by $n^{\eta+\delta}$. Use the bounded-increment exponential bound as above with failure probability $e^{-n^{\eta/2}}$, starting at the tree's creation, and predictable selection of its own nodes. Then
$$
                  \sum X\le \tfrac15\sum q + C n^{3\eta/2+\delta}.
$$
It suffices to union over the first $C n^{K+2}$ trees, by the range and jump bounds (including the nonemitting nodes). In the absence of deficient nodes the sum of weights is at most one plus this left side and $\sum q/10$ for the transfers. Thus **every** such ordinary tree has at most $n^{3\eta}$ nodes, including its root, using $q\ge n^{-\delta}$.

Every ordinary contact puts the source of its initiating pending jump and the old destination in the same component after deleting bridges. In fact before the initiating jump they were connected through the old graph. A fresh trial gives a second path via its attachment, new sites and final contact. For a direct contact the single edge gives it. The case of the same endpoint is automatic. Thus both endpoints are in the final seed block or neither is, also for the reclassified contacts. Every new site of a batch that is in the final seed block requires its initiating node there too, by the path to the seed through that node in the graph of the batch. This applies also to the source of any interrupted work.

The number of randomly postponed jumps from sites of the final seed block is at most $n^{1-a+2\eta}$ except at negligible probability on the events under consideration. Assign independent postponement labels in advance to **all** departure slots, even those not tested for postponement. The graph of the full abelian avalanche and all its slot counts are independent of these labels. There are at most $2n^{1+\eta}$ slots in the block. Apply the binomial tail to their labels without conditioning on any schedule-dependent good events. There are at most two initial roots, and $C n^{1/4+1/10}$ roots in the final seed block due to interruptions and reclassifications. The total number of contacts belonging to the final seed block is therefore at most $n^{1-a+6\eta}$ for large $n$. Indeed each contact creates at least one node and all ordinary relatives have the same final block membership.


### Counting the bridges erased at each contact

For the schedule here a variant of mergers.tex gives, for each fixed integer $l\ge48$ and $m\ge l$,
$$
 \binom m l\mathbb P(M\ge 2m,\ R\le h)
   \le C\,\mathbb E[|W\cap\{|x|\le h\}|^2]\,\|T^{*l}\|_\infty
   \le C_l h^6 .                                                     \tag{8}
$$
Here $M$ counts the largest number of bridges removed at one edge addition. To see this, select $l$ bridges of the longer directed arm of the path that is closed. Record the successive far ends and the closing destination, all in the spatial ball of radius $h$. Use the independent copies assigned on discovery in the proof there. Each part of the prefix receives exactly its first input from outside, except for the closing edge. Restrict the part to its own processed arrivals and use a leaf at the designated outgoing slot leading to the next part. Any other held deliveries can be delayed. The separate experiment contains all these visits and the closing jump when generated at its source. In particular when a direction into the old set was drawn in advance but the edge added last, the jump is still an emitted slot of this source and its destination is visited in the separate experiment when delivered. Orders of processing are immaterial for inclusion in the unrestricted test. Conditional leaf replacement at the first cut costs $a_0^{-1}$ as usual. This gives (8) with the **full** two-site probability in the first copy and the spatial ball in place of the original breadth-first restriction. To bound the second moment use the three-$T$ tree bound. Write $f=T*1_{\{|x|\le h\}}$. Then $\|f\|_\infty\le C h^2$ and $\|T*f\|_\infty\le C h^4$ by (5) of notes/late-rewards.md. With offsets fixed in the bounded factors use one of each estimate. Young's inequality and the spatial norm with exponent $l/(l-1)$ in holes.tex give the remaining bound in (8).

Take $m$ comparable to $n^\eta/2$ rounded down and $l\eta>6K+p+5$. Its size places a requirement on dimension but no corresponding order on the block moment. Thus $M\le n^\eta$ outside an event of probability $O(n^{-p-4})$. Start with the seed as a singleton and regard each fresh trial's internal blocks as units. Before adding the contacts of this trial, those blocks are joined to the preceding graph by a single attachment, so they are precisely the new components left after deleting bridges. Each contact that combines components lowers their number by the number of bridges it removes. All components combined by any contact eventually lie in one final block. Consequently the total number of internal units in the final seed block, including the original singleton, is at most
$$
                       1+n^\eta n^{1-a+6\eta}.
$$
Ordinary internal units contain at most $n^\eta$ sites, and all exceptional batches counted above together contribute at most $C n^{1/4+1/10}$ sites in this block. Hence $B<n$ for large $n$, a contradiction. This proves (4) subject to the invoked estimates.

### Moment improvement

Sum (4) over dyadic intervals from $D^{H_*}$ up through $N^\xi$. This contributes $O_p(D^{-2H_*})$ to the $p$th moment, and (3) covers the remaining tail. For the smaller scales use the fixed edge thresholds of cycles.tex, taking a fixed threshold larger than $2p H_*+10$, since $B\le1+$ the number of internal edges. Each fixed nontrivial threshold has probability tending to zero and the large fixed threshold costs $O(D^{-p H_*-4})$ before the polynomial cutoff. Thus the moment is less than $3/2$ for all sufficiently large $D$ and $N$ given $D$. All polynomial thresholds, moments and error powers in (4) are fixed before $D$. In (3) the small exponents depending on $d$ are used only to discard stretched exponential tails at fixed $d$ and $N\to\infty$.

At the lower end of the window one can compare to $r=s+su/D-C/D^2$ with a fixed sufficiently large $C$. A polynomial mean and high moment bound on the full unabsorbed size follows there by the polynomial subcritical estimate in tilt.tex and its torus version in cycles.tex. Choose the polynomial cutoff large and combine with the same fixed-threshold argument. Continuity in $r$ on the finite torus now closes the block hypothesis through the whole window, as long as the earlier local estimates and the base are verified.

