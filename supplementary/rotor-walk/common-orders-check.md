# common-orders: check of the whole proof

This check was written by an AI model. No person has checked the proof. It is the own check of the agent that wrote the text; no separate referee report covers the text.

The source that was checked has SHA-256 `c2f5e6673959509663753d1d234cf2d67aef465d6d5076059ed99ccb740f269a`. The file [common-orders.tex](common-orders.tex) here has SHA-256 `9a4352f6d2984e8dd7b6490fcecb99a073faefd0bb9ccf990186afcf631ca482`. It differs from the checked source only by three comment lines at the top, the label on every page, the notice on page 1 and the section "Provenance of this text". Line numbers below refer to the checked source; from the first section to the end of the last section, add 12 to find the line in the file here.

The check file was converted from LaTeX to Markdown; links to files that are not in this repository are now plain words and links to check files point to their Markdown versions. The other source checksums below are those of the sources as they were checked; the files published here differ from them in the same way. Nothing else was changed.

The check is dated 12 December 2026.

I checked the argument for the two theorems in
*Drift and Brownian fluctuations of the Eulerian walker in high
dimensions*. I am also the author of the argument. No independent
referee assessment or formal verification is claimed. I identify
the checked files by SHA-256 below. Section, result and equation
numbers in this review refer to that manuscript.

`common-orders.tex`\
`c2f5e6673959509663753d1d234cf2d67aef465d6d5076059ed99ccb740f269a`\
`velocity_coefficients.py`\
`582373d2df88b0e7f888e23ac0defa1a80408292a77eadb9d2a87feb842f058e`

## Meaning of the two conclusions

There is a single cyclic permutation on the signed unit vectors, even
when it fails to commute with negation. A translation preserves the
rule. The law is annealed with respect to independent uniform
directions, and the first jump out of a site uses the successor of
its initial direction. Since this is a permutation the first jumps
have the required product law. The process starts at the origin
and uses one walker.

Theorem 1 must provide a deterministic velocity, almost sure convergence
to it after dividing by time, and a nondegenerate path limit after
centering. Sections 2--8 suffice. Theorem 2 requires the sign of the
velocity for specific orders, which additionally uses Sections 9--10.
A time-one failure in the uncentered question follows from any nonzero
velocity by the strong law. For zero velocity the path result needs
no change of centering. No part of the example allowing different
orders at different sites in the earlier manuscript is used here.

I checked for circular dependence between the spatial and time arguments.
At radius $R$ admit the window estimate only below $R$. Through
$T=100R^2$ run an induction on the length $n$ of an empty-history
walk. The temporal inputs below $n$ are (3.1), (3.2) and estimates
already derived along with them. The projection used at $n$ depends
on the deterministic mean at $n-1$, with no conditioning on a realized
trajectory. This gives the coupling, then (3.2) and the delay and
moment bounds, then (3.1) for all main projections. The tube argument
uses only the resulting finite horizons. At $R$ one can therefore
choose a main projection meeting (2.3) and also construct a random
auxiliary matrix using $a_T$. Only after the spatial induction closes
does one pass to infinite time.

## Exposure, windows and short paths

The exterior strategy is adapted to the departures, with the external
randomness initially available. At a fresh time the next direction
remains uniform even if that time and location were selected adaptively.
The position before departure is known, including at the first time of
a trial. Later departures at a given site are completely determined.
Replacing fresh directions by the independent time sequence thus
preserves the walk law. The time coupling of two walks is used only
for claims about their joint construction or individual marginal laws.

**Restriction.**
The smaller domain in a spatial restriction is strictly interior.
An exit followed by an arbitrary large-domain reentry cannot teleport
into it. Any first return to it must be at an internal boundary site.
Exterior instructions for the restriction can be supplied as independent
external randomness. The simulation of the exterior, including an
infinite failure to return, requires only these and past local
departures. The event of no return is measurable as a countable
intersection. One may extend a stopped history for upper bounds
on witnesses in the observed prefix. If there is no visit at all
there is no witness. These arguments require neither finite fibres
of $P$ nor probabilities conditional on a particular exterior trajectory.

**Exit lists.**
For Lemma 2.2 the site is selected before seeing its first direction.
Each of the $N+1$ targets on its list is individually uniform over
the neighbors. Against fewer than $N(N+1)$ previous entries the
union bound is at most $N(N+1)^2/q$ even though the slots of a list
are dependent. Requiring marks at specified discovery indices thus
has probability at most this bound raised to the number of indices.
No reordering after looking at the lists is allowed in that probability
calculation. For the deterministic part, unmarked arrivals at a
target number at most one and a particular marked source sends at
most one, by distinctness within a list. Consequently each marked
source that sends into $E$ has at most $b+2$ departures, allowing
the initial vertex. At targets in $E$ every excess visit is charged
to a marked arrival, apart from one possible excess from the initial
vertex. This proves the stated $b(b+2)+1$.

**Ordinary windows.**
For Lemma 2.3, $m=\lfloor\sqrt n/20\rfloor\le R/2$ and
$100m^2\le n-1$ for large $n$. Then $m^2\log^4 m>n$ eventually.
The integer net includes centers within one of the projection of
every site reached by time $n$. There is room for all the relevant
earlier sites since $1+w_m+m<10m$, and the starting site is within
the central radius $m$. The polynomial net cost is absorbed into
$C\exp(-c\log^2 n)$. In a length $w_n$ window the remainder after
partition into length $w_m$ windows is a vanishing fraction.
Larger radii obey (2.2) by $n\le m^K$. When $m<R_{\min}$, $n\le C d^{2a}$
and all the size bounds follow from $n\le d^{1/20}$. Failure
needs at least a constant times $\sqrt{w_n}$ marks, so its
probability is bounded by $(C n^4/d)^{c\sqrt{w_n}}$.
These estimates are uniform even at the bottom of the induction.

## Estimates in empty history

**Projection at length $n$.**
Let $h=2\epsilon$. At a balanced merge of $l$ copies of a block
of length $t$, the errors summed by levels are at most
$$C(lt)^h\sum_{j=0}^{\lceil\log_2 l\rceil}2^{(1-h)j}
       \le C' l t^h .$$
For $N=lt+r$ the error on adding $r$ is $O(N^h)$. After multiplying
by $t/N$, both contributions are $O(t^h)$. The coefficient of
the shorter error in the induction of Lemma 3.1 is
$(t/N)(r/t)^h\le x^h/(1+x)$ with $x=r/t$. Its maximum on $[0,1]$
is strictly below one. This proves the near-linear estimate with
the same constants for every horizon. Grouping $d$ inputs into
$k+1$ groups gives normalized squared singular values differing
from $1/(k+1)$ by at most $1/d$. Multiplication by the orthonormal
rows keeps the Gram bounds as quadratic form bounds and entries
bounded by one. The projected mean is at most $C_3t^h$ up to $n-1$
by killing $a_{n-1}$. For the finite set of lengths where this
does not imply (2.3), the first-repeat coupling gives the required
bound by increasing $d$. None of this uses a putative limiting velocity.

**Avoidance and cuts.**
At times $j\le D_0$, the chance of a repetition in the comparison
walk is at most $(D_0+1)^2/q$. At most $d^{1/20}$ targets matter
since $D_0^K\le d^{1/20}$. The further cost is at most
$D_0d^{1/20}/q$. At $D_0<j<n$, a step bound of one in maximum norm
allows at most $j^K$ relevant physical sites, and the tail
$\sum_{j>D_0}j^{K-p}$ tends to zero. These bounds work for truncated
cylinders too, since for $j>L$ only sites up to $L$ are tested.
The temporal induction has already proved the required atoms.

Two walks in Lemma 3.2 can search using their actual prefixes. The
simultaneously relaxed time is a stopping time before its next
instruction, so a walk driven from then on has fresh law. Until
it meets a translated past, positive-time revisits use only
directions in the new segment, which are identical up to translation.
Restarting after a step disagreement therefore has conditional failure
probability at most $1/2$ at each trial. There is no conditioning on
the event that windows are good. That event is used afterward, since
two subsets of density $0.8$ must intersect. The search cost through
$\lceil\log^2 n\rceil$ failures is bounded by $n^{2\epsilon}/2$ for
large $n$. A single disagreement changes positions by at most two
in $\ell^1$. This gives (3.2) with an absolute constant by expectation.
Cuts from right to left use a prefix whose displacement may change
on the next cut, but increments of separated pieces are unchanged.
The tail estimate applies even for short prefixes by the trivial bound
when twice their length is at most $n^{2\epsilon}$.

**Delay.**
The proof of Lemma 3.3 counts a hit even when the two steps there
coincide, then charges only the step at the hit before restarting.
A failure after $h$ common steps needs a hit by a fresh walk
at a time at least $h$ and below $n$, so the earlier atoms suffice.
For $d^{1/10}\le n\le d^{10}$ the delay cutoff
$h=\lfloor L_d/(10\lceil\log^2 n\rceil)\rfloor$ satisfies
$h=d^{1/100+o(1)}$. The total cost for these failures is at most
$d^{10-5999/100+o(1)}$. Search costs are $O(n^\epsilon\log^2 n)$,
which is $o(L_d)$, and short failures consume at most
$L_d/10+O(\log^2 n)$. Thus the bound $d^{-35}$ is justified,
uniformly in the cut.

**Sparse rows.**
I checked the variance estimate also for $f=e_i^{\mathsf T}$,
where an error independent of $d$ could swamp the variance.
Given a single input, every possible simple walk return still
requires another independent direction to take one prescribed value.
For fixed $i,r$ the mean square of $f\sigma^r V_i$ is $1/d$ for
any unit row. Summing over the $n^2$ possible ancestors and powers
on the repeat event bounds the step error squared in expectation
by $C n^4/d^2$. The relative root error in a whole path is
$C n^{5/2}/\sqrt d=o(1)$ up to $d^{1/10}$.

For the middle range reset before the last $L_d$ steps leading to
a tested endpoint. That step is at delay $L_d-1$ and is bounded
by one in absolute value. The elementary bound from $L_d^2$
possible inputs and powers plus $d^{-35}$ gives second moment
$O(L_d^2/d)$. This is a marginal assertion, so it applies to
both walks in a cut. The $L^2$ error summed over the first $L_d$
steps following a cut is $O(L_d^2/\sqrt d)$. For later steps it is
at most $2n d^{-35/2}$. In units of $\sqrt{n/d}$ the first bound
is at most $C d^{-0.03}$ and the second at most $2d^{-12}$.
Above $d^{10}$ the crude relative error is at most
$C d^{1/2}(d^{10})^{-1/2+2\epsilon}$. All three bounds sum on
the balanced descent with geometric factors independent of $d$.
The reverse triangle inequality in (3.6) uses the centered error,
whose $L^2$ norm is at most that of the uncentered one. This
verifies (3.4) without using symmetry.

**Fourth moments and boxes.**
For a row bounded by one in maximum norm the variance is at most
$2n$ by (3.4). Independence and centering leave the mixed fourth
term at most $24ij$. Since $(i^2+j^2)/n^2\le5/9$ for balanced
nonempty splits, the constant can absorb the order $n^{2\epsilon}$
coupling error in $L^4$. For the maximum, centering each prefix
introduces a deterministic discrepancy no larger than the expected
maximum discrepancy. At level $l$ the maximum of the centered errors
and full displacements has fourth norm at most
$C2^{l/4}\sqrt{n/2^l}$. A prefix uses at most one of each per level.
The geometric sum proves both bounds in (3.5).

For (3.7) the block length is of order $n^{7/10}$, and the aggregate
coupling error is at most $n^{2/5}$ except for the stated tail.
The variance lower bound is $s|\theta|^2/(6k)$ by (3.4).
Taking differences of two independent copies removes the entire
mean in the cosine test. On the indicated frequency cube the fourth
order error divided by the quadratic scale is $O(m^3 n^{-1/10})$.
This tends to zero also for $m=\lfloor\log d\rfloor$ when $n\ge d^\gamma$.
The product of squared sinc functions majorizes the box indicator
up to a factor $C^m$ and its frequency density is bounded by
$(CH)^m$. Integrating the Gaussian bound gives $(CH/\sqrt n)^m$.
With $h=1$ this absorbs $n^{-6000}$ since $k/10=20000$.
With $h=0$ in the growing-dimensional case it yields (3.8).

All constants producing (3.7) after fixing the trial bound $1/2$
are independent of the cutoff $n_0$. Take $n_0$ large enough first,
then take $d$ large enough for $D_0\ge n_0$, the trial bound,
eligibility at bounded lengths and the delay estimate. Thus the
implementation of the induction is consistent.

## Diffusive events on finite horizons

I checked that the Brownian argument supplies estimates to the
induction without assuming either theorem. For a fixed number of
cuts the maximum error divided by $\sqrt n$ tends to zero in $L^1$,
hence also with separate centering of the pieces. In the independent
concatenation the chance that some one of $h$ pieces exceeds
$\eta\sqrt n$ from its start is at most $C/(\eta^4 h)$.
An interval of rescaled length $1/(2h)$ meets at most two pieces
in positive length for $n\ge2h$. This gives tightness. A fixed
partition can next be treated by the joint characteristic functions,
since the centered endpoint difference for one additional step is
bounded by $2J$. Limits have stationary independent increments.
Second moments pass by uniform integrability, and fourth moments of
a limiting increment of length $s$ are bounded by $Cs^2$ by lower
semicontinuity. These bounds give continuous additive covariance and
the Lindeberg condition under subdivision. This proves the asserted
Brownian identification even when the matrices and dimensions vary
along the finite horizons, fixing the output dimension.

Eligibility only enters when removing centering for events in physical
time, with projected scaled error $O(n^{-1/4})$. The covariance
interval $[(c_k/2)I,4I]$ follows from (3.4) and the Gram bounds.
Uniform tube probabilities follow by compactness, using an open
tube of half the radius in the limit. In particular the exponent
$C_*$ can be fixed from Brownian motion before choosing $\lambda$.

**Late hits.**
On a dyadic interval of start $s$, let $b=h/\sqrt s+s^{-1/10}$
as in Lemma 4.2. For small $b$ the ratio of the multiple cut error
to $b^{1/4}\sqrt s$ is bounded by
$C s^{2\epsilon-1/2+9/40}=o(1)$. There are $O(b^{-2})$ pieces of
length at most $2s b^2$. The total fourth moment cost for an
excessive displacement is $O(b)$. Otherwise a hit needs a mesh
position within $C b^{1/4}\sqrt s$ of the target, tested using (3.7).
Here $s^{2/5}/\sqrt s\le b$. The union bound is
$O(b^{k/4-2})+O(b^{-2}\exp(-c\log^2s))=O(b)$, and summing over
dyadic starts gives the claim.

**Ball entry.**
For simple walk the variance in an inward unit direction is at least
$c_k$ and the step norm at most $J$. Symmetry supplies a fixed
positive probability of a fixed positive inward component. Taking
a fixed run of such steps gives the initial depth $s_0$ without
leaving the open ball after the first step for large $L$.
At depth at least $s$, the line segment moving toward the center
by $\min(3s,\text{distance to center})$ stays at least this deep,
and even with the two errors of $s/8$ its endpoint reaches depth
at least $\min(2s,L/2)$ when $s<L/2$. The simple walk test up to
a fixed $s_1$ transfers by first-repeat comparison. At larger $s$
one multiplies the preceding probability by $\beta$ using an
independent block and subtracts an unconditional error
$C\exp(-c\log^2s)$. This is smaller than half the indicated
polynomial lower bound at all these scales by taking $s_1$ large.
The time through a test is comparable to $s^2$, by the geometric
series. Thus $h_L\asymp L^2$ is deterministic and eligibility
through $h_L$ suffices. The comparison in (4.1) does not need
eligibility, since it estimates differences of two paths. Its dyadic
union is summable starting at the fixed cut.

## Capacity and the occupied cells

**Adapted trials.**
At a fresh departure in $U$, staying in $D$ and avoiding $A_i$
at all positive times in the test makes its law identical to that
in empty history up to failure. In particular a test that would exit
is already lost before any reentry decision. Including the fresh
site in $A_i$ is harmless and prevents a return during success.
The individual probabilities decrease as the set grows. In each
residue class modulo $m$, the next trial is at least $m$ later.
If it occurs through time $H$ relative to the previous one it
certifies that trial's failure. Otherwise the outcome is known by
then as well. This gives the adapted exponential supermartingale
with multiplier $\exp((1-e^{-1})p-I)$ of conditional expectation
at most one. At most $1+b_R/R^2$ successes occur, since only
the last can run past the budget. The maximal inequality and the
residue union prove Lemma 5.1, including infinite waiting times.
The number of integer center-radius choices is polynomial in $R$
with fixed exponent.

**Escape geometry.**
I checked both radius regimes of Lemma 5.3. For $r\le\rho R$
the starting projection is within $3.01R$ of the center, in maximum
norm. For larger $r$ it is within $4R$. Thus the path toward zero
and then holding there with error $R/4$ gives (5.2), with the
intermediate margin needed only from time $R^2$ in the large case.
For the small case the cost of moving farther than $r$ in the first
$\lfloor\alpha r^2\rfloor$ steps is $O(\alpha^2)$. The late cost
for (5.4) is $O(M^{-1/2}+m^{-1/10})$. We can first choose $\alpha$
and $M$ and then $\rho$. Both regimes have $s_0\ge c r^2$.
If (5.3) fails during (5.2), a relevant $P$-cell lies within
$r+s+10s^\lambda$ of $u$ and in the central region of radius $4R$.
The simultaneous count or the large-radius covering gives at most
$Cs^{500}$ cells, since the covering is needed only for $s\ge cR$.
Inflation costs at most $Cs^{k\lambda}$ cells per cell. Thus (3.1)
gives a summable cost $o(1)$ from $s_0$ on. This estimate uses only
the counts for $P$, even if $F$ has twice as many rows.

**Last exit.**
For the continuously interpolated path the last point at distance
at most $L$ from $FA$ is exactly at distance $L$. Its rounded time
$t$ lies between $L/J$ and $s_0$, with distance of the rounded
location from this point at most $J$. The chosen nearest $z$ lies
in $U$ because $L+J=o(r)$ and (5.4) holds through $s_0$ in the
small case. For each fixed $t$ at most one prefix event $B_{t,z}$
holds. It uses a last point through $t$ only. The fact that it is
also last up to $s_0$ is used separately on $G_{x,t}$.

Given the entire first walk the second walk's independent initial
steps have entry probability at least $L^{-C_*}$ on the indicated
prefixes. Given the prefix through $t$ alone its whole law is the
ordinary one, since the shared tail starts with unused instructions.
For (5.6) compare both with their reset tails. They have the same
increments after the aligned cuts. The two errors are bounded
unconditionally for the first walk and given the prefix for the
second. One must pay these errors once per candidate time. Their
sum is $O(r^2\exp(-c\log^2r))$ since $h_L\asymp r^{2\lambda}$
and $t\ge r^\lambda/J$. No error was estimated conditional on a
future last exit.

Through $s_0$, the displacement error including $L/2+J$ is
strictly below $L$ by $6\epsilon<\lambda$. Later it is at most
$(t+j)^\lambda$. Entry avoided $A$ at all earlier positive times
by the open ball. The time shift satisfies $t\le R^2$, $h_L=o(r^2)$,
$t+H\le12R^2$. Thus the desired spending interval fits inside the
inner part of (5.2), the late portion after $m$ aligns after $m/2$
in the small case, and all spatial errors fit in the stated margins.
Dropping $G_{x,t}$ and the entrance event after proving success
allows the prefix probability to multiply the ordinary success
probability.

**Counting.**
With one representative per $F$-cell, translation by a common
displacement can leave at most $C L^{2k}$ representatives within
distance $L+J$ of any one $Fz$, by counting the original cells in a
translated ball. The number of candidate times is $O(r^2)$.
Since $\lambda(2k+C_*)<1$, (5.7) gives the claimed $C r^3$ cost
in capacity. The trial bound has $m=O(r^2)$ in both regimes.
For $r\ger_*$, $C r^5\log^4 R<r^{500}$. This closes the first
violation for $P$, as a count rises by at most one per departure.
It then gives the count for each fixed admissible $F=(P,Q)$ at
$r=r_*$ with just the short eligibility assumption.

## Counting physical sites

**The perturbation.**
Here I specifically tested the case in which many sites in a single
$P$-cell lie along $a_T$. An extra projection killing that vector
exactly would not separate them. The additional $L^{-2}B_0$
ensures conditional randomness in every direction. Before this
perturbation the second Gram block differs from $I/(12(k+1))$
by $o(1)$ in probability even though $O$ depends on $A_0$.
This follows by bounding the operator errors in the entire Gram
block for the $k+1$ rows before multiplication by $O$. The same
argument controls the cross block. After normalization by $\sqrt d$
the perturbation has operator norm at most $\sqrt k L^{-2}$.
All entries are bounded by $1/2+L^{-2}$. The lower spectral bound
$c_k$ allows these errors for large $d$. Lemma 3.1 through $T$
contributes $C_3t^{2\epsilon}$ in (2.3) and the residual mean
contributes at most $tL^{-2}$. For $t\le h_L$ the latter is
bounded uniformly, so comparison at a fixed number of short times
suffices for the remaining lengths. Both admissibility and eligibility
are thus compatible with (6.2).

**Pair counts.**
After conditioning on $A_0$, the $B_0$ rows are independent. For
a unit vector with some coefficient at least $1/\sqrt2$ in absolute
value, the one-coordinate density bound follows by conditioning on
the others. Otherwise the reciprocal squares are Hölder exponents
at least two with reciprocals summing to one. Each scaled absolute
sinc integral at that power is bounded because
$\int|\sin t/t|^l\,dt=O(l^{-1/2})$ for $l\ge2$. This verifies
the uniform density bound and the factor $(CL^2/|v|)^k$ in (6.2).

For a fixed offending cell, there are at most $nV$ ordered pairs
at distance at most $r_*$, since integer coordinates satisfy
$\|x\|_1\le|x|^2$. The expectation of all coincident pairs is less
than $0.2n^2/r_*^{500}$ for $n>10Vr_*^{500}$ and large $R$, since
$k(1-2\lambda)>500$. If fewer than $n^2/r_*^{500}$ pairs coincide
then Cauchy--Schwarz forces more than $r_*^{500}$ cells. The
offending time and cell are selected from the strategy alone, before
seeing the auxiliary rows. The event of admissibility intersects
the pair event with probability at least $0.7$. Integrating over
the rows therefore transfers the fixed-matrix failure bound to
the original strategy. This uses no uniform union over matrices.

**Intermediate radii.**
In the large range $r_*^2\log d=O((\log R)^{2/25+2/3})=o(\log R)$.
The cost per cell is at most $r$ when $r\ge R^\delta$, and a
rounding cover costs only $2^k$. In the complementary range the
rough count (6.4) follows from $O(R^{500})$ cells and (6.1).
The positive compression in Lemma 6.3 has trace of its $l$th power
at most $|E|(2l/q)^l$, by forgetting intermediate restrictions and
pairing opposite steps of a simple walk return. Taking $l$th roots
and then a square root gives the claimed operator bound. This
argument uses counting measure and a contraction after the first
step. The factor from averaging over $E'$ is at most $\sqrt2$.

There must be a radial enlargement by $D_1$ with at most doubling,
since otherwise the growth of the logarithm of the count is at least
of order $r/D_1\ge c d^{3a\delta/4}$, contrary to (6.4). For that
choice all hits through $D_1$ must be in $E$. The averaged cost is
bounded by
$$C D_1\sqrt{(1+\log |E|)/d}+(D_1+1)^2/q=o(1).$$
Later the product of $H$, the rough size and the true atom bound
is at most $C\exp(C'(\log d)^{3/2}-c_\gamma\log^2 d)=o(1)$.
The tube in (6.5) has fixed positive probability before subtracting
these costs and the late hit cost. Enlarging $M$ and decreasing
$\rho$ keep the tube inside the region of (6.4). The success
probabilities summed over $E'$ therefore bound the original
smaller count by a constant times capacity. Lemma 5.1 and the two
covering arguments give (6.3) for real centers.

## Closing the spatial induction

For an outer window, every step before its end stays inside
$B(0,R+w_R)$ without exterior action. A fixed cover gives
$C R^{1500}$ sites in $B(0,9R/4)$ up to the outer budget.
Even if the budget lasts forever the increasing union has this
bound. If $r=\lceil R^\delta\rceil<R_{\min}$, then
$R^{1500}<d^{1500a/\delta}=d^{0.00015}$.
The deterministic list size $N$ is therefore at most $d^{1/100}$.
All arrivals in $B(0,3R/2)$ before the budget ends, apart from
a possible start, come from listed sources. Indeed a source
used more than $N$ times would already have sent to $N+1$
distinct neighbors inside the counted region. This also covers
the neighbors of the tested sites. The mark estimate is applied
without first conditioning on the size event, and on its complement
we have already paid the failure probability in (6.3). Since
$N^4/d\le d^{-0.96}$ and the threshold grows like $\sqrt{w_R}$,
the error is at most $\exp(-\log^3 R)$ for large $R$. Fewer marks
give the extra unit of slack in (2.4).

At larger radii the same main projection remains eligible for the
smaller cylinders. The restriction retains all visits relevant for
the relaxation test of a smaller window. For the higher radii (6.3)
applies since $R+w_R+w_r<3R/2$ for large $R$. The $r^{1500}$
type bounds are stronger than the $l^{2000}$ allowance at each
tested radius $l\ge r$.

**Simultaneous failures.**
The history at a local domain is countable-valued at each finite
number of local departures. The supremal conditional probability of
eventual failure over local continuations is well defined for such
a history, with value one once a witness is present. A specified
available entry cannot improve the pre-choice supremum. After a
fresh step, near-maximizers can be chosen separately for each
possible outcome, so the expected next value is at most the
current one. After an old step the continuation inequality is
deterministic. External decisions using the other domains still
satisfy the inequality because the next fresh instruction has its
ordinary conditional law. The product argument is valid even for
infinite interleaving as at most one disjoint domain changes per
step and finite witnesses increase to the event in question. The
color classes have disjoint enlarged domains. The logarithm of the
number of choices of $\lceil\log R\rceil$ centers is $O(\log^2 R)$
against an exponent of order $-\delta^2\log^3 R$.
This proves the bound of Lemma 7.1.

**Exhausted domains.**
For Lemma 7.2, a trial start satisfies $\|Px\|_\infty\le1.1R$.
A tube of width $R/8$ to $Px/2$ and then rest keeps displacement
under $R$ and is inside the central cylinder on the spending
interval. The chance of hitting the starting target cylinder
after the exclusion time is made small by $M_1$. Targets at
distance at least $gr$ between centers require at least $gr/2$
displacement from the trial site, where $g=\lceil\log^6 R\rceil$.
Through $gr^2$ this costs at most $C(gr^2)^2/(gr)^4=C/g^2$.
The union cost later is at most
$C\lceil\log R\rceil(g^{-1/2}+(gr^2)^{-1/10})=o(1)$.
The tube stays inside the cylinder where the past is tested by
(3.3), so subtracting that failure probability costs $o_d(1)$.
Only after giving the conditional success bound do we test whether
the domains were good and exhausted.

For each of the first $b_r-w_r$ visits there are enough subsequent
visits to fit the entire local window inside the local and global
budgets. The candidate relaxed time in the window lies within
twice the smaller radius. A greedy trial covers at most $m+2w_r$
such visits across the separated targets, including preceding
visits whose candidate it supplants. Consequently the lower count
is of order $\log R\,\log^4 r\ge\delta^4\log^5 R$. The maximum
number of successes is only $O(\log^4 R)$. Success or failure
is known by the next trial by the same exclusion argument as in
Lemma 5.1. This proves the claimed exponential estimate after
counting center choices. The final coloring costs $O((\log R)^{6k})$.

**Time charged to exceptions.**
In (7.1) the only possibly missing target at the last departure
time in the interval is the very last arrival. If $q>2r^{1500}$,
a whole rotor cycle is impossible and the distinct-target bound
applies. Otherwise each neighbor sends at most its departure count
divided by $q$, plus one. With one initial visit this proves the
pointwise inequality. Iterating the simple walk averaging operator
$r$ times is legitimate for the whole lattice since the interval
has no interventions. The simple walk endpoint is within projected
radius $r$. Its chance to be in the indicated support is at most
$C r^{1500-k/10}=o(1)$ by the independent-step version of the box
bound, giving the desired maximum. Multiplying by the site counts
and the polylogarithmic number of exceptional cylinders costs at
most $r^{4000}$. Finally $w_R/w_r$ grows on the scale
$R^{\epsilon(1-\delta)}$, which dominates both $R^{4000\delta}$
and $w_r$. Thus the one-unit savings in the whole smaller windows
cover all discarded times and leave at least one unit to spare.

All thresholds on $R$ can be enforced by increasing $d$, since
$R_{\min}\to\infty$. Although several iterated small powers are
involved, all are fixed strictly positive powers. At each step the
spatial estimate being invoked has the original numerical error
and density. No threshold has to be increased as a function of the
number of induction steps.

## Passage to the functional limit

For each scalar variance (3.6) multiplied by the sum of the two
square roots gives an additive error of order $n^{1/2+2\epsilon}$.
Dividing by $2^h$ after dyadic rescaling yields a summable series
and an additive limiting function on the integers. The original
function differs from it by a sublinear error. Polarization is
finite-dimensional and (3.4) passes to the limit as an operator
bound. Exactly the same argument in $\ell^1$ at exponent
$2\epsilon$ gives (8.1), with a constant independent of dimension.
Dividing the coordinate fourth moments by $n^4$ gives a summable
bound for fixed positive deviations of $Y_n/n$. This proves the
strong law at each fixed $d$.

The fixed-dimensional tightness and increment argument does not
require that the identity matrix be admissible. Admissibility
provided uniform bounds and a positive covariance interval for
varying dimensions. At fixed $d$ the coordinate fourth moments and
the convergence of the whole covariance matrix suffice. Interpolating
(8.1) gives an $O(n^{2\epsilon-1/2})$ difference in the scaled
processes on every fixed compact time interval. Restrictions to
integer intervals are consistent and determine convergence in
the compact-uniform topology. This completes my check of Theorem 1.

## The finite history and its return intervals

**Cutoff.**
At $n=d^{10}$ the mean error in (8.1) divided by $n$ is
$O(d^{-10+20\epsilon})$. The initial $L_d$ terms contribute at most
$2L_d/n$. For each later term reset to get the $L_d$-step law.
The step being compared is at delay $L_d-1$, so the error is at
most $2d^{-35}$ in $\ell^1$. No simultaneous event for all these
cuts is required.

In comparing lengths $m,m-1$ use the same inputs from time one.
If a cut between $i$ and $i+1$ has no crossing return in either
walk through time $m-1$, both suffixes have no interaction with
their own earlier prefixes. They therefore use identical steps,
including the terminal one. This also holds at $i=0$ where the
second walk has no prefix. For a discrepancy, every index up to
$m-2$ must therefore lie in a return interval. The mark estimate
with ten marks per threshold bounds old times by $121$ in each
walk outside the stated exceptional event. Less than ten repeats
of the input axes give at most twenty indices on nonsingleton axes.
The remaining fresh singleton inputs in covering intervals have
a partner step on the same axis somewhere in their loop. Such
a partner must be an old step and cannot serve two distinct
singleton axes. Thus $m-1\le20+242+242$ off the exceptional event.
The total exceptional cost up to $L_d$ is
$O(d^{1/100+10(4/100-1)})=O(d^{-9.59})$.
Together these estimates justify Lemma 9.1.

**Signed sum.**
For a prescribed last cut $j\ge1$ the signed sum over earlier cuts
has factor $-(1-1)^{j-1}$. With no cut the entire word remains.
Hence the signed difference telescopes to the mean at the fixed
cutoff. For each prefix word the nearest previous visit $h_t$ is
fixed before choosing any cuts. The forced condition at $t$ is
exactly the absence of a cut in $\{h_t+1,\ldots,t\}$. At the terminal
time a base step gives conditional mean zero, while a forced one
contributes the successor of the previous direction. Its indicator
must therefore be included in forbidding cuts. Every earlier base
step has factor $q^{-1}$, including a base step that happens to agree
with the successor. The weight in (9.1) counts each possible cut
set once. Toggling a free position outside all return intervals
proves the covering property without estimating absolute weights.

**Powers of $q$.**
The positive orientation at first use in an abstract word leaves
both orientations available in assigning each axis. The assignment
of any one signed label uniquely determines its component if an
assignment exists, since both the successor and its inverse are
functions. To affect a fixed coordinate the root has only two
possible choices. Thus the bound $2q^{c-1}$ is valid including for
a root that is isolated. Without arrows the root assignment is
uniform. With arrows, a free root cannot in general be dropped
while still imposing distinctness across components.

For Lemma 9.2, after deleting steps outside a component the final
projected vertex has appeared previously, since the last retained
step was covered by a loop. Its covering interval projects to
a nonempty closed segment ending at the same projected vertex.
All projected vertices therefore have departures. At a forced
step its physical parent was necessarily a step of the same component,
so the first projected departure from a vertex is a base step.
At a fixed physical vertex each departure has at most one child
in the chain, since only the most recent departure can be a parent.
The length bound $q>510$ prevents a repeat within a chain. Distinct
chain directions have distinct targets under projection onto
the component's own physical axes. Thus each chain has length at
most $b_i-1$ and any forced departure needs $b_i\ge3$. This proves
both inequalities in Lemma 9.2 and justifies the cutoff 30 in the
enumeration. Even the omitted terms whose weights have large
absolute value number only a fixed finite amount before assignment.
Their aggregate coordinate error is $O(q^{-7})$.

## Checking the finite calculation

I followed the recursion in `velocity_coefficients.py`
as well as its output. It is part of the proof of Theorem 2.

**Search.**
The binary mask $(1\ll t)-(1\ll h)$ contains exactly the cut
positions $(h,t]$ when cut number one is stored at bit zero.
The weight recursion is inclusion-exclusion for missing the last
required interval, with the signed sum on a nonempty set of free
cuts equal to zero. In the position encoding the largest possible
coordinate difference between times is 30, so the lowest place
at which coordinates differ rules out equality in base 100.
Parity permits skipping every other time in searching for the last
visit. The search first emits the current word if its terminal
position is old and eligible, including words precisely at length
30. Then it considers both possible types of extension. If a
successor is already specified, a forced step follows it with no
change to the component data. Otherwise it may introduce a new
positive label or go to an existing signed label other than a used
image or a cycle closure. These cases exhaust assigned successors
of a single large cycle. The base case of the extension considers
both signs on old axes and a positive sign only for a new axis,
whether or not it happens to take an available successor.

The component count includes isolated labels. A singleton component
cannot yet have a forced step since before its first one there would
have to be a return using at least two steps in the component.
In merging components the one carrying the parent is therefore
already nonsingleton, so $b-c+s$ never decreases. Each test of
a missed cut requirement is sound since forbidden intervals only
increase. The count after emitting and before combining equal records
at the four retained orders is respectively $4,54,668,8898$.
The search uses exact integers throughout.

**Removing inequalities.**
If a new axis of a signed partition joins a block of size $l$, the
multiplier is $-l$ and either relative orientation is offered. If
it starts a block, its own orientation names the block. This produces
each signed partition once with the correct factorial product.
For a fixed assignment allowing collisions, only the agreeing relative
sign is permitted on each block of a refinement. The signed sum over
the refinements is the product over equal-axis classes of the sums
of signs of all permutations on those classes. Thus distinctness is
enforced exactly. Before this operation, summing just the two signs
of an unconstrained root axis while keeping other axes distinct from
it could give an incorrect cancellation. This was a source of error
in an early test. The checked computation keeps all such words.

Identifying forced coincidences in the unrestricted sums is
a bijection of solutions, including when the root's sign changes.
Opposites cannot coincide and a directed cycle shorter than $q$
cannot occur even after allowing coincidences. A leaf other than
the root has exactly one extension for each solution on the remaining
axes. An isolated vertex gives a free direction, and a free root
gives zero by the permutation property. The traversal renames all
reachable labels and their negatives. Every arrow is read once in
the forward direction. Sorting the other components merely selects
a representation, and multiplying their normalized counts restores
one factor $q$ per component. The denominator exponent for a given
root is $b-c'+1$, where $c'$ includes the root. These operations
permit dropping orders with $b-c'>5$ since each normalized test is
bounded by one.

**Output and sign.**
The assertion that no nontrivial non-root graph survives the addition
of coefficients passes. The five surviving records at order three
have weights $-1,2,1,-1,1$ in program order. The two negative tests
say that the successor of one endpoint is the other. The test
$-1\to2,\ -2\to-1$ says precisely that the two neighbors of $-y$
are paired. Its two extensions in the table require
$\sigma^2(-y)=y$ or $\sigma^2 y=-y$. These are exclusive for $q>4$.
Consequently (1.1) holds, including its sign. The direction at
the terminal time is the successor of the root, explaining the
two inverse successors in (1.2). The other $24+83$ graphs have
at most five arrows. For the repeated block orders a consistency
test compares offsets whose difference traverses a tree path
and the testing arrow, of total length at most five. Thus $d=24$
suffices purely for evaluation, since all three block counts exceed
five. I obtain $(0,0,-7)$ for block width one, with direction
$+e_i$ preceding $-e_i$. In the partially adjacent example in
Section 1 the two scores for the first coordinate are $0,-1$ for
large $d$. These cases give opposing signs in exactly the
indicated orientations. If a consecutive opposite pair has equal
predecessor scores, the immediately preceding pair must also be
opposite, since only adjacent directions have score $-1$.
Iterating shows that partial adjacency forces a nonzero first
coefficient somewhere. With all pairs adjacent, rotation of the
list and relabeling signed axes suffice to use (1.3). Uniformity
of the errors follows from the fixed length cutoff and the bounds
before the finite enumeration.

**Cross-checks.**
In addition to executing the supplied calculation I used a second
word enumerator in C++ with dynamic programming over consecutive
cuts, and a separate implementation of the reduction. I found the
same 112 nonconstant terms. As a check bypassing the signed partitions
I counted injective assignments directly on the block orders at
$d=18,24,\ldots,60$, multiplied by $q^9$ and interpolated the
result using rational arithmetic. The coefficients extracted for
all three examples agree with the triples of Section 10. I also
checked the mixed order beginning $1,-1,2,\ldots,d,-2,\ldots,-d$
and obtained leading coefficients $1,-1$ in the first two coordinates.
These interpolation tests are cross-checks only.

For a check beginning at the actual rotor law, I enumerated paths
with integer weights, branching over the $q$ possible first directions
and multiplying by $q$ at forced transitions under denominator
$q^m$. I compared all step means with the cut expansion before
and after removing inequalities, retaining all relevant orders at
these short lengths. The tests passed for every pairing of the
cycle positions in dimensions three, four and five through nine,
eight and seven steps, respectively. These are $15,105,945$ pairings.
For example in dimension three the cycle $(1,2,-1,-2,3,-3)$ gives
mean step six $(-e_1+e_3)/1296$. This finite calculation gives
no inference about the speed in dimension three. No simulation
data are a premise of the proof.

## Conclusion of the review

I found no remaining unsupported step for the two stated theorems
in sufficiently high dimension. The proof uses a common order and
its time coupling, a quantitative spatial induction, and a finite
calculation. It makes no use of the disputed history factorization
in the earlier records or of an implication from infinite live paths
to escape. The classification for all dimensions and orders remains
open here. In particular the low-dimensional window and avoidance
bounds do not follow by fixing $d$ small in this proof, and
canceling the displayed terms does not prove that the velocity
is zero.
