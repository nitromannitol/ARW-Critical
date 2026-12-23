# walk-high-dimensions: checks of the whole proof

These checks were written by AI models. No person has checked the proof. The text [walk-high-dimensions.tex](walk-high-dimensions.tex), SHA-256 `4a4bdf4a0bc895a2749e988a12d55466327013c5a0c48596034ea705f261d0ea`, was put together by script from four texts and the program which the first of them uses. The merged text as a whole was compared with its sources and was not checked again. Each check is the own check of the agent that wrote the source; no separate referee report covers any of them.

| In this text | Checked source, SHA-256 | The same source as published before, SHA-256 |
|---|---|---|
| Sections 1-10 | `c2f5e6673959509663753d1d234cf2d67aef465d6d5076059ed99ccb740f269a` | `9a4352f6d2984e8dd7b6490fcecb99a073faefd0bb9ccf990186afcf631ca482` |
| Sections 11-14 | `eb9aabf4170650fb3f794274821e36e9fd0d96e70c2c9c0cba9ab4a3bce722c4` | `ad59fb92cf46ff1893cf0a83737f2da76f5d8a4cbdf97ba1c725c08ff8473644` |
| Sections 15-20 | `877d1753c709a103c4dbecac7f11f3b5982f20628c39acedad43566969c0018a` | `56d421e6c65f1db53302fdf047c4a66da176113a549c93e913f56cebad4ff1bb` |
| Sections 21-26 | `7adef9054ee266ed3e430fb7563dc1914e368af314f19d9e5812fc8eb257a136` | `7aa6ddf9ef0d45bcfd7b9d2c6ff2979607d6cfa2f20a05ad2d834f2a21a1cba2` |

The published files differed from the checked sources by three comment lines at the top, the label on every page, the notice on page 1, the section "Provenance of this text" and in two sources the targets of links.

Appendix A is the program, SHA-256 `582373d2df88b0e7f888e23ac0defa1a80408292a77eadb9d2a87feb842f058e`, and Appendix B its output, SHA-256 `84d3b56def6941a4c06d1ccfa3b6083a5cce3839ca8a6aeaacead2784c0d341c`, both unchanged. When this text was put together the program was run again and printed that output byte for byte.

What differs from the checked sources in this text: the four are one text with one preamble, title page, notice, bibliography and section on provenance; the abstract is the four old abstracts one after the other; theorems, lemmas and propositions share the numbering rules of the first source; references of one source to another point to sections, statements and equations of this text; the program and its output are appendices; a sentence opens Parts 2, 3 and 4; two section labels were added; references to other unposted texts are gone, and in Section 21 the mention of two results of such texts. No statement of the four sources and no proof was changed.

Below, Part 1 is the check of Sections 1-10, Part 2 of Sections 11-14, Part 3 of Sections 15-20 and Part 4 of Sections 21-26. Line numbers refer to the checked sources. To find a line in [walk-high-dimensions.tex](walk-high-dimensions.tex), add 35, 1974, 2135 or 2720 in Parts 1 to 4 (lines of the four bodies only). Numbers in Part 1 are those of this text. A number which a later part gives for something in Sections 1-10 is also unchanged. For its own sections, theorems, lemmas and equations, a later part uses the numbers of its source: in Part 2 add 10 to a section number and to the first number of a lemma or equation and 2 to a theorem number; in Part 3 add 14 and 4; in Part 4 add 20 and 8. Figure 1 keeps its number. In the text below, names of the source files and of the program are section or appendix numbers, links to them are plain words, and names of files that are not in this repository stay plain words. Nothing else was changed.

## Part 1: Sections 1-10

The check is dated 12 December 2026.

I checked the argument for the two theorems in
Sections 1-10. I am also the author of the argument. No independent
referee assessment or formal verification is claimed. I identify
the checked files by SHA-256 below. Section, result and equation
numbers in this review refer to that manuscript.

Sections 1-10\
`c2f5e6673959509663753d1d234cf2d67aef465d6d5076059ed99ccb740f269a`\
The program of Appendix A\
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

I followed the recursion in the program of Appendix A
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

## Part 2: Sections 11-14

## Claim and dependencies

This is my own check of Sections 11-14. The checked source has SHA-256

`eb9aabf4170650fb3f794274821e36e9fd0d96e70c2c9c0cba9ab4a3bce722c4`.

The probabilistic input is the common-order paper, Sections 1-10, with SHA-256

`c2f5e6673959509663753d1d234cf2d67aef465d6d5076059ed99ccb740f269a`.

See the companion whole-proof check, Part 1, for its induction, path limit and finite expansion. The isolated chord calculation uses the induction, the strong law and the rules of the expansion. It does not require the numerical coefficient table. I rechecked the extensions of those rules below.

Theorem 2 is a statement for an arbitrary fixed integer $m\ge2$, uniform in all orders having the specified local structure. Theorem 1 takes the probability over the order only after defining the velocity by the initial-rotor law. The strong law implies almost sure escape under diffusive scaling on each order with nonzero velocity. This suffices to disprove convergence in law even on one marginal. The statements leave room for exceptional sequences of orders as $d\to\infty$.

## The reduction to finitely many words

The first risk is use of a fixed exponent from the companion induction beyond its range. Lemma 3.3 there goes only through $d^{10}$. For $N=d^B$, the proof here uses the version of the physical point bound valid *after* the induction. The choice $B\epsilon<1/1000$ is permitted by the upper bound on $\lambda$ in (2.1) of that paper and the proportional choices of the remaining exponents. The number of trials, search lengths and conditional independence are precisely those of the proof of Lemma 3.3. Even with $J=\lceil\log^2 N\rceil$, $h=\lfloor d^{1/100}/(10J)\rfloor$ up to rounding exceeds $d^{1/200}$ eventually. The bound (3.8) beats the polynomial cost in $N$. A short failure together with a search and a discrepant step costs at most $h+\lceil N^\epsilon\rceil+1$, so $J+1$ such costs are less than $L/2$, $L=\lfloor d^{1/100}\rfloor$. An arbitrary reset $L$ steps before the measured step qualifies, including when the reset is at time zero. Averaging over steps gives an error in $\ell^1$ bounded by the claimed $O_B(d^{-B+1})$, since $2B\epsilon<1$ and the omitted initial segment costs at most $2L/N$.

For the remaining shortening, the two drives agree at all common instruction indices. A singleton axis at a fresh index must reappear as an old departure in whichever walk supplies its covering loop. For index zero only the original walk is needed. With fewer than $r=2B$ repeats, at most $2r$ indices are nonsingletons. This gives the bound $2r+4(r(r+2)+1)$ when each old count is at most $r(r+2)+1$. Each walk is short enough to use exit lists, since $L+1<q$. The total cost $O_B(L(CL^4/d)^r)$ has exponent $1/100-0.96r<-B$. For $B=m+5$ the resulting total error is $O_m(q^{-m-4})$, smaller than the first discarded degree. All retained words have length less than $q$ for large $d$.

Summing over reset sets gives the last step difference, because the choices strictly before a specified last reset cancel unless that reset is the first possible one. The measured departure needs its previous departure in the same piece. At any other old departure the rule is forced if no intervening reset occurred and uniform if there was a reset. A gap inside no return interval is free. Every gap in a covered word with all departures chained at each site is forbidden, including the gaps leading up to the measured departure. The weight is then exactly $+1$.

The partition factor follows by summing signs of permutations refining coincident-axis classes, with the relative signs forced by each actual assignment. For any remaining component, fixing the direction of a signed label propagates uniquely because the successor is a bijection. A tree places no consistency test on the prescribed direction, as different vertices are now allowed to agree. For a forest at the root the two root counts therefore cancel even when other components have cycles. The $q^{c-1}$ bound charges one fewer factor of $q$ because the output tests a specified coordinate. For fixed $m$, the number of prefix patterns, chain choices and partitions is bounded independently of the dimension.

## Isolation and the degree count

I checked the projection using the original word before identifications. Otherwise the number of axes or of lattice sites could decrease spuriously. Taking all original axes that contribute to a given component ensures that every forced parent survives. Including the last projected vertex in the departure count is valid since the last projected step belongs to a projected loop. A spanning tree of the visited sites uses all the projected axes, so the count $b_0$ of base steps is at least $s+1$ for $s$ original axes.

A short cycle in the graph after identifications cannot turn back when mapped to the multigraph of the order. At an incident signed input the arrow is unique and at a signed output it is unique as well. No target loop occurs in the isolated neighborhood. For $m=2$, the two parallel edges are distinct and taking one each way is allowed. Thus any contributing cycle in the image must go all the way around the isolated cycle. Both root choices see only that neighborhood since they are at distance at most two from the cycle and at most $m$ further edges are needed to reach any other vertex. More precisely, the second root lies at distance two because its two edges off the cycle use opposite signed heads at the intermediate vertex, so they cannot be the same edge. This second root would require at least $m+2$ vertices counting the cycle, more than the allowance $m+1$.

The first root needs $m$ forced steps as well as $m$ original axes. With $m+1$ base steps the projected support would be a tree with distinct axes. Every edge admits at most two traversals since each site has one chain and that chain is shorter than $q$. This leaves at most $m-1$ forced steps. Thus the root component needs $m+2$ base steps and its cost $m+1$ rules out every other component. With only $m+1$ vertices one could now have two chains at one vertex. The number of arrivals there equals its degree because every incident edge is used in both directions, and all neighbors have a single chain. There is at most one more departure than arrival. This gives at most $2m+1$ steps in all, again too few. Hence $m+2$ vertices are necessary and each has one chain.

For $m+1$ axes on these vertices the support is a tree. For $m$ axes, a spanning tree uses each axis once except for a doubled one. A further unit edge would have to close a three-step path in the spanning tree, since all but one coordinate of the displacement must cancel. The two repeated edges are first and last along this path, which determines the path up to reversal. This gives at most one extra edge.

## The coefficient

On a tree, each edge has one traversal each way. This forces a closed depth-first traversal with the parent step last at every noninitial site. With $2m+2$ steps, $m+2$ base steps leave $m$ forced steps. The arrows exhaust the required successor chain. In the case of $m+1$ original axes the arrows form a connected tree on these axes and every signed direction appears once among the steps. In particular no equal-input or equal-output rule forces a merge at the outset. To obtain a cycle one identification is necessary, and a second would leave too few axes. Thus the multiplier is $-1$, whereas with $m$ axes no identification is allowed and the multiplier is $+1$.

The signed direction $-a_j$ does not appear at an end of any required arrow, forcing a starting leaf. A repetition of the endpoint axis would put the entire chain at one site and its parent step would be $-u$, inconsistent with that leaf. An internal repetition splits the chain at that repeated direction, since the two ends $u,-u$ of a single edge cannot be outgoing from the same site. The chain starting with $u$ cannot use $u$ as its parent step. Its final direction must therefore be the one back to the starting leaf, $a_j$. This fixes both chains and the walk. Before merging two axes, use different abstract axes for the two outgoing steps that carry $a_j$ after merging. There is just one relative sign choice giving the required equality. Starting instead with the same axis in both places gives the other traversal, still with distinct leaves because the bases differ by $u$. Neither traversal gains a free labeling factor. They cancel.

For the square, with $l$ singly used edges the forced count is $m+2-l$, so $l\le2$. A single orientation used on an edge has to extend around the square by loop coverage. The two square corners that could send in direction $-a_i$ for an internal axis must each lack an outgoing square direction, since $-a_i$ can occur only as a singleton. They use up the allowance of two missing directions. A second internal axis would require another pair of corners sharing just one of those two. This proves that the square axes are $u,a_i$ and $l=2$. The two vertices with both outgoing square directions force all $m$ arrows, leaving no freedom for extra chains or leaves elsewhere. At the two other vertices the shared edge is used at least once, as it belongs to the support, and cannot be used twice since that would leave both steps in direction $-a_i$ missing, breaking loop coverage on the vertical edges. Hence one of those vertices sends down and is terminal. This gives $i=j$.

I checked both orders of visits displayed in Figure 1. Before leaf excursions the words are $A B C P A P C$ and $P A B A P C B$. In the first case the intervals $A$ to $A$ and $C$ to $C$ cover all six steps. In the second case use $P$ to $P$ and $B$ to $B$. The leaf excursions add two steps with their own return and are forced in the indicated order. Both root directions are $-a_j$. The two weights $+q^{-m-2}$ give the claimed coefficient. As an extra check, a script that is not in this repository evaluated the independently enumerated graph list through degree $g=6$ on the isolated cycle with free tree branches. All ten pairs $2\le m\le5,\ 1\le j<m$ gave zero at smaller degrees and $2$ at $g=m+1$.

## Random order and conclusion

A uniform permutation followed by forgetting the initial position gives a uniform cycle. With fixed $M$ and $q>2M$ there are exactly $q(M-1)$ distinct candidate pairs. The covariance of distinct disjoint candidates is $2/[(q-1)^2(q-3)]$. Pairs sharing a position have negative covariance. This verifies the stated variance bound. Conditional on a match, each newly explored mate is uniform among unmatched positions. The radius is fixed and the degree at most four, so the total forbidden lengths at the boundedly many exposures are bounded in terms of $M$. Excluding new mates close to the explored positions prevents both accidental matches within a segment and collisions between the continuations of segments. Only the original chord closes a cycle. The failure bound is $O_M(q^{-1})$ conditional on the specified match and also for the existence of any bad counted match, since the expected count stays bounded for fixed $M$.

I found no unresolved inference in these claims. The proof takes $d\to\infty$ before increasing $M$ and gives no uniform error for a chord length increasing with $d$. It proves neither a classification for every order nor a low-dimensional invariance principle.

## Part 3: Sections 15-20

## Statement and dependencies

I checked Sections 15-20 with the following
SHA-256 source identifier.

877d1753c709a103c4dbecac7f11f3b5982f20628c39acedad43566969c0018a

I used the following prior work, in order
common orders (Sections 1-10),
its integer computation (Appendix A) and
isolated chords (Sections 11-14). Here are their source identifiers
in the same order.

c2f5e6673959509663753d1d234cf2d67aef465d6d5076059ed99ccb740f269a\
582373d2df88b0e7f888e23ac0defa1a80408292a77eadb9d2a87feb842f058e\
eb9aabf4170650fb3f794274821e36e9fd0d96e70c2c9c0cba9ab4a3bce722c4

The first (Part 1) and
second (Part 2) prior checks cover the inputs.
I followed the new argument from those inputs, including the changes
of scale, the different cycle hypotheses and the exact finite example.
The model has one successor everywhere and independent uniform first
departures. This is equivalent to advancing before moving from independent
uniform initial arrows. The velocity conclusion uses the large-dimension
strong law. In particular, if $v\ne0$, the norm of $X_n/\sqrt n$
goes to infinity almost surely. In the other direction the centered path
limit in the first paper gives the required uncentered limit for $v=0$.
The fourth theorem is a statement about the first moments alone.

## The first two scores

I checked the root convention. If the last previous departure has
position $i$, its successor has position $i+1$. The coordinate
test subtracts the parent at $n_{i+1}-1$. A minus sign on the parent
before applying the successor would compute a different test.
The integer terms in (10.1) of the first paper have bounded absolute
sums independently of $q$ in these degrees.

With adjacencies excluded, the score at degree three can be nonzero
only at a position matched to a center of a length-two chord.
At a pair of consecutive starts $-1,0$, the test at 1 compares
$Q_1=A_{-2}=0$ with $Q_{-1}=A_0=1$. The two positions also
have the claimed scores, so this case is genuinely excluded.
I propagated each arrow of the 24 lines at degree four.
Lines 1, 10, 15, 18, 21 and 22 require adjacency,
and 6, 20 and 24 require consecutive starts of length two.
For example, in line 7 the positions of $1,-1,2$ must be
$i,i-2,i-1$, and two steps from $-2$ reach $i-2$,
giving the required position $i-4$. I get all 15 surviving
terms with the signs in (2.2). When $A,B$ both vanish, $P,R$
cannot both hold. Score $-2$ at $i$ forces that same score at
$n_i-2$, which means $n_{i+2}=n_i-2$. Iteration gives the
reflection claimed in the text.

At $A_0=1$, $Q_0=Q_2=0$. In $h_4(0)$, $T_2=B_1$
and the other $B_1$ comes from $A_0B_1$. At 1 the only odd
products remaining are $B_1A_3$ and $B_{-2}A_{-3}$, giving
the indicated multiple of $Q$. At $-1$ the parallel test is
impossible and the reversed test is $z=3$. This gives (2.3).

If $Q=1$, using the same first equation at the other center is
valid since its left endpoint also starts a length-two chord.
The equality of $B_1,B_y$ excludes both exceptional positions of
$y$, and the odd score at 1 is too small to equal the score at
$-1$. For $Q=0,y\ne4$ I checked the negative terms at $y-1$.
Only $-2A_{y-3}$ can be negative, since $n_y=1$ and $0,2$
are paired together. Thus $T_y\le1$, also valid for $y=4$.
The two possible odd corrections involving $B_{-4}$ are ruled out
by $Q=0$ and the upper bound of one. This forces both $A_{-3}$
and $B_{-5}$. Translation of the proved implication by $-3$
then gives opposite values for $Q_{-2}$. No independence or typicality
of the positions was used.

I used a constraint solver in the search for this argument.
The contradiction just checked is by hand.
As an additional test, the audit script (not in this repository)
compared the formulas line by line against the signed graph table on
all 293, 3326 and 44189 matchings without adjacencies for $q=10,12,14$,
respectively, imposing each simplification's prerequisites.
See the output (not in this repository).

## Truncation and size estimates

The original late discrepancy lemma is stated for a limited range.
I checked which parts of its proof are needed for the longer range.
The relaxed window lemma, avoidance argument and the two point bounds
are available after the induction at every length. The second walk
after a reset can be extended to the full horizon with the same
marginal law. The relaxed searches therefore have the required window
length except for the stated exceptional probability. At a trial start
the unused instructions are independent. Counting the hits of that
trial requires no conditioning on the window event. A final disagreement
after a cut at time one forces a long failed trial when the searches
and number of failures are bounded. The product of the factor $J$,
the history size and $\sum_{j\ge\lfloor\sqrt l\rfloor}j^{-3000}$
is $O(l^{-3})$. The other half of the geometric mean gives the
$\exp(-c\log^2 d)$ factor. The sum of the exceptional probabilities
from $l\ge\lfloor d^{1/100}\rfloor$ is of this same order with
a smaller $c$. The step limit equals the known velocity by averaging.

At short lengths the list threshold $r$ is allowed to grow in the
original binomial estimate. The lists have length at most $L+1\le q$.
Each singleton instruction used by both walks where defined needs an
old step on its own axis in its covering loop. Such indices can
be charged injectively to old departures even if the two walks have
different histories. The comparison $2r+4(r(r+2)+1)<20r^2$
and the error $L(CL^4/d)^r$ give the claimed truncation.
This does not assume convergence of a signed diagram series.

The cut bound uses the number of required gaps to hit, at most the
number of base steps, and inclusion-exclusion sums over the remaining
free gaps. The partition multiplier implements distinctness only on
the original signed axes. Projection keeps their original coordinates.
The affine dimension and first departure tests give
$s_i+1\le V_i\le b_i$ after grouping by the final components.
This also handles components consisting of single axes. Each chain
has distinct steps out of its site since its length is below $q$.
The crude count costs at most $(Cg)^{Cg}$, including the
specification of at most $2g$ base indices among $4g^2$ steps.

For the refined estimate I checked that the tree description is
decodable. All axes are used in a spanning tree and only $2e$
uses beyond the first per axis are possible. At most $4e$ tree edges
have repeated axes. For a unit displacement on a tree path there
cannot be two globally unique axes on the path. A single unique axis
cannot be first or last on a path of length greater than one,
by injectivity of the tree positions. Thus every vertex of a
fundamental cycle is among at most $8e$ exceptional vertices.
All steps on those cycles are bounded by the product of the number
of chains there and the number of possible targets there.
For bridges repeated both ways the same argument applies to the
multiple-chain vertices. A bridge repeated just one way has
imbalance one, hence lies on the tree path joining the endpoints
of the word. A multiple-chain vertex can have at most two incident
edges of this path. This leaves $O(e^2)$ exceptional steps in total.
The rest are recoverable from discovery or return bits on the ordered
tree. The positions of extra base steps still have to be recorded.
Each partition merging $j$ axes beyond singletons has multiplier
at most $s^j$, with $j\le e$. These checks yield the claimed
$C^g(Cg)^{C(e+1)^2}$ bound including weights.

## Counting the term of least degree

For a nonzero difference the root graph has a cycle. Under local
girth, distinct arrow ends at a vertex give distinct incident ends
in the image, so a simple cycle maps to a cyclically nonbacktracking
closed walk. For at most $m$ vertices this forces a simple
$m$-cycle. Under the word hypothesis a fundamental cycle with
a nonconstant test is needed. Any collision of two of its axes
at a successful assignment gives two shorter tests by closing the
arcs with the appropriate sign. If both are identically true the
original cycle test cannot vary. An extra edge gives the same
contradiction using that edge and each arc. This reasoning concerns
the required arrows. The ambient graph may contain other edges.

At least $m$ forced arrows and $m+2$ base steps are needed in
the root component. With just $m+1$ base steps its projected
tree would allow only $2m$ steps total. Both the degree cutoff
and the separate length cutoff therefore force a single component
and $b=m+2$. A tree on $m+1$ sites with one site using two
chains would allow at most one extra directed traversal, insufficient.
At $V=m+2$ a spanning tree has at most one extra use of any axis
beyond its first. The only possible extra edge closes a square,
since a unit displacement between nonadjacent tree vertices requires
both repeated edges with just one intermediate edge.

In the tree case $m$ arrows and a cycle require exactly $m$
identified axes. Splitting the repeated axis or merging its two
copies gives inverse operations with signs $+1,-1$.
A collision of lattice sites on merging would violate the departure
chain at the common vertex of the incident edges. Thus visits, root
and chain structure are preserved. There is one partner, as names
and orientations of abstract axes are immaterial.

In the square case I checked separately the possible number of
one-way edges. At most two are possible. All of them point around
the square in one sense by loop coverage, and two disjoint ones
would cause four imbalances. Each vertex sending both ways along
its incident square edges gives a path between the two square axes.
The signed endpoint pairs are distinct. Hence the two paths available
on a simple cycle suffice only with two missing departures. Those two
paths exhaust the arrows. At the shared signed end one path arrives
and the other departs. This gives exactly the directed chord.
The two listed traversals have the required direction order, end at
the site whose sole departure is $-w$, and cover every step by a
return. The leaf steps use distinct additional axes. Thus each
eligible interior position contributes twice with sign given by the
parent test. Equal counts at both roots cancel. I also checked the
surviving graphs of girth $m$ or greater through degree $m+1$
for $m=3,4,5$ against the separate enumeration, as recorded by
the audit script.

## Errors, frequency and the exact example

After division by the leading power $q^{-m-2}$, the term at
$g=m+e$ has a factor $q^{1-e}$. For small $e\ge2$ the refined
count is bounded by $d^{1/4}$ by first choosing $\beta$ small.
For large $e$ the crude exponent divided by $e\log d$ tends
uniformly to zero, since $g\le20\lceil\log d\rceil^2$ and
$m/e\le\beta\log d/(\log\log d)^2$. Both geometric tails give
the stated relative error. The truncation cost can be made
smaller by shrinking $\beta$ against its fixed exponent.

For the matching calculation a uniform remaining partner is available
at each adaptive exposure. Removing one position destroys at most
$2(M-2)$ candidate edges. Thus choosing the vertex of greatest
remaining candidate degree has the required lower success bound.
In the isolation calculation the conditional matching is exposed
afresh given a particular match. Intervals grow by at most $M+6$
steps in either direction and are separated at birth by more than
twice that amount. An exposure hitting even a seen but unpaired
position counts as rejection. The number of inspected positions and
the exclusion distance cost only $C_1^M$ in the probability bound.
Radius $m+4$ controls the two radius-$m+2$ balls, since the second
root is two edges off the cycle. The matching and cyclic order laws
are uniform by counting the same number of labelings for every
matching and the same number of rotations for every order.

For the finite example, modulo $2m$ the matching shifts by $m$
and modulo five it reflects. A short word with odd reflection count
cannot close modulo $2m$, and with even count it is a translation.
I checked $2i\equiv-m$ gives start residue 1, that the interior
count has one extra for residues 2 and 3, and that $x=3$ tests
residues 2 and 0. There is no earlier term by the length argument.
For $m=3$ the direct injective
assignment check (not in this repository) gives numerator $1620000=2\cdot30^4$ over
$30^9$ for direction $a_4$ and zero vectors through step eight.
See the output (not in this repository). The exact
example makes no use of the large-dimension threshold.

I found no remaining gap in these four statements. This is my own
review. Neither the bounded-dimensional path limit nor the complete
classification of exceptional orders is established here.

## Part 4: Sections 21-26

## Scope and inputs

I checked the paper, Sections 21-26, with source SHA-256

`7adef9054ee266ed3e430fb7563dc1914e368af314f19d9e5812fc8eb257a136`.

This is a self-review. Theorem 2 has a hypothesis on coupled directions
that is unproved here in small dimension. Theorem 1 has a qualitative
dimension threshold and centers position by the true velocity.
There is no inference from the range speed to zero spatial velocity.
The range denominator is the elapsed number of steps. The last point
changes the count by at most one, also for the sup norm after
interpolation.

I checked the dependence on the companion
high-dimensional argument (Sections 1-10) against its
whole-proof check (Part 1). Their source
fingerprints, in that order, are

`c2f5e6673959509663753d1d234cf2d67aef465d6d5076059ed99ccb740f269a`\
`683269f702d0e70391ca78882058c1de9fc711412c7b79dc3a3388561d0a9683`.

The needed statements come from the induction in Sections 2--7 of
that paper. Its velocity expansion, the classification by short
opposite pairs and both transferred high-dimensional manuscripts
are unnecessary for the two theorems checked here. The transferred
paired proof motivated the list-graph expansion. The argument here
counts even paths for which the same site can use both signs of
an axis in two consecutive departures.

## Couplings, entropy and transience

The copy from time one starts with no recorded arrows. Its marginal
law over $n-1$ slots is exactly the law from time zero over that
length, since only the histories of the copy matter to its
marginals. If the two freshness indicators differ, they do so
before the directions are chosen, and the conditional probability
of direction disagreement is $1-1/q$. On the complement an
output mismatch requires a direction mismatch. Splitting on
these events gives (2.1) with a single factor $q/(q-1)$.

I checked the ordering of the auxiliary randomness for a general
joint rule. On a fixed row, with all histories known, the age-zero
copy has a conditionally uniform direction. Given the correct
marginal for an age, sampling the next older copy with the conditional
kernel of that pair gives their correct joint law by disintegration
on a finite alphabet. In particular the new marginal is correct.
There is no need for pair laws conditioned on the extra younger
directions. Only the transition averaged over the extra directions
given all histories is claimed. Each pair of histories evolves with
the target law by induction in time, including at the start of
the younger copy. An output of age $m-1$ needs just the last m
rows by recursion down to the later starts. This verifies the input
for the independent-residue estimate as well as stationarity.
The same-time construction needs only one symbol per row.

Summability gives an eventual limit at each slot by the first
Borel--Cantelli lemma. The mismatch event with some window of length
at least L is contained in a union of consecutive changes at lengths
$m>L$. This gives (2.2), including the case $m=L$ on its left.
The ergodic theorem applies since the indicator is a function of
the iid shift. Intersect the full-probability sets over integer L to
send L to infinity. This argument allows a nonsummable tail
$\sum_L P_L$.

For an admissible word all first directions are specified and every
other departure is forced. Even repeated full turns incur no
additional probability cost. Thus the entropy of the actual direction
word equals $(\log q)\mathbb EZ_n$, and the same coupling gives a
sublinear conditional entropy cost to pass to the stationary word.
If that word has zero entropy rate, the finite-window approximants
at L-spaced sites give a contradiction to positive single-letter
entropy. In detail, for k sampled sites the joint entropy of their
approximants is greater than $3kh/4$. The chain rule bounds its
conditional entropy given the full stationary word by less than
$kh/4$. This would give at least $kh/2$ entropy to the word itself,
where $k/n\to1/L>0$. If the one-letter law is constant instead,
the fraction of that direction in the actual word tends to one.
The per-site ceiling on its frequency gives at most $1/q$ in
the limit when $\rho=0$. This checks strict positivity without
assuming stationarity of the actual walker.

The zero-one argument passes to the spatial iid realization only for
a single marginal law. A balanced list with k firings at x bounds the
path until return k because an excess departure elsewhere would
require more arrivals than under the list, and at x requires k
previous returns. Infinite counts propagate across an edge because
every full turn contributes an arrival to the neighbor. The event of
unbounded balanced counts somewhere is invariant under translation.
This proves the required dichotomy. With almost sure recurrence, the
two marginal events of visiting every site infinitely often hold
simultaneously. Once the directions agree forever, translate by the
difference of their positions at that time. Both finite earlier sets
are eventually included in the common tail, so the difference of
departure ranges tends to zero. This use of translation only compares
cardinalities. Equation (2.1) bounds their absolute difference for all
horizons by one integrable variable. The difference of expectations
is the probability of a first departure at $n-1$ in the original
walk. Its limit is $\rho>0$ by (2.2). This proves the contradiction.

## Maximal inequalities and the limit

In one residue class the centered variables are independent since
their row windows are disjoint. Summing the maximal bounds costs
$\sum_j\sqrt{n_j}\le\sqrt{Ln}$ for the class sizes, even if $L>n$.
For fixed L the normalized covariance of partial sums is a finite
sum of lag covariances with factors $(1-|t|/n)_+$. The block
argument uses independence between the long intervals and separately
between the gaps. There is no independence assumption between the two
families. The last incomplete block costs $O((b+L)/\sqrt n)$ for
fixed b and L. Complete gaps have a maximal bound $O(L/\sqrt b)$
in the limit $n\to\infty$. Endpoint covariance convergence for
blocks and continuity of Gaussian square roots justify letting b
increase.

For the dyadic approximation the uncentered difference is bounded in
norm by a constant and supported on the event in (2.2). Centering
can only reduce each second moment. Applying (3.1) with window $2L$
then gives a cost $C\sqrt{LP_L}$ after normalization. Telescoping
is valid by (1.4) and pointwise stabilization for every finite number
of slots. The estimates for one unit direction are uniform and give
the vector path approximation in each fixed dimension. The reverse
triangle inequality for $L^2$ gives the endpoint standard deviation
comparison, so the limit of covariances exists by polarization.
The transfer to the ordinary path compares uncentered outputs,
leaving the stationary linear centering unchanged. The required
bound follows by summing $o((t+1)^{-1/2})$, since
$2^jP_{2^j}\to0$ and $P_L$ decreases. In particular the mean
difference is negligible on the square-root scale and subtracting
means preserves convergence of the normalized covariances.
This checks Theorem 2 on every compact interval.

## The uniform bounds and covariance

For (4.2) I checked the precise inputs of the earlier proof.
The relaxation condition is its (2.2), and its (3.1) gives the
physical atom bound because a point is contained in a projected
box. Its Lemma 3.1 and the following projection construction
allow the same projection for both copies with length bound m.
Lemma 2.3 there gives the simultaneous relaxed windows by a union
bound for the two copies. The avoidance estimate concerns a walk
using only the as yet unused iid variables at the search success.
A hit is charged even if the actual directions later agree.
Search restarts after its slot. The probabilities for reaching
successive failed trials are bounded by $2^{-J}$ for J failures
using the unconditional stopping rule. The window event is used
only to bound the search lengths. If the last slot disagrees and
all hit delays are less than $a$, then searches, hits and the
unfinished search would account for fewer than $m-1$ slots, with
no successful common continuation covering the last slot. The
geometric count and the union over long delays therefore suffice.
In (4.2) the polynomial part is $O(m^{-2998}\log^2 m)$, more
than enough after multiplying by $m^2$ and summing from
$L=\lfloor d^{1/100}\rfloor$. The superpolynomial part remains
superpolynomial under the same operation.

For $m\le L$ the lists on time indices have independent seeds.
A prescribed link after one endpoint is known costs at most
$2(m+1)^2/q$, including sign reversal, with no assumption that
$\sigma$ commutes with reversal. A forest of b edges may be
tested from roots to leaves. There are at most $m^{2b}$
specifications. The projection onto an isolated list's axes would
move on leaving its site and could never move again on the loop,
since every other emitting site has a disjoint list. This checks
the isolation argument even for adjacent opposites. Both endpoints
of a closed-segment step belong to its emitting sites. As each
directed edge occurs at most once, at most $s(s-1)$ indices per
walk lie in any closed segment. An uncovered slot in the earlier
part separates each suffix from its own past, hence the final
directions agree. With $s\le6$ this bounds $m-1$ by 60.
The sum from $m>64$ below L is $O(L^{19}q^{-4})$, smaller
than the required order. These bounds imply (1.4) and (4.1).

When the graph rank is at most one, every repeat has to use the same
two slots on a closed segment. The last slot is old exactly on
$A_t=1$. The two instructions in that test give a uniform axis
conditional on the test alone. The good graph event might bias
the axis, so the second moment bound drops its indicator before
using uniformity. This gives order $q^{-2}$ for the squared
error in a unit projection. Pairwise independence suffices to
compute the covariance of the reference process. The cost to the
limiting standard deviation at length 64 is $O(q^{-1})$, with
an additional $O(q^{-3/2})$ by (3.2) and (4.1). The reference
standard deviation is $O(q^{-1/2})$. Squaring and taking a
supremum over unit projections proves the operator bound, whose
error is smaller than the least diagonal entry.

## The short returns

For graph rank at most two the lattice support of a loop is a tree
or a square. Edges in a tree are bridges and give links between
distinct first-use indices by traversal in both directions. Four
tree vertices would require three independent links. On a square
a nonzero circulation must have magnitude one and occupy exactly
one orientation of each side. A zero circulation would use both
orientations of every side and violate the same rank bound.

I checked (6.1)--(6.3) also for straight retracing with $v'=u$,
possible when $\sigma(u)=-u$. The forbidden equality is
$v'=-u$, since it would demand a fixed point of the cycle.
The tree and square alternatives for a gap of four use respectively
a connected triple and two disjoint pairs of time indices. An earlier
visit would supply an additional nonisolated index or use a
forbidden edge among the same vertices. Conversely a first freshness
violation of a prescribed initial segment would already use an
extra nonisolated index, whether or not its proposed next direction
would have agreed by accident. For a gap of two, an old penultimate
site would duplicate the first edge of a tree retracing or link
adjacent square vertices. This verifies the alternatives on a
common good event. Replacing their probabilities by unrestricted
ones costs at most a constant times the probability of failure.

The square event has $q(q-2)$ choices of four instructions,
and retracing has $q^2$ including the ignored last one. Thus
$\pi_t=q^{-1}-q^{-1}\pi_{t-1}+2q^{-2}+O(q^{-3})$.
Starting with $\pi_3=O(q^{-1})$ gives the desired coefficients
after two steps. At a first return at four the two probabilities
add directly, since the gap cannot be two. The two list-graph
bounds for longer first returns need only one test each. The sum
for $j\ge L$ uses the atom bound independently of any previous
visits. This checks both expansions.

As extra tests, audit.py (not in this repository) verifies the
first-return count $2q(q-1)$ of time words at four for all
$3+15+105+945$ matchings in dimensions two through five. It also
tests the alternatives on short words in large dimensions, with
deliberate retracings and square closures. The
recorded output (not in this repository) includes 529
instances of straight retracing on the tested low-rank event.
No simulation is needed in either proof. I found no unresolved
step in the stated scope.
