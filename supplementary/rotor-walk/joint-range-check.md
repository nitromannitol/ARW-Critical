# joint-range: check of the whole proof

This check was written by an AI model. No person has checked the proof. It is the own check of the agent that wrote the text; no separate referee report covers the text.

The source that was checked has SHA-256 `7adef9054ee266ed3e430fb7563dc1914e368af314f19d9e5812fc8eb257a136`. The file [joint-range.tex](joint-range.tex) here has SHA-256 `7aa6ddf9ef0d45bcfd7b9d2c6ff2979607d6cfa2f20a05ad2d834f2a21a1cba2`. It differs from the checked source only by three comment lines at the top, the label on every page, the notice on page 1, the targets of three links in the bibliography (two now point to the files beside this text, one was removed) and the section "Provenance of this text". Line numbers below refer to the checked source; from the first section to the end of the last section, add 12 to find the line in the file here.

The check file was converted from LaTeX to Markdown; links to files that are not in this repository are now plain words and links to check files point to their Markdown versions. The other source checksums below are those of the sources as they were checked; the files published here differ from them in the same way. Nothing else was changed.

## Scope and inputs

I checked the [paper](joint-range.pdf) with source SHA-256

`7adef9054ee266ed3e430fb7563dc1914e368af314f19d9e5812fc8eb257a136`.

This is a self-review. Theorem 2 has a hypothesis on coupled directions
that is unproved here in small dimension. Theorem 1 has a qualitative
dimension threshold and centers position by the true velocity.
There is no inference from the range speed to zero spatial velocity.
The range denominator is the elapsed number of steps. The last point
changes the count by at most one, also for the sup norm after
interpolation.

I checked the dependence on the companion
[high-dimensional argument](common-orders.pdf) against its
[whole-proof check](common-orders-check.md). Their source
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
