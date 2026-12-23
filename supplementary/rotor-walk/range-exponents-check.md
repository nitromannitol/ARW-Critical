# range-exponents: checks of the whole proof

These checks were written by AI models. No person has checked the proof. The text [range-exponents.tex](range-exponents.tex), SHA-256 `16098a5982a689b085bbcfa1fc4e03176f35752047b85c28d93964c13fab1a9b`, was put together by script from two texts. The merged text as a whole was compared with its sources and was not checked again. Each check is the own check of the agent that wrote the source; no separate referee report covers either.

| In this text | Checked source, SHA-256 | The same source as published before, SHA-256 |
|---|---|---|
| Sections 1-6 | `6b3e28f26b89ba0ad5734af44178c915e0672f2390b9ed032ffd97018d3574ad` | `2d74d7af06b53ce22d1c623fa8f91fb03d124c5e3e735f32ef1a000dc5c6167f` |
| Sections 7-12 | `331a11f7b3ae61546137ada42a7bf40b99e39b127067c109fb51c34a27b2bd58` | `3c02a518b3b870c9178b718483e5af394717b8ecfac844aaad1da7bdd669c2f4` |

The published files differed from the checked sources by three comment lines at the top, the label on every page, the notice on page 1, in the first source two links in the bibliography, and the section "Provenance of this text".

What differs from the checked sources in this text: the two are one text with one preamble, title page, notice, bibliography and section on provenance; the abstract is the two old abstracts one after the other; references of the second source to the first point to sections and a theorem of this text, and "Section 6" in it is now a reference to Section 12; three section labels were added; the references of the first source to other unposted texts are gone, and with them one remark in Section 1 on what one of those texts gives under an integrability assumption. No statement of the two sources and no proof was changed.

Below, Part 1 is the check of Sections 1-6 and Part 2 the check of Sections 7-12. Line numbers in them refer to the checked sources. To find a line in [range-exponents.tex](range-exponents.tex), add 27 in Part 1 and add 611 in Part 2 (lines of the two bodies only). Section, theorem, lemma and equation numbers in Part 1 are those of this text. In Part 2, add 6 to a section number and to the first number of a lemma or equation; "Theorem 2" there means Theorem 2 of this text. In the text below, names of files that are not in this repository are plain words, and the names of the two source files are section numbers. Nothing else was changed.

## Part 1: Sections 1-6

I checked all three theorems of
Sections 1-6.
The arguments for balanced assignments, reversal and the dipole
test are included in the manuscript, including the parts adapted
from the transferred notes. I checked them in their present use
below. No probabilistic bound on the success of an actual coupling
in small dimension, or on which side of the finite tests those
dimensions fall, is an input to this paper.

## Repetitions, recurrence and deterministic estimates

**Conventions and comparison.**
The label of a site means its next departure. Taking one advance
from the original uniform rotor makes this label uniform. Revealing
it is equivalent to taking a first departure, including when the
path has just reached the site and has yet to leave. Every additional
departure from the site is fixed by the history. Counts through a
path of $t$ steps include $X_{t-1}$ as a departure site and
$X_t$ as the final arrival.

For any assignment, arrivals are coordinatewise monotone as a prefix
is lengthened. The sum of arrivals is the sum of departures. This
justifies the maximum and minimum argument for finite supports
and capping at $q$, since the minimum with the constant has finite
support. Every legal departure off the absorbing set is backed
by an earlier arrival. Thus if the next departure would exceed
the comparison, the arrivals already exceed it too. All earlier
departures were within the comparison site by site and in prefix
order, excluding this possibility. On the terminals we use exactly
a turn regardless of their labels. The first repeated oriented edge
would require more than $q$ arrivals at its nonterminal tail,
which would force an earlier repetition. On termination the
$q|S|$ absorbed chips fill every terminal up to $q$ by this
incoming bound. I checked both directions of (2.1). The maximum
of finite singleton bounds suffices for all the terminals, and
every simultaneous solution suffices separately for each singleton.
The same argument proves the failure equivalence used with truncated
volumes.

**Arbitrary cuts.**
Before a $q$-th positive return to the new root it makes at most
$q$ departures, and the other vertices satisfy the same arrival
argument. At that return it has made exactly $q$. Propagating this
saturation backwards uses the most recent departure at each other
previously seen vertex. The neighbor to which it led either is
the new root or must have a strictly later last departure.
To traverse such a last arrow again requires exactly a full turn,
because the count is already capped. Thus on the old range every
row is full, permitting the exchange between original and current
lists. Conversely a capped assignment full there gives a finite
bound through the $q$-th return. There can be no infinite prefix
within the bound and no first excess before the return. This proves
both identities in (2.2) and the stopping-time statement by deferred
decisions.

If the interval for $t+1$ finishes, it uses $q$ departures at
$X_t$ strictly before its end and strictly after step $t$.
So the next use of step $t$'s edge is earlier than the next use
of step $t+1$'s edge. Even a third or later use has a unique
immediately preceding use. This gives the full ordered sequence
of repeats, and an infinite domain for $F$ would imply an
infinite succession of completed circuits at zero.

**Zero-one law and gradients.**
An assignment with count $k$ at a root bounds the walk up to the
$k$-th positive return there by the same first excess argument,
also without capping. Unbounded counts in such assignments imply
unbounded arrivals at each neighbor and hence unbounded counts
there. Similarly infinite visits anywhere in a single trajectory
imply infinite visits everywhere. This proves the claimed equivalence
over starts, so ergodicity gives the zero-one law. The countable
intersection of success at every singleton suffices by (2.1)--(2.2).
This checks the use of the first circuit for both possibilities.

By induction $A_j$ contains the graph ball of radius $j$. The
bound on the clock up to the current time then gives
$t\le C R_t^{1+1/d}$. I checked (2.5) also across the edge of
the completed range. Sites first seen in circuit $i$ turn fully
from $i+1$ through $j$ and use at most one turn in each of the
discovery and unfinished circuits. For an unseen site the index
$j+1$ gives bounds 0 and $q$, and neighbors in $A_j$ have
index at least $j$. The root has exactly $qj$ departures
through $T_j$. These bounds permit a difference of at most $3q$
along any edge, even at $j=0$.

## Volume, radius and shape

**Conditioning on discoveries.**
A nonterminating circuit must leave every finite set by the bound
on departures. Hence both kinds of tests terminate in bounded time.
Reaching $k$ sites is decided by the stopped word. In using it
the changed random variable is the simultaneous comparison from
the stopped range. It ignores the original phases on this range,
so one may resample them when bounding the comparison. After this
resampling the singleton volumes need only have their correct
individual laws. For infinite volumes as well,
$\min(N,|\bigcup_i S_i|)\le\sum_i\min(N,|S_i|)$, with a failure
costing $N$. On a miss the first volume is at most $k-1$.
This gives the stated truncated expectation inequality, with no
integrability assumption. Taking its uniform bound to the limit
and checking the converse by integrability proves (i) equivalent
to (ii).

For the radius inequality with $K_r$, on hitting $r$ every
site of the stopped range is at distance at most $r$ from zero.
A comparison covering distance $r+s$ requires distance at least
$s$ in some singleton or a failure. If the first volume has
finite mean, $K_r$ is dominated by it and eventually vanishes,
so a strict contraction holds for some $r$. For (3.1), resample
only the open ball bounded by the sphere. Having the sphere full
forces all possible incoming edges there. Making the interior full
cannot increase these past their capacity and keeps them all.
Every interior site now has full arrivals, and the exterior rows
and arrivals are unchanged. This verifies independence from
hitting the sphere and the factor $b_r$. Iterating either
contraction gives an exponential bound at multiples of a fixed
radius and hence at all radii by monotonicity.

**Transfer to exponential volume.**
Complementation on a finite torus uses exactly one copy of each
directed edge. Its balanced complement is a prefix of the reversed
lists. Minimality gives avoidance in one direction and the reverse
argument gives the converse. The event of reaching the sphere from
a given site uses lists strictly within that radius, so has its
lattice law for every vertex of the chosen torus. The union bound
over sphere sites gives the factor $b_s$, polynomial in $s$.
The lattice duality used afterwards is on a countable intersection
of successes in both orders. Any particular pair of completed
routings can be embedded in a sufficiently large torus unchanged.

For a cube beyond the $3^d$ central ones, each hit vertex requires
a reverse path to zero of radius at least $L$. Marks can be tested
locally even if full reverse radii are unbounded. Within one index
class the neighborhoods for these tests are disjoint. For a fixed
connected set choose its class by geometry alone. A spanning tree
walk of length $2(m-1)$ determines the set it visits, so the
factor $q^{2m}$ suffices. The resulting geometric bound on the
probability for each size $m$ sums to an exponential tail.
This yields exponential volume moments for both orders with
possibly very small constants. Exponential volume implies finite
mean directly.

**Shape and clock.**
At a finite circuit time the next extension depends only on the
field outside the current range. The sum of exponential weights
for the union is at most the sum for all singletons. A fresh
field on the entire lattice for this calculation is legitimate
given the stopped word. The first moment thus grows at most as
$K^j$, so Markov's inequality and Borel--Cantelli give the
linear outer bound. For the passage times it is essential to
return to the *same* field for the triangle inequality.
In that field monotonicity and composition of the hull maps give
the triangle inequality at every triple. The distance upper bound
gives Lipschitz continuity even without symmetry. I checked the
stationary subadditive array, its ergodicity along each nonzero
integer direction and its bounded first moments, as required by
Kingman's theorem. The expectations give subadditivity of the
deterministic directional limits. Integer homogeneity and Lipschitz
continuity give the rational extension independently of chosen
denominator. The countable intersection over rays suffices for
the finite-net approximation. The inner and outer bounds use
$1/a\le\mu(u)\le1$ for $|u|_1=1$. In particular the boundary
of the limiting convex body has zero volume. Summing
$q\alpha j^d(1+o(1))$ gives $q\alpha j^{d+1}/(d+1)$ to
leading order. The resulting scaling for sets and the $d$-th
power of this scaling for volume agree with (1.2).

## The obstruction on a cube

**Signs, multipliers and harmonic functions.**
With outgoing minus incoming counts, the first prefix contributes
$\sum_x(C_x(j_x+u_x)-C_x(j_x))$, and similarly for the second.
The common final site cancels on subtraction, leaving
$\delta_0-\delta_y$. Equal final lists allow the terms with
advanced indices to be subtracted as $\Delta h$, giving (5.1).
The two count gradients each cost $3q$, and the two label
gradients each cost at most $q-1$. Dividing by $q$ gives the
bound 8. Subtracting the two local equations in the stated order
gives $C_z(0)-C_z(1)=\delta_{z+a_0}-\delta_z$. Only labels
inside the cube enter equations at its interior sites. No bound
on either prefix length or on the height of $h$ is needed.

For the compactness step fix the central value of the difference
to zero. On every fixed finite ball there are then finitely many
possibilities. A subsequence gives an integer solution everywhere
with bounded differences. I checked the Fourier multiplier of
the positive Laplacian and the first-order zero of the numerator.
The integrability assertion holds even in dimension two. For
the lazy-walk argument each direction has probability $1/(2q)$
in each marginal, with total holding probability $1/2$. The
one-dimensional separation is symmetric and lazy up to hitting
zero. Thus bounded harmonic functions agree on neighbors by
bounded convergence. The constants in the first differences of
the harmonic remainder must be integers by decay of the real
solution. Its differences are then integers tending to zero, so
it vanishes outside a large box by following rays to infinity.
For a finite-support function the first moment of its Laplacian
is zero by symmetry, whereas the dipole's is $a_0$. This proves
the finite obstruction for either choice of initial direction
$a_0$ and uniformly over the finitely many directions.

**Path and probability.**
The square spiral visits successive perimeters and then the center
once. In higher dimension the slab snakes start and end at
transverse corners. Reflections set the required end of the
positive slab. The connector crosses the middle plane outside
the entire finite recursive path. Its horizontal section at the
top can be simple, and neither it nor the step down to the start
of the positive slab meets an earlier vertex. The starting corner
at the bottom is accessible along a line strictly below the
construction. A larger cube containing the path in its interior
thus works for every entrance by connectedness of its boundary.
The path can go outside the small cube, which avoids any assumption
about Hamiltonian paths with a prescribed end in that cube.

The extra step at the center ensures that its label is observed.
All prescribed departures are first ones, so the two possible
words each cost at most $B_*$ uniform choices. The obstruction
applies even if the future alignment cuts are earlier than these
observations, because the walks' *initial* labels are the ones
in (5.1). The auxiliary exposure of a fresh tile leaves other
tiles iid. At each trial, conditional on entry and all preceding
exposures, a particular obstructing word has probability at least
$q^{-B_*}$. The event of another entry can only reduce the
probability of continued failure. There are at most $B_*$
entries too late to count and at most one initial tile. This
checks the exponential bound on the joint event of many visited
sites and no observable obstruction.

## Conditioning for the coupling

I checked this step separately because the two copies can be
highly dependent. Iterating the one-step marginal identity and
summing over the other moves gives the conditional continuation
law for every finite word. Under recurrence the initial label
field can be recovered by reading the path, simultaneously at
all sites. Conditional on both histories its restriction at sites
unseen by that copy therefore has the ordinary fresh product
law. This statement concerns one copy at a time.

Fix the translation before conditioning. At time $n$ the later
walk is at its start with no departures. When $t>n$, the
translated path has moved for $t-n$ steps from $y$, so its
distance from zero exceeds $t$ by the choice of $t$. In either
case the required restriction of the later field is independent
of the first word of length $t$. The obstruction from that word
therefore applies. A common recurrent tail forces equality of
the entire advanced fields since it sees all sites. This is why
there is no union bound over the two cuts. For $|y|_1\le 3n+3$
there are polynomially many translations. For the rest the
stretched exponential in $|y|_1$ sums to another stretched
exponential in $n$, as claimed.

The consecutive-pair construction disintegrates each specified
joint kernel on the younger move. At each stage its conditioning
move has the correct marginal given all histories by the preceding
stage. This checks the pair transition law and, after averaging
over intermediate histories, the required marginal rule for the
two extreme walks. If every consecutive pair shares a tail, the
spatial and time offsets add after discarding finitely many
initial steps. The union bound consequently gives the gap at
delay one. This last implication needs no concentration estimate
on any offset or on the time until agreement.

**Result of the check.**
I found no unsupported step in the three stated theorems.
The transience criterion requires an appropriate coupling, and
does not by itself give convergence of range divided by time.
The shape theorem applies on the finite-mean side of the tests.
Neither gives a verdict here for every dimension and order.
The checked manuscript's SHA-256 is

6b3e28f26b89ba0ad5734af44178c915e0672f2390b9ed032ffd97018d3574ad

## Part 2: Sections 7-12

I checked Sections 7-12, SHA-256

`331a11f7b3ae61546137ada42a7bf40b99e39b127067c109fb51c34a27b2bd58`

for the periodic common order and iid uniform starting phases.
I went through the finite-mean input, the crossing test at
arbitrary aspect ratios, the geometry of the enlargement, and
the time and probability estimates.

## Capped assignments and independence

I checked the application of Theorem 2 of
Sections 1-6.
It has the same convention for the first circuit, including the
value infinity on failure. The hypotheses are $d\ge2$, iid
uniform initial rotors and a common cyclic order. It gives
both the finite-mean range asymptotic and the equivalence of
finite means for inverse orders. In particular the latter uses
the torus comparison to transfer exponential radius tails.
The crossing argument here only needs that implication from
reverse finite mean to forward finite mean.

For the infinite-mean part I checked that a finite comparison
full on $D$ bounds the chip routing from $D$ regardless of
the phases at $D$. At a first excess outside, the number of
previous arrivals would already be one larger than the allowed
departure count. The incoming bound permits at most $q$ chips
to end at each seed point, hence the final counts at all seed
points equal $q$ by the total number started. Taking the
maximum of finitely many singleton solutions and then using
minimality in both directions proves the union identity for
supports. A failed singleton rules out every comparison full
there. The prescribed whole lattice on failure therefore gives
monotonicity even if the actual uncompleted walk only explores
a small region.

Within a $q$-return interval, a repeated step away from the
start would have required $q+1$ previous arrivals there. A
repeat at the start would have required the terminating return
already. Upon completion all incoming arcs of the start were
used, and the last arrow of a previous site, if reused, needs
a full turn from that site. Following last exits backwards is
valid because their times increase towards the start of this
interval. On every site of the old range full turns are unchanged
as arc sets by the earlier usage. Other sites were fresh. This
proves the identification with the least assignment by comparison,
including equivalence of the two failure events.

For the conditional evolution I used only the following information
at each finite return time. The entire old range must be forced
to full turns. The exterior has not yet supplied any instructions,
including for a stopped word, and the rule to determine the next
support uses nothing else. Thus it is valid to use a new full iid
field at this stage. No conditional independence inside a previous
support is required. At failure we keep the artificial absorbing
state and never interpret its cardinality as the number of sites
actually covered by a finite trajectory.

## Uniformity in the box and the path choice

Every physical unit step changes all $A^{-1}$ coordinates by
at most one, including for an oblique box. Hence it changes a
tile index by at most one in maximum norm. A center rounded to
a lattice point has error at most $1/2$ in box norm, so both
containments used in bounding marking probabilities are valid.
The test reads only sites in the enlarged tile up to the first
exit. Noncompletion without exit is impossible in a finite set
by the one-use bound. Enlarged tiles with distinct indices in
one residue class modulo 16 are disjoint.

Suppose an unmarked tile is visited in the reverse circuit
and its enlargement misses the origin. For the visited site
there is a forward solution full there and supported away from
the origin. Subtract from the assignment of one copy of every
arc. At each site the remaining arcs form an initial segment of
the reversed list, so balance and the first excess argument
prevent any arrival there by the reverse walk. This proves the
mark condition even for an infinite reverse path. For a fixed
connected index set, the largest residue class outside the
exceptions can be chosen deterministically before revealing
the marks. The number of sets is bounded by the number of walks
of twice the spanning tree length using at most $3^d$ choices
per step. Thus for small enough $\delta_d$ the reverse tile
count has exponential decay independent of the shape. A finite
bound on the number of lattice points in a tile may depend
on this particular box, which suffices for finite mean volume.

For Lemma 3.2 the two union bounds cost at most a constant
times $L^d$ each. In the first, centers with box norm at most
$2L$ ensure that reaching outside the box of radius $5L$
also reaches outside their radius $3L$ translates. In the
second, the small-cell probabilities are unconditional for
the next application of $\Phi$. There is a realization in
which a crossing occurs and no discarded cell is hit. Every
vertex of the stopped crossing is included, also when a
singleton or the full seed fails. This fixes a deterministic
path. The mesh and cell diameter bounds together give distance
less than $1/8$ from any interpolated point to every point
in the chosen cell. Contracting and rounding handles the
additional initial segment. No claim is made that a new field
follows this crossing.

## Minkowski sums and translated targets

The geometric proof does not use convexity of the path.
The set $E=P+K/4$ is compact, contains zero, and is path
connected by the connected parametrization and convexity of
$K/4$. The determinant maximum is attained and nonzero.
Replacing one column at a time shows that each coordinate of
every point of $U^{-1}E$ is bounded by one in absolute value.
A determinant in $A^{-1}$ coordinates using the far endpoint
and $d-1$ coordinate directions scaled by $1/4$ has absolute
value above $3L/4^{d-1}$. The upper bound follows since all
coordinates are bounded by $5L$. Both directions of the
volume comparison follow, including the fixed factor from
enlarging to radius eight.

The paths in the proof of Lemma 4.1 have the correct endpoints
for their extensions by integer translations to be continuous.
Each term differs from the corresponding linear term by a
vector of norm at most two on the entire line. Therefore the
map for Brouwer is a continuous self-map of the stated compact
cube. At a fixed point, adding $N$ to each integer part gives
a nonnegative integer at most $2N$. The sum uses $d$ points
from fractional paths and at most $2Nd$ columns. Padding to
the common integer $m$ is permitted by the presence of zero.
Multiplying back by $U$ and using
$K/4\subset U[-1,1]^d$ proves the claimed inclusion, with
margin for rounding. In particular the new box contains $K$
even if the principal directions have changed.

For an individual target in Section 5, the first two growth trials
start at the retained origin in separate groups of layers.
Conditional on both groups, every intermediate layer can test
from the same translated box when the first stage has succeeded.
The point $u$ is chosen before the two final groups. Its error
relative to $b+p$ is within $K/8$, and the target's error
relative to $2b+p$ is within $K/2$. The sum of these errors
fits in $K$. The exponent in the middle failure probability
uses $kL^{-2d}=\sqrt k$.

I checked that $b'$ is a single deterministic shift for every
target in the new box. Its rounding error belongs to $K/4$.
Writing a target as a sum of real increments is justified by
the translated sum inclusion. Rounding the intermediate partial
sums changes each increment by a vector in the physical unit cube,
contained in $K/4$. The final rounded target is exactly the
desired one. Applying the individual bound to these $m$
increments uses disjoint future time layers. The final union
bound, unlike a product bound, allows arbitrary dependence
between targets.

## Iteration and walk time

The upper and lower lattice point estimates apply because each
box contains the fixed large cube. Rounding any point of the
half box lands in the original box, and the unit cubes centered
at the latter's lattice sites lie in the double box. The sum
of the log volume increases up to stage $i$ is bounded above
by a constant times $(\log k_i)^2$, by summing an arithmetic
progression. After fixing $k_0$, the lower sum is at least a
positive multiple of the same expression for large $i$.
In the error bound $k^\alpha$ dominates $(\log k)^2$.
The constant two on the first exponent is strictly larger than
$B^\alpha$, and $\sqrt k$ grows faster than $k^\alpha$.
This justifies a single large starting time. It also ensures
the initial cube is reached by deterministic neighbor growth.
Monotonicity interpolates the geometric sequence with at most a
fixed factor loss in the tail exponent. This proves the stated
growth estimate.

On completion of any $k\ge1$ intervals the previous range,
including sites from before $s$, lies among the departure sites
since $s$. The terminal site is the starting site of the
intervals and is included. Thus $k$ completed intervals within
$n$ moves, or before exiting a set of $n$ sites, imply at most
$n$ sites in $A_k$, with no artificial failure. The coupled
growth from the singleton $X_s$ is a subset and has the fresh
translated law. Taking $C_0$ with $c_1 C_0^2>1$ and increasing
it for the finite starting threshold makes the growth estimate
applicable. Counting at most $q$ departures per site per
interval, including a possible unfinished one, gives the
conditional tail and its summable bound. The bound on expected
exit duration uses the tail for all larger $k$, before reducing
it to one threshold.

I find no unresolved step in the exponent dichotomy. The proof
does not identify the correct case in every dimension and order.
It leaves open the stronger positive range rate and transience
assertions in the general problem.
