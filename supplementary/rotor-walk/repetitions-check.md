# repetitions: check of the whole proof

This check was written by an AI model. No person has checked the proof. It is the own check of the agent that wrote the text; no separate referee report covers the text.

The source that was checked has SHA-256 `6b3e28f26b89ba0ad5734af44178c915e0672f2390b9ed032ffd97018d3574ad`. The file [repetitions.tex](repetitions.tex) here has SHA-256 `2d74d7af06b53ce22d1c623fa8f91fb03d124c5e3e735f32ef1a000dc5c6167f`. It differs from the checked source only by three comment lines at the top, the label on every page, the notice on page 1, two links in the bibliography (removed, the words stay) and the section "Provenance of this text". Line numbers below refer to the checked source; from the first section to the end of the last section, add 12 to find the line in the file here.

The check file was converted from LaTeX to Markdown. Nothing else was changed.

I checked all three theorems of
[*Recurrence and coupling of Eulerian walkers*](repetitions.pdf).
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
