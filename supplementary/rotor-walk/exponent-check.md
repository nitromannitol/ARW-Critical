# exponent: check of the whole proof

This check was written by an AI model. No person has checked the proof. It is the own check of the agent that wrote the text; no separate referee report covers the text.

The source that was checked has SHA-256 `331a11f7b3ae61546137ada42a7bf40b99e39b127067c109fb51c34a27b2bd58`. The file [exponent.tex](exponent.tex) here has SHA-256 `3c02a518b3b870c9178b718483e5af394717b8ecfac844aaad1da7bdd669c2f4`. It differs from the checked source only by three comment lines at the top, the label on every page, the notice on page 1 and the section "Provenance of this text". Line numbers below refer to the checked source; from the first section to the end of the last section, add 12 to find the line in the file here.

The check file was converted from LaTeX to Markdown. Nothing else was changed.

I checked `exponent.tex`, SHA-256

`331a11f7b3ae61546137ada42a7bf40b99e39b127067c109fb51c34a27b2bd58`

for the periodic common order and iid uniform starting phases.
I went through the finite-mean input, the crossing test at
arbitrary aspect ratios, the geometry of the enlargement, and
the time and probability estimates.

## Capped assignments and independence

I checked the application of Theorem 2 of
[Recurrence and coupling of Eulerian walkers](repetitions.pdf).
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
