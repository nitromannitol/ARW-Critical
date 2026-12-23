# short-pairs: check of the whole proof

This check was written by an AI model. No person has checked the proof. It is the own check of the agent that wrote the text; no separate referee report covers the text.

The source that was checked has SHA-256 `877d1753c709a103c4dbecac7f11f3b5982f20628c39acedad43566969c0018a`. The file [short-pairs.tex](short-pairs.tex) here has SHA-256 `56d421e6c65f1db53302fdf047c4a66da176113a549c93e913f56cebad4ff1bb`. It differs from the checked source only by three comment lines at the top, the label on every page, the notice on page 1, the target of one link to the output of the program and the section "Provenance of this text". Line numbers below refer to the checked source; from the first section to the end of the last section, add 12 to find the line in the file here.

The check file was converted from LaTeX to Markdown; links to files that are not in this repository are now plain words and links to check files point to their Markdown versions. The other source checksums below are those of the sources as they were checked; the files published here differ from them in the same way. Nothing else was changed.

## Statement and dependencies

I checked [the paper](short-pairs.pdf) with the following
SHA-256 source identifier for [`short-pairs.tex`](short-pairs.tex).

877d1753c709a103c4dbecac7f11f3b5982f20628c39acedad43566969c0018a

I used the following prior work, in order
[common orders](common-orders.pdf),
[its integer computation](velocity_coefficients.py) and
[isolated chords](isolated-chords.pdf). Here are their source identifiers
in the same order.

c2f5e6673959509663753d1d234cf2d67aef465d6d5076059ed99ccb740f269a\
582373d2df88b0e7f888e23ac0defa1a80408292a77eadb9d2a87feb842f058e\
eb9aabf4170650fb3f794274821e36e9fd0d96e70c2c9c0cba9ab4a3bce722c4

The [first](common-orders-check.md) and
[second](isolated-chords-check.md) prior checks cover the inputs.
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
