# aligned-rotor: check of the whole proof and referee report

This check was written by an AI model. No person has checked the proof. Part 1 is the own check of the agent that wrote the text. Part 2 is a referee report by a separate AI agent (GPT Astra at high effort, according to the name of its file).

The source that was checked has SHA-256 `1d291594be81d18d89d6f960d96a31623867f61c47d234d72c589af21c5fdb89`. The check states no checksum; the closing notes of the run that wrote it record this one for the source it reviewed. The file [aligned-rotor.tex](aligned-rotor.tex) here has SHA-256 `d8e327d68d74f0a91bd6181355b0749e07e532609ff503ad673ed2f17520abb6`. It differs from the checked source by three comment lines at the top, the label on every page, the notice on page 1, the section "Provenance of this text" and the document data. In addition: sentences referring to unposted notes are removed or reworded, and the heading no longer calls the text a research manuscript.

In the text below, names of files that are not in this repository are now plain words, and a conjecture is named by its content, without the name of a person. Nothing else was changed.

**Part 1: check of the whole proof**

# Whole-proof check of the constant radial error argument

I checked the full claim for the aligned clockwise stack, from the
definition of the process through both inclusions, in Sections 1–6.
I also checked the alternative derivation in the appendix. This is
my own mathematical review. There has been no outside referee review
or formal proof verification.

## Scope and dependency order

The target in the copied circularity note is a uniform additive error
in the Euclidean radius, with both an occupied inner ball and exclusion
outside the larger ball. The argument bounds the maximum of the
outer excess of occupied sites and the inner deficit of zero-firing
sites. The latter set includes every unoccupied site. It uses a fixed
center at the source, which gives the same existence claim for the
center \((1/2,-1/2)\) by the triangle inequality. It requires neither
a conjectural moment estimate nor a formula for the final colors.

My checks used two dependency orders.

* In the main text take the logarithmic inclusions, density and growth
  bounds from Levine and Peres and the stated potential kernel
  asymptotic. Derive the logarithmic bound for (17), then (20), (22),
  (23), (28), (37), (38) and the contradiction.
* Alternatively take the Fourier calculation and cutoff estimates,
  then the positive test and the density proof in the appendix.
  From \(D=o(r)\) use the estimate (A) in the compactness argument
  after (38). This gives \(D=O(\log r)\) before the estimates of
  Sections 3–5 are used. Resume at (17). The only part of the
  compactness argument using (38) is the proof of (40) at fixed
  \(d\ge3\). That part works with (A) when \(D/\log r\to\infty\).

## 1. Stack identities, comparisons and paths

I checked the four directed counts by residue, including \(u=0\)
and multiples of four. The identity
\(N_d(u)-N_d(u-1)=[d=\text{top}(u)]\) continues to negative integers.
The sum of counts at a vertex is \(u\). A full added round at
every vertex preserves \(\mathcal L\). With the sign convention for
current, \(\operatorname{div}j\) is outgoing minus incoming and
\(\Delta_{\rm lat} U=\mathbf1_{A_n}-n\delta_0+\operatorname{div} b\).
In a directed cycle of fired top arrows each last departure would
have to precede the next one, since the receiving site has already
kept its particle or must fire later to belong to the cycle. This
proves acyclicity where used. Extending this assertion to all initial
north arrows outside the fired set would be unsafe. The boxes in
(20) and the rectangle in (36) are inside the fired disk.

For the comparison, put \(d=u-(v+4k)\). On a positive component,
the total excess of departures is \(\sum d\). The equation demands
that the excess of arrivals be the same. All extra departures are
nonnegative there and all arrival differences from exterior neighbors
are nonpositive. If the component were contained, its top arrows
would therefore give a finite self-map, impossible by acyclicity.
For the reverse comparison it is the cylinder solution that must
be acyclic. The fixed point construction supplies this.

For the path sign, write \(\mu_d=(4-i(d))/4\). Opposite differences
in the east and north directions are \(1/2,-1/2\). At a vertex of
a counterclockwise circuit let \(a\) point back to the predecessor
and \(b'\) towards the successor. The clockwise interval beginning
at \(a\) and ending just before \(b'\) consists of the \(\ell\)
directions with right face inside. Subtracting the centered prefixes
gives \(\ell/4-\mathbf1_{\{\text{top in interval}\}}\).
For left, straight, right the possible values are respectively
\(\{1/4,-3/4\},\{1/2,-1/2\},\{3/4,-1/4\}\).
A closed circuit has four excess left turns, and at least one top
must miss the interval, else the finite enclosed vertex set is closed.
This removes the one-unit shortage in the lower bound. Reversal
negates the entire integral. A path avoiding the rim internally can
be closed by a rim arc with at most four corner turns and two joining
turns, hence the total turn on the path is bounded. Paths of length
one meet the same bound directly.

After orienting a solenoidal integer field by sign, simple cycles
and rim paths can be taken without cancellation. This gives
\(\sum |F_i|\) as the total number of steps and bounds the number
of paths by the incident multiplicity. The inequality
\(F_i^2\ge |F_i|\) uses integrality. The averaged square has weight
\(O(T^{-2})\) and an edge is near a side with probability \(O(T^{-1})\).
This accounts for both the endpoint and the edge-tail correction
in (4). Holes in the support of \(F\) do not enter this decomposition.

For (6) I re-expanded \(b=E+\nabla_{\rm lat}V\). The test
\(F=j(\cdot+v)-j+K\) has zero divergence locally because both
divergences are \(-1\), and is integer valued. The variation of
\(\nabla_{\rm lat}P(\cdot+v)-\nabla_{\rm lat}P\) about \(Hv\) is at most \(C |v|T/R\).
The case \(|v|T/R>1\) is trivial, and in the other case the
root mean square of \(F\) is bounded. Thus (4) loses \(O(T^{-1})\).
The quadratic term is the weighted difference of the energies of
\(E+F\) and \(E\), divided by two. Translating the weights in the
square costs \(O(|v|/T)\) because \(\sum |E|^2=O(T^2)\) locally.
For the gradient term the exact product identity is
\(D_i(wV)=w D_i V+V(x+e_i)D_i w\). Against \(F-\delta\) the
left side sums to zero. The RMS bounds for \(V\) after subtracting
its mean and its shift difference are \(CT\) and \(C|v|\).
Using these with \(D_i w=O(T^{-3})\) and its shift difference
\(O(|v|T^{-4})\) costs \(O(|v|/T)\) after summation. The error
in the Taylor approximation costs \(O(|v|T/R)\).
The two signs give an absolute bound on one projection, and
\(HJ+JH=J\) for a quarter turn gives the other. This use of a
second projection depends on the trace being exactly one.

## 2. Analytic estimates and references

I checked [Levine and Peres, Theorem 4.1, Proposition 4.2, and
Lemma 4.5](https://arxiv.org/pdf/1611.00411) against the mechanism,
radius convention, range of the density bound and the local use
away from the source. The walk Laplacian differs from the one
here by a factor of four. The sign and coefficient in (9) agree
with \(-g/4\) in [their potential kernel formulas (1) and
(4)](https://arxiv.org/pdf/0704.0688). No outer-bound iteration
from the older paper is used.

The difference estimates follow on a dyadic annulus of frequency
\(\lambda\) by the two-dimensional area factor \(\lambda^2\) and
multiplier \(O(\lambda^{k-2})\). The large-frequency tail after
rescaling is summable using \(N>k\). The harmonic cutoff calculation
puts two powers of inverse radius on the cutoff and kernel together
in addition to \(R^{-k}\), canceling the number of sites. For
(10) the potential for a bounded divergence uses one difference
of \(K_0\), with sum \(O(R)\) on a ball. Its second differences
use three differences with finite absolute sum in two dimensions.

The centered-square current interpolation has matching normal
components, so no spurious line measure appears in its divergence.
The first-difference interpolation for the gradient has the tent
and indicator factors in the opposite order. The first moments
at the edge coincide. Against \(\psi_T\), the second-order remainder
is \(O(T^{-4})\) per edge. A constant can be removed before using
this difference since both kernel families sum to one. This reduces
the size of the first differences on the box to \(O(T)\), giving
\(O(T^{-1})\) in (12) even when the original gradient is large.
The continuous and lattice energy comparison uses
\(\int_0^1 ((1-t)a+tb)^2\,dt=(a^2+ab+b^2)/3\).
I checked that second differences used here are taken on balls where
the sites are occupied. Only later do we need the sites to have fired.

The disk comparison subtracts the exact source singularity since
\(\Delta_{\rm lat}(|x|^2/4-nK_0)=1-n\delta_0\).
With \(C_n=n\kappa-r^2/4+(r^2/2)\log r\) the explicit function is
\(P+O(1)\) near radius \(r\). Its error on the boundary of the
inner disk is \(O(d_*^2)\) by the double zero of \(P\) and (8).
The bounded divergence potential costs \(O(r)\). The same bounds
hold on replacing \(d_*\) by \(D\) after proving (17).

The similarity derivative of \(X\) transforms \(\Delta W=\operatorname{div}B\)
with the factor \((DX)^{\mathsf T}\) on the field. It follows by
change of variables in the weak formulation. The parity in (15)
makes \(w_0\) odd. I differentiated (15) in both variables. For
example \(\partial_t g_0=\partial_{th}\Gamma*b^o_t-
\partial_{tt}\Gamma*b^o_h=\partial_h w_0-b^o_h\), and the other
component has the opposite orientation. Subtracting the bounded
Poisson extension gives zero boundary values for odd harmonic
reflection. These operations yield (16), whose loss is linear in
depth times a logarithm. At depth \(C'\log r\) the quadratic
dominates once \(C'\) is large enough. Farther inside the exact
source potential gives positivity. This justifies the stronger
inner quantity used in (17).

The gradient estimate in (18) subtracts a constant vector. Its
near part uses the bounded Fourier projection in \(L^2\) at the
smaller radius, and the gradient variation of the far part is
controlled by the integral of \(T'/|x|^3\) from \(2T'\) outwards.
The harmonic part costs \(C(1+E)T'/R\). In passing back to the
lattice the possible mean gradient of order \(\log(r/T)\) is
multiplied by the variation \(O(T/r)\) of the chart matrix.
For \(T\ge D^2\) the boundary-data gradient \(O(D^2/T)\) is
bounded on the specified balls. This proves the uniform input
(5) after removing the affine term.

## 3. Quantitative cancellation

I checked (20) with \(k=m^{1/1000}\), so in the nontrivial range
\(T=s/k^{10}\ge k^{990}D^2\) and \(s/r\le k^{-1000}\).
A shift of size \(O(k)\) and discrepancy \(O(k^{-1})\) exists
by the two-coordinate pigeonhole argument. If the discrepancy is
at least \(k^2(1/T+T/r)\), each error term after division in (6)
is \(O(k^{-1})\). If smaller, the estimate for \(N_y(s)\) implies
\(s^2/r\ge c k^{999}\) for sufficiently large \(k\).
The identity for the Hessian difference gives a lower Lipschitz
bound \(c|v|/r\) throughout the patch since \(|z+z'|\gtrsim r\).
The diameter bound for each exceptional set divided by \(s\)
is \(C(k^{12}r/s^2+k^{-8})=O(k^{-8})\). There are \(O(k^2)\)
shifts with \(O(1)\) possible integers per shift. The total
area is \(O(s^2 k^{-14})\). This includes zero discrepancy.
The unsmoothed boundary strip and moving the convolution to the
test each cost \(O(s^2 k^{-10})\).
Reflection and the chart preserve the test bounds up to constants.

For (22) I checked that the larger radius \(R=20s m^\alpha\)
fits the chart for a sufficiently small fixed \(c_3\), because
\(m\le r/s\). The cutoff can be radial. The near integral of
the singular kernel within distance \(\lambda\) costs \(O(\lambda)\),
and its truncated test costs \(O(R/\lambda^2)\) in the norm of
(20). With \(m_y(R)\ge m s/R\), the remaining exponent of \(m\)
is \(5\alpha-(1-\alpha)/1000<-\alpha\). For the far pair a
second derivative costs \(C/R\), yielding \(O(s^2/R)\) errors.
Oddness removes both the constant and tangential derivative of
the first far potential at the origin. Equation (14) forces the
same coefficient on \(t\) for its stream. The boundary value
term costs \(O(D^2)\) for values and for the oscillation of the
conjugate on the box. It is absorbable because \(m\le s/D^2\).
For \(s<D^2\) that cost is retained. No bound on the absolute
additive constant of the stream is required.


## 4. The cylinder construction

The quotient can have loops and parallel edges. I kept each of the
four directions separately. Since \(Q\) depends only on the normal
coordinate, the boundary data descend to the quotient with exactly
the chosen tangent period. For a multiple of four the stack operator
is the lattice Laplacian of the quarter count. Hence the two
multiples-of-four barriers have stack operators bounded below by
\(2M-4\) and above by \(-2M+4\) before boundary replacement.
After this replacement the inequalities only improve, by monotonicity
of incoming counts. The lower barrier is strictly below its update.
The fixed point produced by increasing iteration is at least one above
that barrier everywhere. Popping a directed cycle including a loop
would give another fixed point above the barrier and strictly below
the least one somewhere. A lifted finite cycle would project to a
closed directed walk, which contains a quotient cycle. Thus the
comparison works with the cylinder solution on the greater side too.

The heights on the lattice are in a coset of \(p^{-1}\mathbb Z\).
Equal heights give the same quotient vertex. The lattice energy test
is supported on \(O(Hp)\) edges with boundary correction bounded by
one. Its Cauchy–Schwarz bound gives (24), with \(\Delta_{\rm lat}Q=1\)
and no dependence on the linear term. Lifting to radius \(R\gg p\)
duplicates each edge at most \(O(R/p)\) times, so the mean square
energy there is \(O(H/R)\).
With \(\eta=1/(100p^2)\) and \(R=\eta H/100\), the two smallness
requirements on \(R^{-1}\sqrt{H/R}\) and
\((T/R)(1+\sqrt{H/R})\) can be satisfied simultaneously by taking
\(H\) sufficiently large for each \(p,L\). The resulting constants
in (10), (11), (18) and (5) are absolute. There is ample distance
from every test center to the end layers.

For the projection onto \(e\), an integer vector projecting to an
integer vector is a sum of integer normal and tangent vectors.
A nonzero part has length at least \(p\) by primitivity, and \(p\)
is attained. For large \(p\) a pigeonhole vector of length
\(O(\sqrt p)\) is therefore short enough to avoid zero discrepancy.
The denominator \(p^2\) gives a gap of at least \(p^{-2}\).
At \(T=100p^6\), the ratio \(|v'|/(T|\delta|)\) is
\(O(p^{-7/2})\). This verifies (25), including the independent
bounded-field argument for bounded \(p\).

On integrating the convolution over a period and a normal interval,
only normal shifts cause a difference and the loss is \(O(T)\).
The mean normal flux of \(\nabla F-B\) is constant, first as a
distribution and then almost everywhere. Endpoint mean values are
controlled from the prescribed ends by Cauchy–Schwarz and (24).
Dividing by the length of the middle interval gives errors
\(O(\sqrt\eta+H^{-1/2}+T/H)\), all absorbable in \(O(p^{-1/2})\).
Thus the slope of the comparison is prescribed to that accuracy.
Bounded second differences give variation \(O(1+p)\) in the
tangential derivative around a period. Its mean is zero, so the
potential varies by \(O(p^2)\) around that period. Both this and
\(T\) fit inside \(O(p^{10})\). Removing the mean value at height
zero costs an integer shift and an error at most one, preserving
all top arrows. This proves the needed uniformity in (23).

## 5. Long intervals of scales

At \(T=s_+/8\), the two caps in (27) are greater than \(2M\),
so a single vector with (29) exists. Solving
\(H_0v=K\) with \(H_0\) symmetric of trace one has determinant
of the two-by-two linear system equal in magnitude to \(|v|^2\).
The matrix determinant is a multiple of \(|v|^{-4}\). Its
\(O(M/T)\) upper bound forces it to vanish, since
\(T\ge (100M)^{100} M D^6/8\).
The remaining eigenvalues are zero and one. The upper estimate
\(p\le2M\) uses the exact vector. For the lower estimate the two
error terms at \(s_-\) are bounded by
\(2M(s_-/T)^2+4M^2s_-/T\), so \(p\ge M/2\).
The angular error throughout the rectangle is \(O(M/T)\).
A vector shorter than \(p\) still has discrepancy at least
\(1/(2p^2)\), and longer vectors cost at least \(p\) in (19).
Since \(b_0/4\gg p^3\) and \(b_0/4\ge MD^2\), this proves (30)
even for heights below \(s_-\). This point matters for paths
that descend far below the starting height.

For the use of (31), the base point shift in (14) is a translation
of \(t\) on chart overlaps, so one stream works throughout.
The bound for its vertical increment contains no large slope
term. Doubling heights to \(L\) costs at most \(C\epsilon L\).
For the envelope of the functions \(h_i-|t-t_i|\), a center that
wins at one location wins on the whole intervening segment to
its peak, by the Lipschitz bound and fixed priority. Restricting
the positive selection intervals to \(I\) could cut off peaks,
so I checked (34) on the full positive selection intervals first.
They are disjoint and contained in an interval of length \(4L\).
The integral on an arm of length \(d\) equals
\(d+(h_i-d)\log(1-d/h_i)\le d\), with continuity at \(d=h_i\).
This pays for all the vertical steps used in (35).

The sampling argument along the graph does not require a
pointwise derivative estimate for \(g\). Every piece has endpoint
heights comparable within a factor of two and length comparable
to those heights, including the merged remainder. Applying (31)
from a point of at most average logarithmic loss plus one gives
a total stream error \(O(\epsilon L)\) after summation. The same
increment evaluated by two vertical connections and the upper
horizontal segment differs from \(A_*|I|\) by \(O(\epsilon L)\).
The two estimates exclude (33) for both signs when \(J\) is
large, as \(|I|=L/2\). No factor depending on the number of
changes of height remains.

I expanded the actual comparison in physical coordinates. The
inward projection satisfies \(h_0=h+O(L^2/r+ML/T)\), uniformly
also close to the bottom. The radial profile equals
\((2D+h)^2/2+O(h^3/r)\) there. After the constant shift and
the choice of \(\sigma\), the unwanted terms relative to \(h\)
are bounded by a constant times
\[
 (1+D/h)(L^2/r+ML/T)+L^2/r+p^{-1/2}+(1+p^{10})/h .
\]
They are \(O(\epsilon)\) on the stated layers since
\(h\ge b_0-10,\ |A_*|\le D,\ D\ge K_1\).
In particular the error constant is independent of the large
comparison coefficient. At the bottom, (8) bounds the actual
quarter count by \(O(b_0^2)\). At the top (22) controls the sign
after choosing \(K_1\). At the test point the integer threshold
\(B_0\) is affordable since \(b_0^2/(\epsilon s)=o(1)\) uniformly.
For \(\omega=1\) apply comparison with the real aggregate greater,
and for \(\omega=-1\) with the cylinder solution greater. Across
an edge the chart coordinates change by less than three because
the inverse scale is \(a/|x|\) and the rectangle is very small
relative to \(a\). Thus the comparison path cannot jump through
the excluded layers. Its projection must come within ten of all
points of one of the specified half-length intervals, contrary to
the stream estimate. This proves (28) without assuming any
circularity estimate at the lower endpoint.

## 6. Uniformity and the contradiction

The function \(N_y\) is continuous since locally the minimum can
be taken over a fixed finite set of vectors. The minimum of its
nondecreasing branch with the two caps in (27) passes through any
dyadic band at most twice. The number of individual ratio-two steps
in a short interval, or in the two omitted ends of a long interval,
is \(O(1+\log M)\). After the single comparison (28) the cost per
band is \(O((1+\log M)M^{-\alpha})\). It is important that the sum
is over \(M=2^j\), not every integer \(M\). Its finiteness gives
an absolute bound before any given use of (28), by induction from
the top endpoint. Taking \(D\) larger than the entire bound along
the contradictory sequence is legitimate. This verifies (37),
including arbitrarily long intervals of near rationality. Below
\(D^6\), the sum of the errors \(D^2/s\) down to \(h\) is
\(O(D^2/h)\), and the remaining number of comparisons is \(O(1+\log D)\).
Multiplication by \(h\) proves (38).

At scale \(D\) the local potential bound, compactness and the limit
equation use only \(D=o(r)\), divergent \(D\) and the lattice
estimates. The normalized sum of the divergence term is \(O(1/D)\)
since one difference falls on a smooth test. The rotated lattice
still gives the ordinary Laplacian after division by the squared
mesh. Compact subsets of the positive set consist locally of
occupied sites eventually, so the density there is one.
At fixed \(d\ge3\), (38) divided by \(D^2\) gives an absolute
bound plus an error tending to zero, independently of direction.
Taking the limit separately at each fixed point leaves the same
absolute bound for the whole half plane. For the remaining strip
(8) suffices. The two positive parts compared with \(F=(d_+)^2/2\)
are subharmonic on their positive sets by (39) and satisfy the
submean inequality at their zeros. There is no surface measure
in \(\Delta F\) at \(d=0\), since \(F\) is continuously differentiable.
Both functions vanish on an exterior half plane, and the logarithmic
annulus comparison forces them to vanish globally.

I checked both extremizing choices in (17). A zero-firing site
converging to depth one contradicts positive limiting potential.
An outer occupied site converging to depth minus one need not have
positive potential, so it is the positive proportion from (7)
that contradicts the limit density there. This covers the two
possibilities and implies the stated inner and outer radius bounds.

## Appendix check

Subtracting the frequency cutoff divided by \(|\xi|^2\) leaves a
bounded multiplier with derivatives \(O(|\xi|^{-j})\). Its
nonconstant Fourier coefficients are \(O(|x|^{-2})\) by the annular
sum. The radial part has ordinary Laplacian of total mass one, fixing
the constant \(1/(2\pi)\). In the truncated positive test the double
zero at radius \(R\) allows an \(O(R^{-2})\) subtraction to keep
the outer two layers zero. Its lattice Laplacian is bounded below
by the claimed constant on the inner ball minus the point mass.
Pairing with the nonnegative potential vanishing at the center
gives average \(O(R^2)\). The kernel cutoff argument for harmonic
functions with the constant removed also works at order zero and
yields (8).

For the density estimate, a fixed averaging square centered where
the average is large contains only occupied sites. Its averaged
Laplacian is at least \(1/2\) by the boundary sum. If all nearby
averages were small, counting distinct last entries into each ball
would give exponential growth against the quadratic lattice volume.
The maximum principle after subtracting a parabola then gives
a site with quarter count of order at least \(\rho^2\) within
\(\rho/2\) of the original occupied point. The zero-site estimate
forces a whole ball on that scale. The source is excluded by the
fixed margins for large \(\rho\), and bounded radii cost only a
change of constant.

Finally the source comparison on the entire ball of radius \(r\)
leaves a nonpositive Laplacian after the divergence correction,
even if there are unoccupied sites. Its lower bound and the
density estimate give \(D=O(r^{3/4})\). The \(O(D^2)\) boundary
values add only \(O(D^2/r)\) to the harmonic gradient bound
in (A). On a sequence with \(D/\log r\to\infty\), both
\(\log r/D\) and \(D/r\) vanish. The previously checked limit
argument therefore closes the logarithmic estimate independently
of the cited shape results.

## Checks across sections

I checked three possible mismatches between the estimates.

* The physical circle for the charts has radius \(a=r-2D\).
  The first zero in (17) is at radius at least \(r-D+100\).
  Hence even the extra vertices needed for the interpolation across
  this circle are in the fired set. In the limiting argument, the
  scaled neighborhoods can cross the actual aggregate boundary.
  That argument uses the bounded lattice field \(b\) there. It does
  not require bounded second differences or top-arrow acyclicity
  in the crossing neighborhoods.
* The radial profile \(P\) has ordinary Laplacian one. In (6) we
  use only the trace at the center and the smoothness estimate
  for translated lattice differences of \(P\). The zero divergence
  of \(F\) comes from the two exact currents. No identity
  \(\Delta_{\rm lat} P=1\) is used. The polynomial \(Q\) in (23)
  satisfies both Laplacian identities exactly.
* The constants in the long-interval proof can be fixed before
  passing to the divergent sequence. First fix the chart sizes
  and the constants in (22) and (23). These give a threshold for
  \(J\) in (33) and, whenever \(D\ge K_1\), a bound \(C_4\)
  in (36) independent of \(K_1\). Choose \(K_1\) to dominate the
  upper-edge error and make \(K_1-C_4\) exceed that threshold.
  Next fix \(C_5,C_6\) and the bound in (28). Only then require
  \(D\) to exceed all these constants and the convergent series
  of Section 6. Thus no threshold depends on the length or number
  of intervals encountered.

I also ran the supplementary finite checks in a script of the
project which is not in this repository. The circuit inequality passed
on all 100,352 acyclic assignments on a three-by-three vertex grid.
For all 1,260 simple oriented rim paths on the five-by-five grid
with strictly internal intermediate vertices, the worst excess
over half the length was \(3/4\). The script tested 54 small
cylinder problems and the priority rule for the cone intervals.
It reproduced the failure of extending acyclicity by north arrows
at 87 particles, with clockwise counts \(0,1,6,3\) starting at
\((-4,-3)\). The mathematical argument is independent of these
finite checks.

## Verdict

My whole-proof check passes for the stated aligned stack and all
positive integers \(n\). The proof is nonquantitative in the final
constant. It makes no assertion about the uniform moment estimate,
the inverse-square rotor colors, or general initial rotor fields.

---

**Part 2: referee report**

# Referee report on *Constant radial error for aligned rotor aggregation on the square lattice*

## Verdict

PROVED

I find no failing step in the proof of the main theorem. My verdict uses the direct proofs in the appendix. In particular, it does not depend on accepting a prior shape theorem, any statement reported only from a simulation, or the author's assessment in the README.

The decisive step is (28). Many consecutive scales can have essentially the same short rational approximation, so summing (22) alone would leave the size of the error uncontrolled. The cylinder solution forces a side crossing if the slope changes too much. The stream function bounds the change along that crossing by an error independent of the number of scales. I checked both signs of this argument.

## Statement and match to the question

Here is the setup and theorem from the checked source, lines 47–65, with only the boldface markup changed.

Start \(n\) particles at the origin of \(\mathbb Z^2\). Release them one at
a time. A particle stops at the first unoccupied vertex it reaches.
At an occupied vertex it makes the next departure in the repeating
order east, south, west, north. The departure index is local to the
vertex and persists between particles. Equivalently, every rotor
starts north and advances clockwise before each move.

Write \(A_n\) for the set of occupied vertices, \(u_n(x)\) for the
number of departures from \(x\), and \(r=\sqrt{n/\pi}\). Use Euclidean
distance and take a ball of nonpositive radius to be empty.

**Theorem.** There is an absolute constant \(C<\infty\) such that
for every positive integer \(n\),
\[
 B(0,r-C)\cap\mathbb Z^2
 \ \subseteq\ \{x:u_n(x)>0\}
 \ \subseteq\ A_n
 \ \subseteq\ B(0,r+C)\cap\mathbb Z^2 .
\]

The brief asks for the recorded uniform constant-distance circularity conjecture. The model in the notes on the inputs and §1 of the patch note below agrees in lattice, alignment, advance rule and order. The patch note uses the same radius in §3. The circularity note discusses the two inclusions in §§7 and 12 and also uses the center \((1/2,-1/2)\). The records give no separate more restrictive formal statement of the constant-distance circularity conjecture. The theorem gives both requested inclusions for all positive integers and strengthens the inner one to positive departures. The alternate center costs at most one by the triangle inequality since its norm is \(1/\sqrt{2}\). The same slack handles equality conventions. No claim about a particular small constant, a moment bound, or a rotor pattern is required.

## Sources and applicability

Line numbers below refer to the checked source. I distinguished what can be verified in the supplied sources from what the manuscript proves afresh.

* **Circularity note, §10** (128–129, 203–262). In the circularity note, lines 321–375, the face curl is \(1-m(f)\). The right-face count and Euler's formula prove the energy inequalities for a disk of faces with fired corners. A simple circuit in a filled square encloses such a disk. For signed counts, the manuscript proves its own version from the prefix formula and acyclicity. The note leaves a question about holes open. The proof avoids that question by decomposing the perturbation into simple directed circuits and paths in a full rectangle.
* **Patch note, §4** (129–130, 683–694). In the patch note, lines 272–292, (4.2) is the stated Hessian, with \(P=U_r/4\) and \(\zeta=z/r\ne0\). Direct differentiation of (4.1) proves it. All applications stay away from zero. No identification of a real rotor patch with a quadratic phase, or assumption about convergence in §3 of that note, enters the proof.

Neither Levine–Peres paper is included in the directory or attached to the manuscript PDF. Under the no-network instruction I could not verify the presence, numbering or precise hypotheses of the following references in the originals. For each I checked the hypotheses as quoted and the independent proof of the needed conclusion. No unverified attribution is used as evidence.

| Reference as given in the manuscript | Use and check |
|---|---|
| *Laplacian growth, sandpiles and scaling limits*, arXiv 1611.00411, Theorem 4.1 (347–359, 469–494) | Two occupied-ball bounds with error \(C\log r\) for large \(r\). The stack cycles once through the four neighbors, the source is the origin and \(\lfloor\pi r^2\rfloor=n\). Positive departures farther inside follow separately at 559–569. Lines 1446–1491 prove the stronger initial estimate directly. |
| Same paper, Proposition 4.2 (352–357) | Occupied density (7). The centers are occupied. The two radii used are half the positive outer excess when that excess is at least 2, and \(D/4\) at an outer extremizer for large \(D=o(r)\). Each lies in \([1,\lvert x\rvert)\). Lines 1406–1444 prove (7). |
| Same paper, Lemma 4.5 and the Harnack consequence (360–369) | Quadratic growth from a zero, (8). The odometer is nonnegative and has bounded lattice Laplacian off the origin by conservation and bounded \(b\). Radius \(2\lvert x-y\rvert+2\) about the zero misses the source under (8). Changing Laplacian normalization changes the bound by an absolute factor. Lines 1366–1404 give a direct proof. |
| Same paper, §4.1 (1335–1337) | Credit for the smoothing and density method. The entire argument needed here is given locally. |
| *Strong spherical asymptotics*, arXiv 0704.0688, (1) and (4) and the walk representation (373–391) | Fundamental solution and logarithmic asymptotic (9). For a walk Green function satisfying \((I-P_{\rm rw})g=\delta_0\) with zero at the origin, \(K_0=-g/4\) has the correct sign and factor since \(\Delta_{\rm lat}=4(P_{\rm rw}-I)\). The appendix integral fixes this normalization independently and yields the asymptotic and the multiplier for the differences. |

## Detailed proof check

### Section 1, lines 137–343

**145–201.** The four counts sum to \(u\) even for negative integers, and increasing \(u\) by four adds one in each direction. Hence the quarter-count terms cancel from \(b\), and \(\Delta_{\rm lat}U=\mathcal L u+\operatorname{div}b\). An infinite walk in a finite set would have a nonempty finite set of infinitely visited sites closed under taking every neighbor. On a putative top cycle of fired sites the last departure times must strictly increase, since a particle arriving at a site that ever fires must be followed by a departure there, even if it is the first arrival. For comparison, summing over a contained positive component cancels internal edges. The extra outflow is nonnegative and the extra inflow nonpositive. Equality forces zero extra outflow, trapping every top arrow of the larger count. This proves the component claim without any sign condition on the counts.

**203–278.** For direction indices \(a\) (reverse incoming) and \(b'\) (outgoing), the clockwise distance \(\ell=(b'-a)\bmod 4\) gives
\[
 p_{b'}-p_a=\ell/4-\mathbf1_{\{(s-a)\bmod4<\ell\}}.
\]
This includes north as residue zero. In a counterclockwise polygon the interval counts exactly the indicated right faces, including at concave corners. The angle sum is \(2|\gamma|-4\) quarter turns. All indicators equal to one would trap the arrows of the closed interior, so the lower bound is \(-|\gamma|/2\). For an open rim path the closure controls the **signed** turn sum even if the path winds back and forth. Both endpoint errors are bounded. Removing cycles leaves paths whose ends must be on the rim by interior balance. All traversals of any fixed edge have the same orientation, so their lengths add to \(\sum|F_i|\le\sum F_i^2\). This proves (3). For (4) the strip of possible square centers for a given rim edge has area \(O(T)\), density \(O(T^{-2})\), then the area normalization contributes another \(O(T^{-2})\). Changing to tail membership has the same cost.

**280–343.** The difference of currents plus \(K\) is integer and divergence free because the two translated divergences both equal \(-1\). All needed shifts fit inside the specified balls. The mixed finite difference of \(P\) is \(Hv+O(|v|T/R)\). After the trivial large-error case, (5) bounds the local root mean squares of \(E,F,\nabla_{\rm lat}V\), so (4) costs \(O(T^{-1})\). Expanding \(E+F=E(\cdot+v)+\delta+e\) and shifting the weight costs \(O(|v|/T)\) in the quadratic term. The cross term with \(\nabla_{\rm lat}V\) requires care. It is the **whole** \(F-\delta\) that has zero divergence. After summation by parts one may split it. Subtracting the square mean gives \(\|V\|_2=O(T^2)\) by lattice Poincaré and \(\|V(\cdot-v)-V\|_2=O(T|v|)\) on the needed support by telescoping. Thus shifting the difference onto \(V(\cdot+e_i)D_iw\) costs at most
\[
 C T\big(T|v|T^{-3}+T^2|v|T^{-4}\big)=O(|v|/T).
\]
The \(e\) term costs \(O(|v|T/R)\). This leaves \(\delta\cdot\langle b\rangle\) with the stated error. Negating both integers reverses the projection, and \(HJ+JH=J\) gives the other projection with the same lengths. No estimate on the subtracted affine slope is needed.

### Section 2 and the appendix, lines 345–624 and 1330–1491

**373–419, 1342–1364.** Applying the lattice Laplacian to the numerator in the appendix yields the denominator times the cosine, hence the integral gives a unit point mass. The Taylor remainder in the denominator starts at order four. After subtracting the cut-off inverse square, rescaling a dyadic annulus gives a smooth remainder with uniformly bounded rescaled derivatives. Summing the bounds for its Fourier coefficients above and below \(\lambda=|x|^{-1}\) gives \(O(|x|^{-2})\). The radial flux of the other term tends rapidly to one, giving precisely \(+(2\pi)^{-1}\log|x|\) plus a constant and a rapidly decaying error. For \(k\ge1\) the difference factors give order \(\lambda^{k-2}\) before integration, integrable even for \(k=1\). The same dyadic sum gives (9).

For harmonic functions the cutoff identity is valid by finite support. After moving the cross-term difference off the function, the annulus weights are \(O(R^{-k-2})\), as needed for the mean bound. For \(k=0\) one first subtracts the logarithmic constant from the kernel, which changes no convolution with a compactly supported Laplacian. In (10) summing first differences costs \(O(R)\), while third differences are absolutely summable in dimension two. Lattice Poincaré on a comparable square, using the permitted enlargement, gives the gradient version.

**1366–1404.** The double zero makes the barrier nonpositive in the outer two layers after the subtraction of \(C_0/R^2\). It is positive on the inner three quarters by first fixing a large cutoff for the asymptotic error, then taking \(R\) large for the remaining finitely many sites. At positive sites truncation only increases the Laplacian. The quadratic contributes \(1/(\pi R^2)\). Pairing with the nonnegative function vanishing at the center thus bounds its sum on the inner ball by \(O(R^4)\). The subtracted convolution there costs \(O(R^2)\) by the integrable logarithmic bound. An \(R/8\) ball about any point of the half ball fits with room to spare and its area is comparable. The harmonic mean estimate gives (8), with bounded distances handled by the neighbor inequality.

**1406–1444.** The square diameter \(2\sqrt2 k\) permits (8) under the \(20k+20\) separation. High average forces occupation throughout the square, so the bounded divergence field costs only \(O(k^{-1})\) after averaging. If all nearby averages were small, each departure count would be bounded by the stated \(M\). For every settled particle in the closed radius-\(j\) ball its last entry uses a distinct departure from the next shell because the source is outside. Consequently \(N_{j+1}\ge(1+1/M)N_j\), impossible up to sufficiently large fixed \(R_0\). The order of choices is \(k,R_0,\rho\), with bounded \(\rho\) absorbed into the density constant. Subtracting the quadratic with Laplacian \(1/2\) leaves a subharmonic function on the high set. A maximizing boundary site cannot be on the low part. The resulting \(U\gtrsim\rho^2\) point lies within \(\rho/2\) of the original site. Taking \(c'\) with \(3c'<1/2-c'\) and \(C(c')^2\) sufficiently small excludes any zero nearby by (8), proving (7).

**421–458.** Continuity of the normal traces gives the stated distributional divergence with no edge masses. The two interpolation weights for an edge have unit mass and the same midpoint. Taylor expansion therefore gives \(O(T^{-4})\) for the difference of the test weights. Their partitions of unity cancel a constant gradient exactly. The remaining \(O(T)\) variation on \(O(T^2)\) edges gives \(O(T^{-1})\), and moving the bounded \(b\) weight costs the same. The integral of a squared linear interpolation of \(a,b'\) is \((a^2+ab'+b'^2)/3\), giving both energy inequalities.

**460–494, 1446–1468.** Write \(S=|x|^2/4-nK_0+C_n\). The sign and constant give \(\Delta_{\rm lat}S=1-n\delta_0\) and \(S=P+O(1)\) at radius comparable to \(r\). Even before any shape bound, subtracting the potential of the cut-off divergence from \(U-S\) leaves Laplacian \(\mathbf1_{A_n}-1\le0\) on the radius-\(r\) ball. Its boundary lower bound is \(-Cr\). Thus \(U\ge S-Cr\) inside. The double zero gives positivity to depth \(C'\sqrt r\) and beyond, using the fixed-radius split at 565–569 near the source. Counting unit cells leaves \(O(r^{3/2})\) other sites. The density ball at an outermost point is entirely outside the inner ball, giving \(D=O(r^{3/4})=o(r)\).

With an occupied disk and a nearby exterior zero, (8) bounds \(U\) by the square of the depth on the stated outer annulus. The smaller balls used in (10) stay inside the occupied region. Subtracting the translated quadratic removes the unit Laplacian there. This bounds second differences, hence \(B\), and \(\operatorname{div}j^*=-1\) gives (13). On the whole smaller disk the preceding remainder is now harmonic, so the boundary bound gives \(|W|\le C(r+d^2)\) on the annulus, including interpolation error. This works with \(d=D=o(r)\) before the logarithmic improvement.

**496–582, 1470–1491.** The chart has orthogonal columns \(iX/a,-X/a\) with equal length and positive orientation. In the weak equation the scale factors cancel as stated. The reflected tangential component is odd and the normal component even, making \(w_0\) odd. Differentiating (15) distributionally gives both components of (14), including the sign \(g_t=w_h-\beta_h\). The kernels of order \(|x|^{-1}\) against a compactly supported bounded field give continuous potentials by local integrability and translation continuity. The Poisson extension has the claimed size and gradient by its kernel or interior estimates. The remaining harmonic function has continuous zero trace on the smaller diameter and admits odd reflection. The smaller disks used for its conjugate are simply connected.

The near integral for the increment of \(w_0\) is \(O(h)\) and the far integral is \(O(h\log(r/h))\). For \(d=O(\log r)\) these estimates give (16), and \(P\) dominates the error at a sufficiently large multiple of \(\log r\) in depth. For the independent route with \(d=D=o(r)\), the reflected harmonic gradient costs \(O(1+D^2/r)\), giving (A). At any fixed rescaled depth at least 3 the extra error divided by \(D^2\) is
\[
 O_{t,d}\big((1+\log r)/D+D/r\big).
\]
It vanishes on a putative sequence \(D/\log r\to\infty\). The limit argument checked below uses (A) in place of (38) and needs only (7)–(9), conservation, (17), and \(D\to\infty,\ D=o(r)\) otherwise. This proves \(D=O(\log r)\) without using (18)–(38). The disk at \(a=r-2D\) is fired by definition.

**584–624.** Plancherel applies to the bounded compactly supported input, with projection multiplier of norm at most one. For the smaller disk, the near input has \(L^2\) norm \(O(T')\), and the outer part contributes variation at most \(C\int_{2T'}^\infty T' u^{-2}\,du\). The harmonic gradient has root mean square \(O(1+E)\), so interior differentiation gives (18). In the chart the possible mean of the potential gradient is \(O(1+\log(r/T))\). Multiplying it by the \(O(T/r)\) change in the inverse derivative is harmless. The distance margin and \(T\ge D^2\) bound the Poisson gradient. With a fixed enlargement the bilinear comparison applies to all required edges, and affine interpolation is exact. This supplies (5).

### Section 3, lines 626–770

**626–709.** For large \(k=m^{1/1000}\), \(s\ge D^2 k^{1000}\), so \(T=s/k^{10}\) satisfies both \(T\ge D^2\) and \(Ck\le T/10\). The centers kept in the argument have all needed buffers for (1), (5), (6) and (12). The boundary strip has area \(O(sT)\), and the test variation elsewhere has integrated cost \(O(sT)\). Pigeonholing supplies a nonzero difference of lattice points. Under (21) the residual is positive and each term in (6) is \(O(1/k)\).

I checked in particular the case of an **exactly zero residual**, where (6) cannot be used. Failure of (21) implies
\[
 k^{1000}\le C(k+k^{12})+(1+Ck+k^{-8})s^2/r,
\]
so \(s^2/r\gtrsim k^{999}\). The inverse-square difference has absolute value \(|z-z'||z+z'|/(|z|^2|z'|^2)\), with both radii and \(|z+z'|\) comparable to \(r\). Thus for each \(v,K\) the failure set has diameter at most
\(Cs(k^{12}r/s^2+k^{-8})\le Cs k^{-8}\).
The range diameter \(O(ks/r)\) and the tolerance are bounded, so there are \(O(1)\) integer targets for each of \(O(k^2)\) vectors. The total area is \(O(s^2 k^{-14})\). This is sufficient for (20) even with the strip loss. The change of variables on the smaller half disk preserves the test bounds up to a constant, and the two reflections need no matching boundary values of the tests.

**711–770.** The choice of \(c_3\) keeps \(R=20sm^\alpha\) within the weak estimate and \(Q\) inside radius \(R/2\). The monotone entries and decreasing cap give \(m_y(R)\ge ms/R\). Cutting off at \(\lambda=sm^{-\alpha}\) costs \(O(\lambda)\). The remaining near contribution is bounded by
\(Cs m^{5\alpha-(1-\alpha)/1000}\le Cs m^{-\alpha}\).
For the far sources (14) is the harmonic conjugacy relation in the smaller disk. Oddness of the first potential forces the linear parts to be \(a'h\) and \(a't\) with the same sign. Integrating the third derivative kernel gives \(O(1/R)\) for the second derivatives. The boundary Poisson term and conjugate oscillation cost \(O(D^2)\) since \(h\ge s/4\), and \(D^2\le s/m\). Evaluation at \((0,s)\) fixes the common slope. For \(s<D^2\) the untruncated near kernel has integral \(O(s)\) on the indicated support. On overlaps, translating \(t\) gives the identical field in (14), so the streams differ only by a constant. This justifies using one stream for many base points.

### Section 4, lines 772–927

**778–832.** Primitivity identifies the quotient with heights spaced \(1/p\) apart, so the interior is finite. The incoming map is coordinatewise monotone even with loops. The rounded lower barrier has \(\mathcal L\) at least \(2M-4>1\), the upper one at most \(-2M+4<1\). Only finitely many adjacent exterior data must be bracketed. Iteration from below gives a fixed point strictly above the lower barrier and minimal among solutions above it. Deleting a simple top cycle, even a loop, would preserve the equation at every vertex and remain above the barrier. A directed cycle after lifting would yield a closed directed walk in the quotient. This also explains why the direction of iteration matters.

**834–887.** Since \(\Delta_{\rm lat}Q=1\), the equation for \(f\) has exactly the divergence right side. Testing with \(f-f_b\) gives
\(\|\nabla_{\rm lat}(f-f_b)\|_2\le\|b-\nabla_{\rm lat} f_b\|_2\)
on the edges meeting the interior. There are \(O(Hp)\) of these counting multiplicity. Exterior errors are bounded by one, so (24) and its interpolated version are independent of the possibly large linear part of \(Q\). Lifting costs \(O(1+R/p)\) periods on a radius-\(R\) ball, giving root mean square \(O(\sqrt{H/R})\) for \(R\gg p\). For fixed \(p,L\), \(H/R=10^4p^2\) is fixed as \(H\) grows. Thus both \(R^{-1}\sqrt{H/R}\) and \((T/R)(1+\sqrt{H/R})\) can be made at most one even after fixed enlargements. The extra margin with \(\eta/2\) supplies (10), bounded \(B\), and the equation for (18) throughout the needed neighborhood. This yields (5) with absolute constants.

The two integer projections of an exactly resonant vector are multiples of primitive orthogonal vectors of equal length \(p\). Hence no shorter nonzero vector is resonant. The entries of the projection have denominator dividing \(p^2\), so pigeonholing at \(\sqrt p\) gives a residual between \(p^{-2}\) and \(C/\sqrt p\) for large \(p\). The translation error is at most \(C\sqrt p\,p^2/p^6=Cp^{-7/2}\), with zero curvature variation. Bounded \(p\) requires only bounded \(B\). This proves (25).

**889–927.** Tangential averaging commutes with shifts along the period. Normal shifts in the convolution cost at most \(CT\) at the interval ends, within the enlarged bounded region. Averaging the divergence equation gives constant normal flux. The energy per period divided by \(p\) bounds the integral of \(|\overline F'|^2\) by \(CH\). At \(H+3\) and \(-H-3\) every interpolation corner is exterior, so Cauchy–Schwarz and (26) yield
\[
 |\lambda|\le C(p^{-1/2}+T/H+H^{-1}+\sqrt{\eta+3/H}).
\]
This is \(O(p^{-1/2})\) for the allowed \(H\). Over a tangent period, nearby lattice gradients differ by \(O(1+p)\) by telescoping in the buffered slab. The tangential derivative has mean zero, so integrating the resulting pointwise bound costs \(O(p^2)\) in oscillation. The \(O(T)\), \(O(p^2)\) and rounding costs fit into \(Cp^{10}\). A single global shift by a multiple of four preserves the top arrows and equation. This proves (23) for every prescribed real slope.

### Section 5, lines 929–1183

**935–1003.** On a long interval \(T\ge q^{100}MD^6/8\) and \(r/T\ge8M\), so only \(N_y\) can give the upper bound at \(T\). If \(v=(a_1,a_2)\), the system for \(H_{0,11},H_{0,12}\) has rows \((a_1,a_2),(-a_2,a_1)\) and right side \((K_1,K_2-a_2)\) using the components of \(K\). Its determinant is \(|v|^2\). The matrix error is at most \(2M/(T|v|)\), which forces the rational determinant to vanish by the denominator bound. The eigenvalues are 0 and 1. A rational column gives the normal direction and choosing the inward sign gives the asserted distance.

The exact resonance gives \(p\le 2M\). At \(s_-\), the error terms other than \(p\) in the upper bound for \(N_y\) are at most \(2M(s_-/T)^2+2Mp\,s_-/T\), less than \(M/2\). Thus \(p\ge M/2\). For nearby base points the perturbation on vectors shorter than \(p\) is \(O(pM/T)\ll p^{-2}\). Such vectors therefore cost at least \(h/(2p^2)\), and longer ones cost at least \(p\). Both caps in (19) are large enough down to \(b_0/4\). This proves (30), including heights that might lie below the original scale interval.

**1005–1111.** Dividing (22) by \(h'\ge h/4\) gives the first estimate in (31). The stream estimate uses an increment, so all constants from changes of base point cancel. The vertical increments sum geometrically to (32). The graph need not follow an ordered subset of the path. Ten-unit coverage gives \(H\ge b_0-10\). With fixed priority a winning cone stays selected all the way to its center, since it gains at the maximum possible speed. This deals also with ties along whole arms. Extending the choice outside \(I\) before integrating is important for arms whose centers lie outside \(I\). Their disjoint total length is at most \(4L\), and each length-\(d\) arm contributes
\(d+(h_i-d)\log(1-d/h_i)\le d\)
with the endpoint interpreted by continuity. Hence (34) controls the vertical chain loss in (35).

The partition lengths lie between \(0.1\) and \(0.21\) times the starting height, including the merged piece. All heights on a piece are therefore comparable within the ratios in (31). Applying the stream bound from a point of at most average logarithmic loss plus one to **both** endpoints costs \(O(\epsilon d)\). The increments telescope. Their signed excess is at least \(J\epsilon L/2-C\epsilon L\), whereas the two vertical moves and the comparison at height \(L\) bound its absolute value by \(C\epsilon L\). No factor counting the pieces or the height doublings remains.

**1113–1183.** Here \(L^2/r\le 2M/q^{20}\) and \(ML/T=M/q^{10}\). The height error in substituting \(h_0\) for \(h\) is \(O(q^{-8})\), multiplied by at most \(C(h+D)\) in the quadratic since \(D\ge K_1, |A_*|\le D\). The radial Taylor error divided by \(h\) is \(O(L^2/r)\). With the constant \(2D^2\) restored, the remaining errors divided by \(h\) are bounded by \(C((p^{10}+1)/b_0+p^{-1/2})\). All are \(O(\epsilon)\), proving (36) with constants independent of the later choice of \(K_1\).

Both equations hold in the rectangle and each field is acyclic there. At the top the signed tilt dominates (22) and (36). At the bottom a rounded exterior zero at distance \(O(b_0+D)\) permits (8) since \(b_0\ll L\ll r\). For a violating scale, rounding the starting point is covered by (31), and \(b_0^2/(\epsilon s)\le q^{-10}M^{\alpha-1}D^{-2}\to0\) uniformly. For positive sign the component is \(\{u>v_0+4B_0\}\), for negative sign it is \(\{v_0>u+4B_0\}\). The upper field is acyclic in each case. An edge cannot jump a forbidden layer since the local inverse chart has derivative norm \(e^{h/a}\) close to one. An exit must therefore reach a side, giving the required coverage in one of the two intervals. By (36) each point on the interior path satisfies (33) with \(J=K_1-C_4\). Taking \(K_1\) large and then \(D\) sufficiently large proves (28).

### Section 6, lines 1185–1328

**1187–1232.** On a compact interval the length penalty bounds the candidate vectors by the cost of any fixed competitor. The minimum defining \(N_y\) is therefore continuous and nondecreasing. Cutting the increasing minimum by the decreasing cap gives at most two intervals per dyadic level. On the long ones \(L/(q^{50}s_-)\ge q^{40}/8>1\). The two end ranges require only \(O(1+\log M)\) comparisons by (22), and (28) covers every intermediate endpoint at once. The sum of the costs converges since \(\alpha>0\). Its constants were fixed independently of \(D\), so a partial descent to \(L\) already gives the hypothesis \(|A_y(L)|\le D\) for large \(D\). Below \(D^6\) there are \(O(1+\log D)\) bounded terms and the \(D^2/s\) terms sum to \(O(D^2/h)\). Multiplication by \(h\) gives (38).

**1234–1285.** For \(D=o(r)\) every fixed compact set after scaling is far from the source and has exterior zeros within \(O(D)\) in physical units, with constants depending on the compact set. The convolution and interior harmonic bounds give lattice first differences \(O(D)\), so bilinear interpolation gives a locally uniform Lipschitz bound after scaling. Arzelà–Ascoli and weak-star compactness on bounded sets with separable \(L^1\) predual give simultaneous subsequences by diagonal extraction. There are \(O(D^2)\) relevant cells for each test. After normalization, the bounded field paired with first test differences costs \(O(D^{-1})\). Orthogonality gives the usual Laplacian in the leading term of the centered second differences, with total normalized remainder \(O(D^{-2})\). The cell-average error tends to zero. On compact subsets of \(\{f>0\}\) uniform convergence forces occupation at every lattice site eventually. For \(d<-1\) all nearby vertices are exterior eventually. This proves (39).

**1287–1328.** The depth is \(a\log(a/|Z|)=(d-2)D+O_{t,d}(D^2/r)\). For each fixed \(d\ge3\) this eventually lies in the range of (38). After division by \(D^2\) the term depending on \(t,d\) tends to zero and the surviving bound is absolute. The same pointwise argument works with (A) on the appendix sequence. Thus the bound for the single limiting function is global even though the index needed for each point can vary. On the remaining strip (8) with distance at most \(6D\) is uniform. The profile \(F=(d_+)^2/2\) has continuous first derivative, hence no interface mass in its Laplacian. On each strict positivity set of the two differences the distributional Laplacian has the correct sign for subharmonicity, and continuity gives the submean inequality there by mollification. At zeros of each positive part the inequality is automatic. The annular logarithmic comparison therefore forces both positive parts to vanish.

Local uniform convergence rules out the moving zero approaching \((0,1)\). An occupied extremizer need not itself fire, but (7) puts a positive normalized mass under the fixed cutoff near \((0,-1)\), including the centered cells for all large \(D\). This contradicts \(\rho=0\) there. These two alternatives exhaust unbounded \(D\). Each fixed aggregate is finite and the additive buffer in (17) takes care of the boundary convention.

## Counterexample checks and other issues

I also ran two finite checks locally. They supplement the arguments above.

* I checked the vertex identity for all 48 combinations of reverse incoming direction, nonreturn turn and stack residue, and the signed edge identity for counts from \(-12\) to \(12\). On a \(3\times3\) vertex square I enumerated all \(4^9\) arrow fields, discarding those with a cycle inside. For all 100,352 remaining assignments I tested the 13 simple undirected circuits of length at least four, up to reversal and starting point. No violation of (2) occurred. There were 25,252 assignment–circuit pairs attaining equality. If acyclicity is dropped, the four clockwise arrows around a single face give counterclockwise sum \(1-4=-3\), violating the bound 2.
* I tested lower iteration in 192 small quotient problems. I used all primitive normals \((A,B)\) with components in \([-3,3]\), heights \((Ax+By-\theta)/p\) with \(\theta=0,2/3\), \(p=\sqrt{A^2+B^2}\), \(\sigma p=-25,0,25\), and \(H=4\). This includes loops and parallel edges. Each iteration respected the barriers, stabilized and had no interior top cycle. This tests the construction only. The large-\(H\) estimates are checked analytically above.

I found no fatal or serious issues. The following are minor.

* **Minor — scale convention at (12), lines 438–442.** It would help to repeat \(T\ge10\) from line 268. All uses have this property. If read for arbitrarily small \(T\), the estimate fails for \(u\equiv0\) and a lattice center. Then \(B=b=-c\), the integral is \(-c\) and the sampled term for small \(T\) is \(-c\,\psi(0)T^{-2}\), with \(\psi(0)>0\).
* **Minor — companion links.** The README refers to absent whole-proof checks, scripts and finite-check files. Its relative project-note links also omit the supplied sources directory in this distribution. The supplied notes are identifiable and the proof uses no missing companion as a lemma.

## Coverage

I checked the mathematical text of the checked source line by line from the model and overview (47–135) through §§1–6 and the appendix (137–1491), including the estimates referenced across sections. I read the brief, both READMEs and the cited parts of the circularity and Hessian notes, checking the relevant formulas and proofs there. I skimmed unrelated parts of those notes and searched the other two patch records for scope. I used the numbered Markdown companions for spot checks only. I skimmed the TeX formatting and diagram, and did not independently check the PDF rendering or reproduce project experiments. The external source limitation is recorded above.
