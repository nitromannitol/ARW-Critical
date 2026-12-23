# squares: checks of the three parts

These reports were written by AI models. No person has checked the proofs.

In the reports below, names of files that are not in this repository are plain words, and a conjecture is named by its content, without the name of a person.

[squares.tex](squares.tex), SHA-256 `e7996401520127a9f00d38311c0959ce3b23ce6959afbfc268c01a8b44668715`, was put together by script from three texts. **The merged text as a whole was compared with its sources by script and was not checked again.**

| Part of squares.tex | source | SHA-256 of the checked source | check |
|---|---|---|---|
| 1 | first: constant radial error | `1d291594be81d18d89d6f960d96a31623867f61c47d234d72c589af21c5fdb89` | A below: own check and referee report |
| 2 | second: flat comparison, current, disk potential | `070f65cfe17ab103c00c79a50a5b445f0ea4372758ec19212f58e94a84dfea0a` | C below: referee derivations of lines 53–498; lines 116–118 looked at by a second reader |
| 3 | third: squares and patches | `dab82ba029eb124a68f5a86833acf9a224f44e96c269b1fa817c7fa4abb77d2a` | B below: own check; C below: referee derivations |

The first source is also the file [aligned-rotor.tex](aligned-rotor.tex) here, up to the notice, the label and the section on provenance. The second and third sources were not posted before.

**Numbers in the reports.** Line numbers, section numbers, theorem numbers and equation numbers in the reports are those of the sources. Section n of the second source is Section n of Part 2; its theorem and two lemmas are Theorem 2.1 and Lemmas 2.2 and 2.3. Section n, Theorem or Lemma n and equation (n) of the third source are Section n of Part 3, Theorem or Lemma 3.n and equation (3.n).

**Where the merged text differs from the sources.** Pointers from one source to another, and to unposted notes or an unpublished book, now point to statements and sections of the merged text. In three places of Part 3 a short argument stands instead of a pointer: the form of the quadratic phases, the termination of the walk, and the unit Laplacian on a monochromatic disk. The estimates for higher differences and for harmonic lattice functions are those of Part 1. One remark of the third source, which pointed to a further counterexample in another text, is left out.

**Objections and repairs.** The referee report behind C also treats other texts, which are not part of this one. It names one repair, in one of those other texts. It names no objection to and no repair of the second or third source.

A second reader, another AI agent, looked at lines 116–118 of the second source. They are a page break, the heading of Section 2 and an empty line, so they contain no statement. The two sentences which end the proof of the size of the flat field (Lemma 2.2) are lines 111–113, inside the range 95–115 which the referee derives again. The second reader derived them too, as follows.

Here $V=m/4\ge 0$ is nondecreasing, $V=M/4$ on $t\ge0$, and $K\ge0$ is even, supported in $[-1,1]$, of integral one. So $(K*V)(0)\ge (M/4)\int_{x\le0}K=M/8$. Also $b\ge-M$, since $m=0$ for $t<-M$, and $b\le 0$. The formula $(K*V)(t)=(t-b)_+^2/2+O(1+(t-b)_+)$ holds for $t\le0$ with a constant independent of $M$. At $t=0$ it gives $M/8\le b^2/2+C(1-b)$. If $-b\le H+1$, the right side is bounded in terms of $H$; hence $-b>H+1$ for large $M$. Since $V$ is nondecreasing and $K$ lives on $[-1,1]$, $(K*V)(t-1)\le V(t)\le (K*V)(t+1)$. For $h<H$ and $t=b+h$ one has $t+1<0$, so the formula applies at $t\pm1$ and gives $V(b+h)=h_+^2/2+O(1+h_+)$. Thus $v(x)=m(b+h)$ has $v/4=h_+^2/2+O(1+h_+)$; it vanishes for $h<0$ and is positive for $h>0$ by the definition of $b$ and monotonicity.

In the text below, names of files that are not in this repository are now plain words, and pictures are left out, and a conjecture is named by its content. Nothing else was changed.

## A. Checks of the first source

**Check of the whole proof (by the writing agent)**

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

Here is the setup and theorem from the first source, lines 47–65, with only the boldface markup changed.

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

Line numbers below refer to the first source. I distinguished what can be verified in the supplied sources from what the manuscript proves afresh.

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

I checked the mathematical text of the first source line by line from the model and overview (47–135) through §§1–6 and the appendix (137–1491), including the estimates referenced across sections. I read the brief, both READMEs and the cited parts of the circularity and Hessian notes, checking the relevant formulas and proofs there. I skimmed unrelated parts of those notes and searched the other two patch records for scope. I used the numbered Markdown companions for spot checks only. I skimmed the TeX formatting and diagram, and did not independently check the PDF rendering or reproduce project experiments. The external source limitation is recorded above.

## B. The writing agent's own check of the third source

<span> **Whole-proof check**</span>  
<span>Monochromatic squares in aligned rotor aggregation</span>

I checked the complete argument in the third source, including the
strengthenings of the three requested conclusions. The references to
equations and lemmas below are to that paper. This is my own second
check. The calculations with finite aggregates are separate from the
deductions in the proof.

# Claims and logical dependencies

**Existence and exponent.** The order of choices in Theorem 1 is
essential. For fixed \(w\) there are only two branches. First fix an
inward displacement factor \(A_w\) large enough for (20) on both. Then
all sufficiently large \(T\) are allowed, uniformly over \(r\ge T^2\).
Failure of a positive lower bound on the ratio of largest side to \(T\),
valid above some threshold, would give a sequence with \(T\ge j\) and
ratio below \(1/j\). The limiting contradiction in Section 8 excludes
exactly this sequence. It does not require any fixed arithmetic relation
between \(n\) and \(T\) besides \(T\le\sqrt r\). At \(T=\sqrt r\) every
site found is within \((A_w+\sqrt2)\sqrt r\) of the prescribed center,
including when \(w=0,-1\). A square with \(k\) edges to a side has
diameter \(\sqrt2 k\) and \((k+1)^2\) sites. The proposed \(m_w(n)\) is
a valid lower bound. Any fixed window constant imposes the upper bound
\(2C_w\sqrt r\) in (c). Theorem 2 also supplies a window-free upper
bound for occupied squares.

**Disproof and normalization.** For \(w=1\) let \(g\) be the gap from
\(1/\sqrt3\) to the other roots. It is positive because the possible
inverse squares in any bounded disk form a finite set, and the only
accumulation point of \(\mathcal Z\) is zero. Choose \(T\ge T_1\) fixed
with \(A_1/T<g/2\) and \(c_1T\ge M\). The center divided by \(r\) is now
\(1/\sqrt3-A_1/T\) and the coordinate-square radius after scaling is
\(T/r\). Thus all sites are at least \(A_1/(2T)\) away from every root
and have modulus below \(3/4\) for large \(n\). This disproves the
asserted convergence even for the *minimum* distance, at every fixed
\(M>0\). The calculation uses \(\Delta(u/4)=1\) for the polynomial as in
(a). For the alternative reading \(\Delta u=1\) of the interpolant, I
checked \(\Delta\binom{y-y_0}{2}=1\) and its vanishing at \(y=y_0\). The
row counterexample in the paper is therefore valid too. It does not
impose a condition on actual neighboring values outside the row. For
that additional test, another text, not part of this one, Theorem A,
gives north segments tending after rescaling to a root of
\(\xi^{-2}=3+i\). Here \(|\xi|=10^{-1/4}<3/4\) and
\(\operatorname{dist}(\xi,\mathcal Z)>0\).

**Scope of the corrections.** Theorem 2 assumes only color and
occupancy. Theorems 3 and 14 concern sets carrying the integer formula
(1), precisely the phases in (a). On thin sets this formula is a
substantive hypothesis since values there need not determine an
integer-valued polynomial on the whole lattice. Neither theorem about
growing connected sets is used to refute (b). Theorem 1 uses Sections
1–8, and its use of the aggregate beyond the local identities is
through Lemma 7. Sections 9–10 prove the upper bound, including the
boundary. Sections 11–12 use the earlier estimates independently of
Section 9.

# Lattice estimates and the global comparison

**Kernel.** I checked the two-dimensional formulas in the book draft,
Vol. I, Lemma 3.8 and Theorem 3.9, and in Levine and Peres,
[arXiv:0704.0688v5](https://arxiv.org/abs/0704.0688v5), Section 2, (1)
and (4). Multiplying their \(g\) by \(-1/4\) gives \(\Delta
K_0=\delta_0\) and log coefficient \(1/(2\pi)\). In particular
\(n\gamma=r^2/2\). No differentiability of the \(O(|x|^{-2})\) remainder
is assumed.

**Lemma 4.** I checked the cited estimates at their uses. Here Disk is
the second source, Radial the first source, Phases an unposted note,
Book an unpublished book and Stacks the paper of Friedrich and Levine.
The test at lines 179–188 of Disk needs a zero-divergence field
\(E=b-Df\) and a cutoff with values in \([0,1]\). The bound on the
commutator \(D(\chi^2 f)-\chi_e^2 Df\) uses only \(|f|\le CR\) and
\(|D\chi|\lesssim 1/R\), where \(\chi_e\) is the larger endpoint value.
Thus the trace-one special case there covers the displayed equation of
Lemma 4, irrespective of the origin of \(f\). The bound for \(E\) also
bounds \(Df=b-E\).

The full-plane kernel in Radial, (9), has the same normalization. In its
dyadic proof an order-\(j\) difference multiplies the integrand near
zero by \(O(|\xi|^j)\). The two-dimensional volume factor cancels the
quadratic denominator. Summing the resulting
\(\lambda^j(1+\lambda|x|)^{-N}\) over dyadic sizes requires \(N>j>0\),
available for all four orders. For harmonic \(v\) the mean absolute
value estimate in its appendix applies on an interior disk of comparable
radius and is at most \(C\|v\|_2/R\). The first-difference estimate of
Book has factor \(4d/R\) times boundary oscillation. Here \(d=2\), all
lattice boundaries lie in the harmonic square and nested radii separated
by a fixed fraction leave room for each of the four finite differences.
Bounded radii use the trivial estimate.

For \(\Delta p=\operatorname{div}b_{\rm cut}\) the discrete convolution
involves a first difference per edge. An annulus of unit width at radius
\(s\) has \(O(s)\) sites. Thus the potential costs \(O(R)\), its
increments over distance \(d\) cost \(O(d)+O(d\sum_{4d<s<O(R)}1/s)\),
and after removing an affine part on a \(t\)-box the far terms cost
\(O(t^2\sum_{s\ge8t}s^{-2})=O(t)\). The harmonic part has gradient norm
\(O(R)\) under either hypothesis by the interior energy bound. Its
second derivatives cost \(O(1/R)\) there. This checks both the
small-scale affine estimate and the logarithmic first-difference
estimate.

**Lemma 7.** I checked lines 218–307 of Disk independently. There
\(G_y\), denoted by \(\mathcal K_y\) in this check, subtracts the
bilinear interpolation in the image pole from the direct kernel and adds
the logarithmic normalization. Its reflected pole has radius \(a^2/|y|>
a+4\), so all interpolation corners stay outside the disk. The sign of
\(\mathcal K_y-\mathcal K_{y+e_i}\) corresponds to a positive source at
the tail and a negative one at the head, exactly the outgoing
divergence. The check on the image distances is \[|x-y^*|^2-|x-y|^2
 = (a^2-|y|^2)\left(\frac{a^2+|y|^2-2x\cdot y}{|y|^2}\right)\ge0 ,\]
with the same check after interchange. Also \(|y||x-y^*|=|x||x^*-y|\).
Interpolating the logarithm cancels the linear term. Differencing the
logarithm in the pole therefore leaves the two gradients in (14) with
errors summable to \(O(\log r)\). At the pole use bounded lattice
increments and image distance at least four. At zero the formula uses
the limit, for which \(\mathcal K_0(x)=K_0(x)-\kappa-\gamma\log a\).

Writing \(L=\sqrt r\), the comparison radius \(a=r+\sqrt L\) puts the
rim at quadratic height \((1/2+o(1))L\) with error
\(O(\sqrt L\log r)=o(L)\). The same error at the true circle gives only
\(o(L)\) there. In the interior the possible negative part is bounded by
\(O(L)\) by completing the square in \(c d^2-C(1+|d|+\sqrt L)\log r\).
The sign of \(\Delta(U-S_r-p)=\mathbf 1_A-1\) gives the lower bound on
\(U\). For the upper bound a maximum is attained at a zero of \(U\) or
the rim by harmonicity on fired interior sites. At a fired non-source
site the incoming counts total \(u+1\). If all neighbors had counts at
most \(u\), the common stack order would bound the sum by exactly \(u\).
A strictly increasing path therefore reaches the source. Its first
crossing of radius \(r\) excludes a fired maximizer on the rim even if
the path has left the comparison disk in the meantime. This proves (16),
hence positivity for depths at least \(L\).

The disk of use of the local estimates is large enough. In the
coordinate square of radius \(20L\) at depth \(40L\) the minimum depth
exceeds \(11L\). The image stays at least \(L\) from every pole there.
Summing its kernel second derivatives gives \(O(1/L)\), and the second
derivative of inversion adds \(O_\alpha((\log r)/r)\). After the affine
approximation at scale \(L\), Lemma 4 first reduces the error on a
\(2t\)-box to \(O(t)\) and then bounds its gradient on the \(t\)-box.
The bounded difference \(S_r-P_r\) and its unit increments are harmless
away from zero.

# From legal rotors to ordered contours

**Tree signs.** Last departures are acyclic since arrival at an already
fired vertex forces a later departure. A last arrival at a previously
vacant site also forces a later departure if that site is fired in the
final aggregate. The ring completion therefore connects all vertices to
its one sink. It has no duplicated unoriented edge. A separated dual
component of the complement would have a nonempty even-degree primal
boundary in the tree, impossible. With \(V,E,F\) denoting the vertex,
edge and face counts including the outer face, the complement has
\(E-V+1=F-1\) edges and is a dual tree.

I checked circulation by starting at the southwest corner and traversing
counterclockwise. The four contributions of the counts in traversal
order are
\[1-\mathbf 1_N,\quad -\mathbf 1_W,\quad -\mathbf 1_S,\quad -\mathbf 1_E .\]
Thus the counterclockwise sum of \(J\) is \(1-k\). Adding a gradient has
no effect. Of the edges of \(\eta\) on a face, \(k\) are clockwise
selected tree edges and one further clockwise edge points with that face
on its right. The latter is precisely the dual parent edge. Their signed
half-sum is \((4-2(k+1))/2=1-k\). At a vertex with \(m\ge1\) outgoing
orientations the divergence is \(m-2\ge-1\). This gives \(\Delta H=k-1\)
and \(\Delta G=\operatorname{div}\eta\) with both lower bounds of the
right sign. For the stream function an east edge gives \(H_y=j_x\) and a
north edge gives \(H_x=-j_y\). Consequently \(P-R=-\eta_y\) and
\(Q-S=\eta_x\) at the crossing midpoints. The same half-distance and
lower bound on the first Laplacian hold for \((G,-H)\) with entries
\((-S,R,-Q,P)\).

**Lemmas 5–6.** For a north step
\(S_{\rm end}-S_{\rm start}=R_W-R_E\ge0\) since \(P_W-P_E\ge1\). Also
\(Q_{\rm end}-Q_{\rm start}=P_W-P_E+\Delta H\ge0\). For a south step
only monotonicity of \(S\) is needed. East and west steps both give a
positive jump of \(Q\) since the high side is on the left. When \(S\)
stays fixed these jumps must go from \(s-1/2\) to \(s+1/2\). There must
be a decrease between two such jumps. Vertical runs cannot reverse,
leaving only south steps between them. This also excludes a closed
contour, even with a fourfold meeting. No assumption about general
position of the level sets is needed.

For a constant portion, vertical steps force both \(R\) values equal to
the threshold \(p\) and \(P\) values equal to \(p\pm1/2\). On a
horizontal step the unit jump of \(Q\) also forces this last pair.
Averaging on the two crossing edges at each contour vertex gives (12).
The linear matrix
\(\left(\begin{smallmatrix}p&s\\-s&p\end{smallmatrix}\right)\) has
smallest singular value \(\sqrt{p^2+s^2}\). After splitting off the
initial and final vertical runs, the sum of errors between any pair of
vertices is bounded by half their vertical separation. In particular a
piece of diameter \(d\) satisfies the claimed exponential bound by the
logarithmic modulus of the two functions. The key summation is over
distinct \(s\) spaced at least one, so \(\sum_s e^{-c|s|}\) is bounded
independently of \(L\). The \(O(\log L)\) steps with a change of \(S\)
have negligible total length compared with the distance to the rim. The
energy bound provides a starting value of bounded size on the connected
inner lattice. This proves the asserted gradient bound, including when a
whole inner region has no level contours.

# The displacement, finite contour count and solid square

**Choice of constants.** Writing \(z/r=\zeta(1-A_0/(T|\zeta|))\) gives
the linear coefficient \(2A_0\zeta^{-2}/|\zeta|\) for the inverse square
as a function of \(1/T\). The factor \(1/2\) in \(M\) cancels the two.
The mixed entry of \(B\) is \(-2bA_0/|\zeta|\). For an integer affine
correction one rounds the slopes and the value at a nearby lattice
point, avoiding any cost of order \(r\) in the intercept. The remaining
errors \(O_w(T^3/r)\), \(O_w(A_0^2)\) and \(O_w(T)\) total \(O_w(T)\)
with constant independent of \(A_0\) once \(T\) is sufficiently large.
The modulus-one case has depth at least \(A_0\sqrt r\).

At scale \(l=T/(100\lambda)\) the linearization cost on a \(10l\)-box is
\(O(l)\). The slope of the residual costs \(O_w(\log(2\lambda))\) by the
nested estimates at doubling scales. Subtracting \(m\cdot x\) from \(f\)
adds \(m\) to \(j\), subtracts \(m\cdot x\) from \(G\), and subtracts
\((J_0m)\cdot x\) from \(H\) since \((-j_y,j_x)=-J_0j\). Thus Lemma 6
applies with an energy constant independent of \(A_0\). The
\(O_w(\log(2\lambda))\) error in (19) grows more slowly than both
\(\lambda\) and \(|d+e|\). In particular \(1+2a-2b\) is an odd integer.
The order of choices in (20) is therefore consistent.

**Lemma 9.** The two rows of each leading matrix are perpendicular and
of length \(\lambda\). At the center square \(|X|\le\sqrt2/10\) and the
relevant thresholds have \(|p|<\lambda/5\). The strip \(|v\cdot X|<1/4\)
has only two boundary arcs on the adjusted unit square. Chords in the
perpendicular direction meet the two sides of the strip region at values
of \(v'\cdot X\) of opposite signs and absolute value greater than
\(3/4\). The \(O(1/T)\) rounding and the errors in (20) leave the
\(\lambda/2\) and \(\lambda/4\) inequalities strict.

The boundary lines run through centers of \(P\) cells. Every crossing
switches the side of the threshold along the boundary. An entrance and
an exit correspond to opposite switches, including across a corner. By
monotonicity of \(S\) a path reaching the center cannot return to the
same arc and a path joining the arcs cannot go backwards. The entrance
count minus exit count at the negative arc is at most one. Each
arc-to-itself path contributes zero to that count and each connecting
path contributes one. This justifies the contour count without assuming
that paths through a meeting are uniquely paired. The uniform bound on
\(S\) gives only boundedly many changes per path. The middle of each
fixed portion has at most one more horizontal step than south steps on
every subpath, exactly the graph inequality needed after rescaling.

**Lemma 10.** Constancy of the two horizontal differences makes the
other two differences depend on height alone. Each change uses a
horizontal length of order \(T\) in the contour bound. A fixed smaller
square thus loses only boundedly many rows at interfaces and boundedly
many columns to offsets. In bands, \(j\) and \(\eta\) are constant. On
an \(NE\) band the single clockwise arrow gives
\(\mathbf 1_N(x,y)+\mathbf 1_E(x,y+1)=1\). This propagates one code per
column. The \(SW\) case is the half turn, and \(NW,SE\) have one code
per row.

I independently computed \(b\) on an edge with constant endpoint code.
The four vectors in order \(N,E,S,W\) are
\((-1,1)/2,(1,1)/2,(1,-1)/2,(-1,-1)/2\). On a coordinate segment,
altering the head code to the tail code in the formula for \(b\) changes
the sum only by a telescoping difference. For \(Dg=b-\eta\) the result
is as follows. \[\begin{array}{c|c|c}
 \text{orientations}&\text{horizontal increment up to }O(1)&
 \text{vertical increment inside the band}\\ \hline
 NE&-\#N&0\\
 SW&\#S&0\\
 NW,\ SE&0&\text{independent of column}
\end{array}\] The vertical comparison between any pair of rows has only
\(O(1)\) unaccounted-for terms, even if some bands have width \(o(T)\).
Different sums of the orientations in two bands of positive limiting
width would force a bounded exceptional count over a common interval of
order \(T\). This yields a solid constant-color rectangle by splitting
at those columns. The edge formula for \(j\) then gives constant integer
differences of \(\lfloor u/4\rfloor-V\) on this rectangle. So the
contradiction really concerns the specified phase, including its
integral affine part. A single band in isolation would not suffice.

If the orientation sums agree, the identity
\(\eta_x+\eta_y=H_y+G_y+G_x-H_x\) forces the same vertical slope of
\(H+G\) in all positive-width limiting bands. The small bands disappear
since the slopes are uniformly bounded. The rotated proof is valid
because the four displayed code vectors rotate with their arrows and
\(Dg\) is a vector of scalar differences. This proves the local affinity
claim in both directions.

**Limit in Section 8.** The contour pieces have uniformly bounded length
in scaled coordinates. After parametrizing at constant speed and taking
subsequences, the pairwise inequalities hold on each limiting image with
additive error zero. This gives a graph, including the case of a point.
Missing both horizontal families on a compact square implies constant
horizontal differences inside a slightly smaller square for large
indices. It suffices to miss either the two horizontal families or the
two vertical ones to apply Lemma 10. Each pair of opposite graph types
intersects in a subset of one diagonal since all pairwise coordinate
distances must agree. A continuous function locally affine off finitely
many diagonals is affine on each rectangle of the resulting diagonal
grid. The four-corner identity follows by summing, with no
differentiability on the lines required.

The coefficient matrix of the comparison for \(H_0+G_0\) is
\(\left(\begin{smallmatrix}d+e&e-d\\ e-d&-d-e\end{smallmatrix}\right)\).
At the four test points the sum of absolute errors is at most \(8Eh\).
For \(h=1/20\) this is strictly below \(2|d+e|h^2\) by (20). This
completes my check of the existence argument.

# Uniform location including the rim and the source

**Lemmas 11–13.** I checked the edge argument using Disk, whose shape
statement is for a point source, initial north rotors and advancement
before motion in the order east, south, west, north. Its \(u\) counts
individual moves and its \(U\) is our \(U\). All estimates used here are
independent of the choice of normal. The only estimates needed for
Theorem 1 stop at the initial disk comparison. For Theorem 2 I checked
the stronger boundary inputs as follows.

1.  The flat lemma of Disk uses a real-valued height coordinate, so
    there is no density assumption on its spectrum. The monotone
    iteration stabilizes pointwise at each of the finitely many
    neighbors needed to test its equation. If a positive site sends its
    last chip to another positive site below the cutoff, that chip is
    required for the final value at the head. Thus last-increase times
    exclude cycles. In the ramp identity the two even triangular kernels
    have masses \(\nu_1^2,\nu_2^2\) summing to one. With \(H=3L_0\) the
    upper and lower barriers at \(d\pm O(1)\) are in their stated
    domains whenever \(d<L_0\), for \(L_0=\lfloor\sqrt r\rfloor\) large.
    At a bounded depth or outside, nonnegativity suffices for the lower
    estimate.

2.  In Section 2 the integer test follows from the two trees on each
    square, with bounded discrepancy potential on its ring. Each edge is
    charged for only boundedly many ring sizes, so the loss divided by
    the total weight is \(O(1/L_0)\). I checked the perpendicular
    residual identity \(MJ+JM=J\) for symmetric trace-one \(M\) and the
    positive quarter turn \(J\). For \(m=0\) the residuals are \(-Mv\)
    and \(JMv\). The sign of the averaging kernel shift disappears on
    using both signs of \(v\). In the range \(50L_0\le h\le r/4\) the
    necessary \(15L_0\) disk is fired, excludes zero and has a Taylor
    error \(O(L_0^3/r)\).

3.  In Section 4 the magnitude of the negative tangential eigenvalue is
    comparable to \(h/r\), so there is no division by zero. The shortest
    nonzero image vector has size \(O(\sqrt{h/r})\) and at least
    \(c(h/r)|v|\). This gives the two summable terms \(\sqrt{h/r}\) and
    \(L_0/h\). For \(d(x)\le K L\) inside the circle the kernel
    difference has bound \(C_K L_0/(L_0+|x-z|)^2\). Its sum on a single
    unit strip of depth \(m\) is at most \(C_K L_0/(L_0+|m|)\). For
    \(m>50L_0\) multiplying by those two terms and summing costs
    \(O_K(L_0)\), and the remaining \(O(L_0)\) strips cost the same by
    boundedness. This checks the extension beyond the displayed constant
    \(50\). In particular for \(d\ge L_0\) the error is \(O_K(d)\).

4.  In Section 5 the shifted upper barrier bounds the entire half-plane
    beyond its test layer, by finiteness of the positive excess. In the
    vacancy estimate the point \(z\) near \(x+2h\nu\) has height
    \(-h+O(1)\), so \(W(z)=0\) and the vacancies in its convolution are
    at distance at least \(h\) for large \(h\). Also
    \(B(x,h)\subset B(z,15h/4)\), in the range of the lower bound on
    \(q_{5h}\). Thus the term from vacancies is controlled by their
    number in \(B(x,8h)\), with no singular factor. Along a
    lower-comparison failure the test disks are in \(B(r\nu,20L_0)\) and
    the selected disjoint disks have sum of radii at least \(cL_0\). The
    lower count \(c M L_0\) conflicts with the upper count \(C L_0\)
    when the shift \(M\) is large. I checked the order of constants. The
    upper shift and vacancy bound precede the lower shift, which is
    fixed before the population increases. These comparisons give both
    inequalities in (26) with the positive part and the upper shape
    inclusion needed below.

For (27), the site tested at outward distance \(l/2\) has norm at least
\(|z|+l/2-1\) and lies in the occupied disk. Thus \(d(z)\ge l/3\) once
\(l\) is large. The change from radial to linear depth on a disk of
radius \(s\) here is \(O(s^2/r)\), since \(|z|\asymp r\). In the shallow
case use \(s=l/4\), and in the deep case \(s=d(z)/2\). On the latter
disk \(d(x)\le 3d(z)/2\), so it suffices to use (26) with
\(K=2(C_3+1)\). Its minimum depth tends uniformly above the firing
threshold as \(l_0\) increases. The unit trace of the polynomial makes
the residual solve the bounded-divergence equation of Lemma 4. The added
affine term preserves its Hessian, giving (27).

**Theorem 2 away from zero.** On a monochromatic occupied disk away from
the source, \(\Delta U=1\) and all differences of positive order are
integral. In the boundary estimate the Hessian correction has cost
\(O(l^2/L)\) since \(|z|/r=1+O(1/L)\) and \(M(\nu)=\nu\nu^{\mathsf T}\)
on the circle. In the interior the Taylor cost is \(O(l^3/r)\). Both are
\(O(l)\). Harmonicity of the error then gives the \(O(1/l)\) matrix
estimate. Centered pure differences enforce trace one, and the mixed
forward difference equals the exact mixed coefficient on any quadratic.
The subbox by the farthest corner can be placed between \(t/100\) and
\(3t/100\) in both inward offsets, up to rounding. Since \(t\le3r\) this
stays in \(|z|\ge r/2\). The roots of modulus at least \(1/3\) are a
finite set. Thus the point selected by (28) cannot change between
adjacent sites for large \(t\). Comparing the subbox size with \(r/l\)
first gives \(t=O(\sqrt r)\) and then \(l\asymp t\), justifying use of
the same root on the whole square.

**Theorem 2 near zero.** Failure forces \(tR/r\to\infty\) since the
point zero is in the closure. Then \(\beta=o(t^2)\), \(R^2/r\to\infty\).
The estimate (30) costs an extra \(O(\beta)\), which cannot simply be
discarded. The difference \(U-S_r\) has no source term, so Lemma 4
applies even if the large box contains zero. The chosen small box stays
a fixed fraction of \(R\) away from it. The third- and fourth-difference
estimates follow by subtracting polynomials of degree two and three, on
which the discrete Laplacian is exactly the continuous one. If the
bounds tend to zero, integrality gives exact zero. Large-step
differences then vanish by the product of telescoping sums. A single
nonvanishing component of the \(k\)th derivative of \(\log|z|\) suffices
for (32), since the real and imaginary parts of \((k-1)!/z^k\) cannot
both be small. The stencil can be taken inside the smaller square and
the sign kept fixed since \(t\le2R\).

For \(R=O(r^{2/3})\) the fourth-order estimate vanishes and (32) yields
\(t^4\lesssim R^2+(R^4/r^2)t=O(R^2)\). This contradicts
\(tR/r\to\infty\). When \(R/r^{2/3}\to\infty\) the third-order estimate
vanishes and \(t^3\lesssim R+(R^3/r^2)t\lesssim Rt\). In the second
derivative estimate the last error \(r^2t/R^3\) is therefore
\(O(\beta/t)\). The inverse square has modulus comparable to \(\beta\),
so the *relative* error is \(O(1/t)\). Inverting on the branch near one
and using \(t/r=O(1/t)\) covers the entire square, contradicting (29).

# Connected sets and the curve of limiting positions

**Theorem 3.** On a segment of length comparable to \(r\) one can keep a
subsegment of positive limiting length away from zero. Rescaling the
matching one-variable quadratics and interpolating at three separated
sites would force \(P_1\) to be quadratic there. Its logarithmic
derivative rules that out. If the whole set had diameter comparable to
\(r\) then one projection would cover a macroscopic interval. Three
distinct, nonzero limiting projected values are available. A path to the
first bend starts with a straight segment, so the bends can be selected
at \(o(r)\) from these three sites. At a bend both signed unit
increments are known. The error in passing to derivatives is bounded by
a constant times \(1+\|M_w\|\) in addition to (34). For a symmetric
trace-one matrix the least singular value is at least \(\|M_w\|-1\).
Comparing two such bends thus forces a bounded sequence of integer
Hessians. The formula for the complex gradient uses
\[(\partial_x-i\partial_y)P_1(\xi)=\bar\xi/2-1/(2\xi).\] The homogeneous
part of \(Q_w\) contributes \(\bar\xi/2+(1+2w)\xi/2\). Their difference
can have at most two preimages of a value. This proves (33).

For two bends at distance \(d=o(r)\) around a nonzero nonresonant point
the same affine correction applies at both. The error \(O(\log(2d))\) is
valid even for \(d>\sqrt r\) since \(\log r\le2\log d\) there. For
unbounded \(d\) the \(\|M_w\|\) term is absorbed by the trace-zero
matrix on the left, proving bounded bend diameter by (36). With all
bends in a bounded square, each component outside it is a straight
segment or a singleton. A segment with more than one site cannot connect
to the square by a transverse step without an outside bend. For two long
segments leaving the same side the unknown quadratic equals the actual
odometer divided by four at all four corners of the narrow rectangle.
Telescoping errors along its two *short* ends gives \(O(s\log(2d))\).
The comparison on the long sides uses first differences at their ends.
Both entries of the Hessian difference applied to the long direction
would tend to zero. Conformality excludes this. One long segment per
side accounts for at most the two spans plus a bounded additive term.
This checks both growth criteria in Theorem 3.

**Necessity in Theorem 14.** Away from \(\mathcal Z\) and zero, the
bounded bend square forces a long straight segment. Its first and last
increments control the corresponding pure second derivative, even when
the other coefficients of the matching polynomial vary with \(n\).
Either diagonal entry of \(M(\xi)\) being integral is equivalent to
\(\Re(\xi^{-2})\) odd.

**Lemma 15.** The integer tilt in (38) removes both pure second
derivatives. The mixed remainder is \(-\beta i j\) with the sign from
(17). Since \(\Delta(i j)=0\) and \(DG=Df+\eta-b-c_*\), the energy and
bounded-divergence estimates for \(G+\beta i j\) hold on an interior
square. For dyadic averages, the increase of mean squared norms over a
generation is exactly the mean squared norm of the increments. At least
one long run has increase \(o(1)\). Markov’s inequality with factor
three on both quantities gives a block with bounded gradient energy per
site and small average change through the run. Its side is at least of
order \(2^{l/2}\) with the notation of that lemma. Each fixed finer
generation has finitely many descendants with equal weights, so each
average tends to the parent average in difference. After affine
subtraction the modulus of Lemma 4 allows a continuous limit.
Telescoping on each fixed interior dyadic square equates its two
opposite side integrals. Summing along a row of squares, dividing by
their side and shrinking the mesh forces equal point values along any
horizontal line by continuity. The vertical check is identical. This
gives the uniform \(o(s)\) in (40), without assuming convergence of the
full gradients.

On the dual lattice \([R_*]\) and \([S_*]\) integrate separately. The
edge inequality \(Z_eY_e\ge0\) follows directly from the two possible
half offsets, including at ties. In the pairing, the coefficient of a
primal vertex value of \(G-G_*\) is
\[(\chi Z)_y(\text{east})-(\chi Z)_y(\text{west})
 -(\chi Z)_x(\text{north})+(\chi Z)_x(\text{south}) .\] Here the
subscripts are dual-edge directions. The unweighted expression is zero.
Thus the cutoff costs \(O(1/s)\) times the \(\ell^1\) norm of the
gradient times the \(o(s)\) sup norm, giving \(o(s^2)\). Off the
\(\varepsilon\) neighborhoods of half-integers every wrong integer costs
at least \(\varepsilon\). Irrationality bounds the exceptional density
by \(O(1/K)\) for a suitably small fixed \(\varepsilon\) for each \(K\).
The order of limits is first the side, then \(K\). A density tending to
zero guarantees empty squares of all fixed sizes with a one-site margin
by disjoint subdivision. Starting with any subsequence excludes a
bounded largest exact square on any subsequence.

**Lemma 16 and sufficiency.** For each of four tail codes the signed
values of \(4b\) on the last arrow are \(2,3,1\) for straight, right and
left continuation. Last arrows cannot reverse. In the chord array, every
unit square of indices uses two nonadjacent edges of the path. Their
difference parallelogram excludes zero, including the parallel case, so
the four principal angles sum to zero. The two-step detour at each
diagonal index uses the sum of the incident direction vectors and gives
the ordinary turning angle. The outer two sides cost at most a constant
times the sum of reciprocal distances from the two endpoints. Spacing on
the lattice bounds this by \(O(\sqrt m)\). This controls signed turning
even if there are many individual turns.

In the comparison with \(F\) I obtain \(E_x=[S_*]-S_*\),
\(E_y=R_*-[R_*]\). Adding \(\mathbf 1_{\{c=3\}}\) to \(q\) cancels the
head term in the horizontal difference. The north difference uses the
south prefix at the head. Thus rows near \(E_x=-1/2\) supply the lower
bound and those near \(1/2\) the upper bound, with the analogous
one-sided bounds from columns. Bounded differences cover the cost to
move both endpoints, giving oscillation \(o(s)\) uniformly in the
offsets. The path to the rim has length at least \(s/3\), so this and
\(O(\sqrt m)\) are both \(o(m)\). The nonnegative deficits must allow
runs of every prescribed length. For fixed run length \(l\) the extreme
rows and columns have spacing greater than \(l\), by the irrational
separation bound. A second turn is impossible. A straight run has
constant code on its tails and constant current in the direction of the
segment, which fixes the integer affine part on that line. Density and
increasing cutoffs give every limit in \(\mathcal C\) for all
sufficiently large particle numbers. The quantitative \(O_\xi(\sqrt r)\)
displacement in this construction was used only for each fixed
irrational \(\beta\).

**Conclusion.** I find the argument proves (a) and (c), disproves (b),
and establishes the corrected statements in Theorems 2, 3 and 14. The
constants in the existence statement are nonexplicit. The proof gives no
numerical threshold for the onset of the asymptotic estimates.

# Separate checks on finite aggregates

**Exact certificate.** For each candidate array I checked nonnegative
integer counts of finite support, final mass zero or one everywhere by
the exact prefix formula, mass one on the support of positive firings
and absence of directed cycles on that support. This is Stacks, Section
3, Theorem 1, p. 7, with both orientations of each lattice bond and
\(\sigma_0=n\delta_0\). The graph is strongly connected, each edge
occurs infinitely often and unvisited sites are assigned count zero. A
decreasing rank on positive sites suffices for the top-arrow hypothesis.
All hypotheses concern the candidate array alone. The mass test includes
the first exterior layer, since no step can jump over it. The actual
sequential walks are a complete legal sequence by the first-chip rule.
Therefore the certificate identifies their odometer, irrespective of the
starting guess.

**Implementation.** A program repairs an initial guess and verifies the
result by summing outgoing counts and removing vertices in indegree
order. It also compares with sequential walks on the small cases. A
separate pass in a second program reads the saved arrays, computes
incoming counts at each destination and checks for cycles by depth-first
traversal. The latter verified all 16 saved arrays through
\(n=64{,}000{,}000\). For that sample I obtain \(63{,}982{,}730\) fired
sites and \(u(0)=388{,}359{,}209\). A fresh reverse search in a third
program assigned decreasing ranks to all last arrows on the fired
support, with maximum rank \(78{,}422\) in that sample. At \(n=19\) an
inserted two-cycle preserved all balances and failed the rank test. For
this check and an independent legal replay through \(n=200{,}000\), see
a further note, Section 2.

**Signs, contours and paths.** A fourth program reconstructs both trees,
checks the two heights in doubled units, recovers the known \(64\)-site
example at \(n=200{,}000\), and tests the contour inequalities in both
orders and four rotations. There were \(392{,}728\) faces and
\(1{,}527{,}502\) directed contour steps across the sampled boxes. In a
fifth program I also checked all 64 directed triples of a tail code,
head code and step direction, all four band orientations, \(450\) simple
last-arrow paths with \(77{,}569\) steps, and \(3{,}918{,}360\)
comparisons in the rounding inequality. The last test uses rational
slopes including exact half ties, for which the pointwise inequality and
the summation by parts still hold. The density argument in the proof
uses irrational slopes.

**Two examples at 64 million particles.** \[The two pictures are left
out.\]

On the left the exact domain is
\(2524\le x\le2542,\ -1594\le y\le-1576\). I checked at all \(361\)
sites that \[u=4\left(\binom x2-xy-5741x+3549y+14{,}285{,}966\right).\]
On the right the exact domain is \(3223\le x\le3292,\ y=-1535\). At all
\(70\) sites I checked
\[u=4\left(\binom x2-4187x+8{,}784{,}564\right)+1 .\] The polynomial on
this line has many extensions. The one displayed has the form (1) with
\(w=0\). The point \(\xi\) on the right satisfies the odd-real-part
condition and is outside \(\mathcal Z\). The images illustrate the
distinction between the hypotheses in Theorems 2 and 14. No power law or
asymptotic location was inferred from these data.

## C. Separate referee (GPT Astra at high effort, according to the name of its report file): second and third sources

This is the part of one report which concerns the two sources.

The following rows use the first derivation notes below. P is the third source and Disk is the second source. I reused my own derivations in the three further sets of notes below (06 estimates, 06 existence, 06 edge) where identified. I checked the present P hypotheses and the changed proofs separately. The current P 11–13 use Disk. Their numbering differs from the older edge file. The potential-kernel statement below is the external input used in these calculations. Other referenced elementary estimates, tree facts, rotation and winding arguments are derived directly.

| Source and lines | Step | Dependencies | Method and evidence |
|---|---|---|---|
| kernel 58–67,545–567,775–799 | Book ch. 3, (3.1), (3.12), Thm 3.9 (3.17) | square lattice d=2, sum Laplacian, negative Green sign | cited result with hypotheses checked · bulk A |
| P 162–207 | Lemma 4(i), harmonic estimates | kernel, cutoff | re-derived in full in writing · 06 estimates |
| P 208–232 | Lemma 4(ii),(iii), modulus and affine fit | harmonic and particular solutions | re-derived in full in writing · 06 estimates |
| P 233–262, Disk 53–60,119–129 | prefix and current balance | all north, fired set | re-derived in full in writing · 06 estimates |
| P 263–306 | tree orientations, exit and two heights | ring tree and curl | re-derived in full in writing · 06 estimates, exact A |
| P 307–354 | Lemma 5 and step means | commutation, lower Laplacian | re-derived in full in writing · exact B |
| P 394–438 | Lemma 6, bounded gradients | energy, distinct levels, diameter sum | re-derived in full in writing · 06 estimates |
| Disk 143–169 | ring potential on rectangles | tree, corner count | re-derived in full in writing · bulk A |
| Disk 170–177 | integer inequality | integral flow, nested cuts | re-derived in full in writing · bulk A |
| Disk 133–142,179–216 | translation lemma | energy, divergence, quarter turn | re-derived in full in writing · bulk A |
| Disk 218–237 | comparison profile | kernel and radial lower bound | re-derived in full in writing · bulk B |
| Disk 238–283 | image representation | bilinear cancellation and distance identity | re-derived in full in writing · bulk B, 06 existence |
| Disk 284–307 | initial comparison and firing | path to source | re-derived in full in writing · bulk B |
| P 440–526 | Lemma 7, intermediate fit and matching Hessian | Disk §3, P 4 | re-derived in full in writing · bulk B |
| Disk 310–349 | smoothed potential and quadratic | inversion derivatives | re-derived in full in writing · bulk B |
| Disk 350–369 | short tangent shift | determinant area, translation lemma | re-derived in full in writing · bulk B |
| Disk 370–397 | depth sum including arbitrary fixed K | strip count | re-derived in full in writing · bulk B |
| Disk 61–68 | excess comparison | acyclicity | re-derived in full in writing · bulk B |
| Disk 69–94 | flat lemma, iteration | monotonicity, last increase | re-derived in full in writing · bulk B |
| Disk 95–115 | flat size | ramp, unit probability kernel | re-derived in full in writing · bulk B |
| Disk 400–421 | outer comparison | flat lemma, boundary estimate | re-derived in full in writing · bulk B |
| Disk 422–453 | vacancy equation and cutoff kernel | bounded strip, positive part | re-derived in full in writing · bulk B |
| Disk 454–476 | total and local deficit estimates | shifted mean value comparison | re-derived in full in writing · bulk B |
| Disk 477–498 | inner inclusion and Disk theorem | path, disjoint balls | re-derived in full in writing · bulk B |
| P 838–850 | Lemma 11 | Disk theorem and exterior estimate | re-derived in full in writing · bulk B |
| P 851–879 | Lemma 12 | both flat profiles and fixed-K depth extension | re-derived in full in writing · bulk B |
| P 880–906 | Lemma 13 | plane depth and affine correction | re-derived in full in writing · bulk C |
| P 907–948 | Theorem 2 outer-square part | harmonic error and finite choices | re-derived in full in writing · bulk C, 06 edge |

### Derivation notes (19, sections A, B and the first paragraph of C)

#### A. Common lattice estimates

I reapplied my 06 derivations to the present P, lines 162–438. Though some proofs in P are now citations, the arguments there in my 06 file go through with precisely the current hypotheses. For the kernel I checked the sum Laplacian, $K_0(0)=0,\Delta K_0=\delta_0$, and $K_0=\log|x|/(2\pi)+\kappa+O(|x|^{-2})$ against the discrete potential theory chapter of the book, lines 58–67, 545–567, 775–799, in dimension two, with $K_0=-\mathrm{green}$. In particular P Lemma 4 gives the cutoff estimate, affine errors at inner radius t of order t, and logarithmic bounds on first differences, with constants unaffected by subtracting an affine function when using the adjusted size hypothesis. I checked P 233–305 by the prefix, tree and circulation calculations in 06. The directed paths exclude counterclockwise simple circuits along $\eta$ because the complementary dual cannot cross out. Winding of any directed walk closed in the box is therefore nonpositive by cutting at repeated vertices. For the local contour and energy implications P 307–438 see 06 Lemmas 5–6 and exact B.

For Disk, use the same ring construction for **each** test rectangle. On a step from x in direction d, $b=p_d(x)-p_{-d}(x+d)$ with $-4p_d$ the turns from d to the last arrow (substitute residues 0–3). This applies to virtual arrows on the ring too. Each corner contributes $1/4$ minus its clockwise indicator to the circulation. Thus $b-\eta=Dg$ with $g=O(1)$ on the rim after subtracting a constant, since on the added ring the two fields agree on straight runs and only four corners and the exit can interrupt these. For an integral divergence-free F, $\eta F+F^2/2\ge0$ on each component. Internal summation by parts costs only a rim sum of $O(|F|)$ and extra forward boundary tails cost $O(1+|F|^2)$. For square tents of radius a, sum over all nested square radii below a. Each edge pays this error boundedly often, giving $O(a^2)$ before normalization of order $a^3$, by the local energy bound. This verifies Disk 143–177, also for bounded F on just one rectangle with error of perimeter order.

Use $E=b-Df$ with $f=U-\mathcal Q$ or $E=j,g$ as in current, in the latter case replacing b by $\eta$ and f by g. Both use $\operatorname{div}E=0$ and energy $O(a^2)$ by cutoff, after any needed local affine adjustment. For Hessian M take $\delta=m-Mv,F=(\tau_v-1)E+\delta$. This is integral by the J formula. Writing $\beta=E+Df$ gives
$$
\beta F+|F|^2/2=\delta\beta+|\delta|^2/2+
(\tau_v-1)(|E|^2/2+E\cdot(Df+\delta))+\tau_v E\cdot D(f-\tau_v f).
$$
Products are scalar. The penultimate term costs $O(|v|/a)$ by the $O(a^{-3})$ tent difference and energy. The last has the same cost by divergence, Cauchy–Schwarz and telescoping $O(|v|)$ steps in the enlarged box. The cut bound above costs $O(1/a)$ or zero for $\eta$. Use both signs, then $(Iv,Iv-Im)$ with I a quarter turn, since $MI+IM=I$ gives $-I\delta$. This yields the smoothed bound $O(|\delta|+|v|/(a|\delta|))$ for $0<|\delta|\le1,0<|v|\le a/10$. Boundedness suffices in Disk when the specified short tests exceed those ranges since the RHS there is bounded below then.

#### B. Disk and edge

P 440–526 uses Disk 218–307. I checked the comparison also in 06 existence. For $a=r+\sqrt{L_0},L_0=\sqrt r$, the interpolated poles of inverted source points of radius below $a-4$ lie outside. The log-distance identity follows by squaring, with both image distances at least the direct distance. Barycentric interpolation cancels the linear error. Each forward difference of the Green kernel in the pole therefore gives the difference of $k_1$ at the two evaluation points up to $O((1+R)^{-2})$, $R$ the direct distance, including bounded direct increments at the pole. Summing costs $O(\log r)$. This p has Laplacian $\operatorname{div}b$ in $B_{a-7}$, size $O(r)$ and $O((1+a-|x|)\log r)$ by inversion and the gradient sum. $S_r\ge c d^2-C$ by radial convexity and the minimum principle for $S_r-|x|^2/4$ at small radii. Thus $S_r+p\ge-O(L_0)$, of positive order $L_0$ on the outer seven layers and $o(L_0)$ at radius r. The difference $U-S_r-p$ is superharmonic, harmonic on fired sites. A fired outer maximizer has an increasing path to the source by prefix monotonicity and one net arrival, contradicting the comparison at the crossing of radius r. The minimum is controlled by nonnegativity on the rim. This proves the $O(L_0)$ error, firing at $d\ge L_0$ and exterior upper bound. Removing the near field ($O(L_0)$ direct sum) leaves Hessian $O(1/L_0)$, also at the inverted point by the derivative bounds and its distance from the poles. P 4 now gives P 7 and differentiating the log gives exactly the displayed Hessian.

Disk 310–397 replaces $k_1$ by $k_{L_0}$ and smooths the field by the tent. The cost is $O(L_0)$ by direct summation within $3L_0$ and $O(L_0^2/R^3)$ error beyond by symmetry. For depth $50L_0\le h\le r/4$ inversion has derivatives $O(1),O(1/r)$ on radius $15L_0$, the smoothed kernel sum has derivatives $O(\log r),O(1/L_0)$, and the profile third derivatives are $O(1/r)$. Thus the Taylor approximation required in A holds with trace one. For radial eigenvalues $1+\lambda,-\lambda,\lambda\asymp h/r$, disk packing for the shortest nonzero image gives $\lambda|v|\le |Mv|\lesssim\sqrt{\lambda}$. Use $m=0$ to bound the smoothed field by $C(\sqrt{h/r}+L_0/h)$, also valid trivially down to $L_0$ and up to r. A unit depth strip has $O(t)$ points per radius t by fixing the nondominant coordinate on each of four sectors. For a test point within $K L_0$ of the rim, inversion moves by $O_K(L_0)$, so the derivative kernel difference estimate summed on strip m costs $O_K(L_0/(L_0+|m|))$. The near strips cost $O_K(L_0)$ and the rest at most $C_K L_0\sum_{m\ge L_0}(\sqrt{m/r}+L_0/m)/m=O_K(L_0)$ up to r. Thus $U=d_+^2/2+O_K(L_0)$ here, for any fixed K.

For the last layers I checked Disk 53–115,400–498. Summing over a positive excess component forces all top exits to stay in it, impossible by acyclicity. The flat iteration preserves monotonicity in height and time, and $m_{\rm new}(t)\le(m(t+1)-1)_+$ below zero forces finite lower support. Last increase times strictly increase along positive final arrows below zero, since every final input is needed at a positive fixed point. The test by $(t-s)_+$ after shifting each incoming step produces the sum of two triangular kernels of total mass $\sum e_j^2=1$. Prefix rounding costs $O(1+(t-b)_+)$ because the nonzero interval has at most that length. The excess is one between b and zero, with only unit extra support below b, giving $(t-b)_+^2/2$ to this precision. At zero the convolution is at least $M/8$, so choose b far enough below zero and sandwich V by the two translates at distance one. The translated flat upper profile dominates on $L_0\le h\le L_0+1$ by the previous estimate. Comparison below gives outer inclusion and $W=h_+^2/2-U\ge-C(1+h_+)$. Rounding $L_0$ down is harmless throughout.

For $\mu=1_{\{h\ge1\}\setminus A}$, $\Delta W=\mu+\operatorname{div}b'$ with bounded field, since the remaining discrepancy is confined to a fixed strip and can be summed along a nondiminishing coordinate. Truncate $(S_R-C_0)_+/(\pi R^2)$ inside radius R to obtain $g_R$ zero on its last two layers, bounded below on $3R/4$ and bounded above outside $R/5$. Positive part preserves subharmonicity near the cutoff, giving $0\le q_R=\delta_0+\Delta g_R\le C/R^2$, mass one and lower bound $c/R^2$ on $3R/4$. Its generating function has gradient sum $O(R)$ by the kernel bound. Thus $q_R*W=W+g_R*\mu+O(R)$. Use $R=30L_0$ for $O(L_0)$ vacancies within $20L_0$. For $K+10\le h\le L_0$, tangent distance at most $L_0$, compare the nonnegative shift $W+Ch$ averaged at radius h with the average at $5h$ about the outward site near $x+2h\nu$, since the first support sits in the lower-bound region of the second. At the latter site W vanishes and $\mu$ is at least h away. This gives $W(x)\le C(h+\sum_{B(x,8h)}\mu)$. A lower profile at $h-M$ with large fixed M is dominated at depth $L_0$ on this segment. Violation on the axis forces an excess path to tangential distance $L_0$ with $h\ge M$ and $W\ge Mh/3$. Disjoint largest-first balls along the path have triples covering it, so $\sum h\gtrsim L_0$ by projection, contradicting the vacancy bound for large M. This proves the full inclusion and the trace $U=d_+^2/2+O_K(1+d_+)$ by choosing the site's normal. The trace is for $d\le KL_0$, using the mesoscopic bound when $d\ge L_0$.

#### C. Confinement

P 880–906 now follows by testing occupancy half a radius l outward to give $d\ge l/3$. If $d\le2l$, plane depth differs from d by $O(l^2/r)$ and the square error is $O(l)$. Otherwise apply the same comparison with radius $d/2$, error $O(d)$, and P 4 for the affine correction at radius $l/8$. P 907–948: on a monochromatic disk of radius l the equal prefixes give $\Delta U=1$ on inner stencils. Approximate near the outer shell by this plane square and in deeper bulk by P 7. Switching Hessian by $O(1/L_0)$ costs $O(l)$ for $l\le L_0$. The harmonic error then has second differences $O(1/l)$. At radii at least $r/2$ the resulting inverse squares for growing l lie in a finite separated set. Using the interior subsquare near a farthest corner for a square reaching $3r/4$ and $l=\min(\lfloor t/200\rfloor,L_0)$ gives $t/r\lesssim1/l$ as in the referee notes on the edge estimates, so $t=O(L_0)$. For a phase square the matrix is exactly $M_w$, so $|W|=O(1)$ and the distance bound is $O(L^2/t)$.

### Earlier derivation notes, used where identified (their line numbers are those of an earlier version of the third source)

**06 estimates**

### From last departures to uniform interior estimates

Lines in these files refer to the third source, except for identified sources.

#### Lines 39–66 / Model and interpolation
The prompt's clockwise advance from north gives exactly E,S,W,N with final code u modulo four. The unnormalized pure centered second difference of a binomial quadratic is one on its own axis. The mixed forward difference extracts the xy coefficient, and the constant and first axial differences at zero extract the other three. Thus integer-valued quadratic data on the entire lattice have integer coefficients in this basis and trace one fixes the displayed pair of pure coefficients. The phase condition itself implies constant residue on the patch, with Δ(u/4)=1 for the polynomial.
#### Lines 177–182,1571–1578 / Potential kernel / C
The supplied discrete-potential chapter, (3.1), (3.12), Lemma 3.8 and Theorem 3.9 (3.17), lines 58–67,545–567,775–799, uses precisely the nearest-neighbor sum Laplacian. In dimension two its a is zero at zero, Δa=δ₀, a=(log|x|)/(2π)+κ+O(|x|^(−2)). This applies on the whole square lattice before any truncation or shifts. Even just differencing the remainder termwise gives the stated first difference decay.
#### Lines 184–208 / Lemma 4(i), cutoff
On an edge take the larger cutoff χ_e. The coefficient error after extracting χ_e²Df from D(χ²f) is bounded by 2χ_e‖f‖∞·C/R=O(χ_e). Pair the equation by parts. The terms against b and Df except for the principal square are bounded by CΣ(χ_e|Df|+1). There are O(R²) edges, giving X²≤C(RX+R²) for X the weighted norm and hence (i).
#### Lines 209–223 / Harmonic estimates
Take a smooth radial cutoff equal to one inside R/4 and vanishing outside R/2. Multiplying the normalized kernel with its radius-R log and constant removed yields Laplacian δ plus an annular O(R^(−2)) error by the product rule, the first difference bound and bounded kernel there. Pair with v to get the central bound by R^(−1)‖v‖₂. Scaling (i) for harmonic v gives ‖Dv‖₂≤C‖v‖∞ on a smaller box. Apply the central bound to the harmonic first differences and iterate on finitely many nested boxes. Apply this away from zero to the kernel after subtracting its log at the center radius, with boxes of size comparable with that radius.
#### Lines 225–238 / Lemma 4(ii) and (iii)
Convolve the truncated divergence. A dyadic shell at radius s contributes O(s) to the potential by one difference. Thus (i) controls its interior energy. Subtraction leaves a harmonic function with gradient norm O(R) by either hypothesis and (i), so the central estimates on its differences give first and second differences O(1),O(1/R). For separation d the particular potential costs O(d) nearby and O(d) per dyadic shell beyond 4d by a second difference. For the affine error discard O(t) from the 8t neighborhood and telescope first-order expansions outside. Third differences bound the error by CΣ_(s≥8t) s t²/s³=O(t) on unit shells. Add the harmonic O(t²/R) term. Taking d=1 gives the logarithmic gradient. Fixed margins can be changed by nested radii and finite covers.
#### Lines 242–265 / Stack identities
An infinite walk in a finite occupied set visits some site infinitely often and by full turns visits every neighbor infinitely often, impossible by propagation. Last exits to other fired sites occur earlier than their last exits by the onward step or by settlement followed later by firing. This forbids fired cycles. Subtracting u/4 from each prefix costs less than one, so b is bounded. Net arrivals equal 1_A−nδ₀, giving ΔU−div b by cancellation of the constant. Thus j=J+DV is integer with divergence zero and Δf=div b on the stipulated square.
#### Lines 267–307 / Orientation and potentials
On a counterclockwise face the outgoing minus reverse incoming counts at SW,NW,NE,SE are respectively 1−1_N,−1_E,−1_S,−1_W. This gives 1−k. Complete the arrows with the ring cut at one vertex. All paths end there, giving a tree. A disconnected dual part away from the exterior would have even nonempty primal boundary in the tree, impossible. Euler's identity (delete cycle edges to reduce to a tree) gives F−1 complementary edges, so the dual is a tree. Each face has exactly one parent edge oriented clockwise around it in addition to k actual clockwise arrows. Thus η circulation is 1−k. Every vertex has an outgoing arrow so div η≥−1. Summing around generating unit circuits gives consistent H,G by divergence and equal curl. Outward face differences sum to minus circulation, yielding ΔH=k−1. ΔG=div η. These are bounded-field divergences and gradient energies follow from the j bound.
#### Lines 309–339 / Difference locations and symmetries
Crossing a north bond from left to right subtracts j_y and crossing an east bond upwards adds j_x. Thus (P,Q)=(−j_y,j_x), (R,S)=(η_y−j_y,j_x−η_x), proving both half relations. Interchange to (G,−H) gives (−S,R,−Q,P), preserving the half pairings and moving the lower Laplacian requirement to G. Rotation preserves each requirement in the new coordinates. At each threshold adjacent cell labels cannot tie the threshold. Pairing the fourfold case around the two high cells gives disjoint directed traversals after separation with no immediate reversals.
#### Lines 341–368,404–407 / Lemma 5, turn rule
On a north step, S increment is R_W−R_E by commutation and Q increment is P_W−P_E+ΔH. The gap ≥1 pays for both half-errors and for the lower Laplacian bound. A south step reverses the first difference with high side reversed. On horizontal steps Q increases by the high-low gap by commutation, hence S cannot decrease. At fixed S a horizontal step traverses the full unit gap of Q. Another requires an intervening decrease, so the nonreversing intervening vertical run must be southward. Applying cyclically precludes closure. Vertical constant-S steps have equal R on both sides, so the P levels there are p±1/2. Horizontal ones have gap one and the same two levels.
#### Lines 409–452 / Lemma 6, summing contour diameters
Lemma 4(ii) bounds individual differences by O(log L) and gives the stated modulus on the 3L box. A contour from the inner square must escape to 2L since closure is impossible. S changes O(log L) times and its successive constant values are distinct. Split each constant portion into its initial vertical, central and final vertical runs or pieces. Between two points in a piece, the increments of the two midpoint averages are the matrix with rows (p,s),(−s,p) applied to the displacement plus error at most half the vertical displacement. Indeed on horizontal steps average the two P's and negate the common S, and on vertical steps average the two Q's and take the common R. Vertical monotonicity controls accumulation. For a diameter pair this gives √(p²+s²)≤1/2+C log(20L/d). Summing the resulting diameters over distinct s bounds escape displacement by CL exp(−c|p|)+O(log L), so all crossed thresholds are bounded. One bounded P exists by energy, and following the midpoint lattice to each other site bounds P throughout. Rotate for Q and use the half bounds. Bounded L follows directly by energy.

**06 existence**

### Intermediate scales, forced contours and existence

#### Lines 455–522 / Lemma 7, disk kernel
Write a=r+√L. Since n/(2π)=r²/2 and Δ|x|²=4, S_r has the stated source and O(1) approximation away from the central fraction. For a pole y with radius ≤a−4 its inverse lies at radius ≥a+4, safely outside even after interpolation. Thus Δ in x of the image kernel is exactly δ_y inside. Differencing poles gives the desired divergence by incoming reindexing through a−7. Expanding squares gives |y|²|x−y*|²−a²|x−y|²=(a²−|x|²)(a²−|y|²) and the symmetric identity for x*. Each image distance is ≥|x−y|. Bilinear interpolation cancels first derivatives, so the error in the logarithmic ratio is O(|x−y|^(−2)), including the normalized case y=0. Differencing at distance ≥2 thus gives the two gradients with the indicated signs, replacing v/|v|² by v/(1+|v|²) at cost O(|v|^(−3)). At smaller distances direct kernel increments are bounded and the combined image and constant terms use |x*−y|≥4, with their limiting differences at zero. Summing the errors on unit shells gives O(log r).
#### Lines 524–556 / Comparison with the actual process
The smooth kernel sums give F=O(r), ∇F=O(log r) by direct shell counting, also outside the disk by separating points farther than 2a. The inversion distance for |x|≥a/2 is (a−|x|)(1+a/|x|)≤3(a−|x|), giving both p bounds. P_r has a double zero at r and radial second derivative 1/2+r²/(2s²). Below r/2 subtract |x|²/4 from S_r and apply the minimum principle with rim lower value (log(2)/2−1/4)r²+O(r)>0. Hence S_r+p≥cd²−C(1+|d|+√L)log r≥−CL. On the seven-unit outer rim d=−√L+O(1), S_r+p=L/2+o(L), and at the original circle within one step it is o(L). The difference U−S_r−p is superharmonic, giving the lower bound by its rim. Its maximum can be taken at an unfired or rim site by harmonicity at fired sites. A fired non-source has a strictly larger neighbor since otherwise prefix monotonicity bounds total incoming by u instead of the necessary u+1. Increasing paths reach zero even if initially moving outside B_a. Thus a fired rim maximum is impossible by comparing at the subsequent radius-r crossing. This yields the O(L) estimate, and for d≥L all errors are o(d²), forcing firing.
#### Lines 558–588 / Local affine remainder and Hessian
On the 20L box all sites are at depth ≥(40−20√2)L and away from the pole. In F the 100L neighborhood contributes O(L) and the remaining Hessian O(1/L) by summing inverse cubes. All inverse points stay at least L from the poles. The chain rule for inversion adds Oα(log r/r) to the Hessian estimate since its first two derivatives are Oα(1),Oα(1/r). Removing an affine term thus leaves Oα(L) in U−S_r. Apply Lemma 4(iii) first at 2t when small, otherwise retain this affine term. Its gradient estimate on the resulting error gives Oα(log(2t)). Replacing S_r by P_r costs bounded error even for lattice differences. Differentiating −r² log|x|/2 twice gives the traceless entries Re(ξ^(−2))/2,−Im(ξ^(−2))/2 and third derivatives Oα(1/r). A symmetric traceless matrix squares to the sum of the squared two components times identity, giving the norm formula.
#### Lines 591–624 / Displacement and integer tilt
At the displaced center the inverse square gains the factor 1+2A₀/(T|ζ|)+O_w(A₀²/T²). Thus the excess Hessian times T is B+O_w(A₀²/T). Its scale λ=A₀/|ζ|³ and d+e≠0 because 1+2a−2b is odd. With T≤√r and A₀>50 the center has depth ≥50√r and eventually radius ≥|ζ|r/2. Apply Lemma 7 at 10T, subtract the quadratic Q_w and round the two affine slopes and value at a nearby integer point. The integer affine fit costs O(T), the cubic ≤C_w T³/r≤C_w T and the Hessian error O_w(A₀²) is absorbed once T is sufficiently large. This gives the tilt uniformly in the order of choices used.
#### Lines 626–666 / Lemma 8, adjusted gradients
Subtracting the traceless quadratic from f leaves Δh=div b and size O_w(T). At l=T/(100λ) apply the affine estimate at 10l and its dyadic multiples up to a small fraction of T. Comparing two fits on the smaller box bounds successive slope changes by O_w(1) by taking axial chords, so the slope at 10l is O_w(log(2λ)). Linearizing the quadratic costs O(λl²/T)=O(l). Round the combined slope to an integer m. Lemma 4(i) applied to f−m·x minus a constant gives energy O_w(l²) for j+m on the 6l box. With fixed η the potentials change by −m·x and −(J₀m)·x respectively, preserving the contour hypotheses. Lemma 6 bounds the adjusted gradients by O_w(1). Undoing yields the stated bounds, absorbing the within-box slope variation. Since |d+e|/λ is fixed positive, the logarithmic error meets the smallness requirement simultaneously for both roots with a fixed large A₀.
#### Lines 668–727 / Lemma 9, limiting path count
In either order or rotation the first function has orthogonal gradient rows of norm λ in the approximation. S is within a half of Q. Thus any threshold reaching the central tenth has |p|≤√2λ/10+2E+O(λ/T)<λ/5. Boundary crossings on the adjusted outer square have projection on v below 1/4 in absolute value and opposite projection on v′ of magnitude >3/4 on two arcs by the inscribed disk. S is below −λ/2 on one and above λ/2 on the other, with magnitude below λ/4 at the center. Monotonicity forces center paths to connect the arcs in the same orientation. Boundary traversal through cell centers alternates threshold signs, hence crossings into and out of the square alternate on one arc. Same-arc pairs cancel and each connecting path contributes one excess, so at most one connects per level. Finitely many levels and finitely many S increases per path remain. On each constant piece peel off the two vertical ends. Remaining horizontal moves have at least one south move between them. This bounds total length by O(T) and horizontal displacement by vertical displacement plus one, also for each isolated changing step.
#### Lines 731–772 / Lemma 10, parallel stripes
Uniform gradient bounds give convergent normalized interpolants by extracting at a countable dense set and using the common Lipschitz bound. In a smaller square with both horizontal differences constant, commutation makes vertical differences functions of height. Each change gives a contour along a whole horizontal span of order T, so Lemma 9 bounds their number. Removing a bounded margin at each gives bands with fixed j and η. The arrows use only the two positive η directions. Since H has zero Laplacian there each face has one clockwise arrow. For NE the southwest north indicator plus the northwest east indicator is one, giving column constancy, also for SW by rotation. NW and SE give row constancy.
#### Lines 773–827 / Cross-band rigidity
Dg=b−η follows by subtraction. Along a segment head-to-tail replacement in the code part telescopes up to endpoints. Substitution of codes 0 through 3 gives the vectors (−1,1),(1,1),(1,−1),(−1,−1) divided by two. Thus horizontal g increments count negative north columns for NE and positive south columns for SW up to endpoint errors, and vanish exactly in either row-constant case. Across any two rows the increments differ by O(1), because vertical increments vanish in column-constant bands and are independent of column in row-constant bands, with only boundedly many remaining edges. Extract fixed discrete gradients and limiting band widths. If η_x+η_y differed between positive-width bands, some NE or SW band would have only O(1) counted columns by the common increment estimate. A gap of order T then gives a solid single-color rectangle of comparable height. There subtracting V from floor(u/4) gives integer differences fixed by j and the common prefix, hence an integer affine function. This contradicts absence of a macroscopic phase square.
#### Lines 829–839 / Affinity of the sum
Substituting the two definitions gives η_x+η_y=H_y+G_y+G_x−H_x. Thus all positive-width limiting bands have the same vertical increment of H+G, with horizontal increment already constant. The bounded number of other bands and margins total o(T) rows with bounded gradients. Telescoping on coordinate segments gives affinity on the smaller square and then throughout D. Under a quarter turn the B vectors rotate with the actual arrows, so the argument also applies with vertical differences constant.
#### Lines 843–891 / Theorem 1, compactness contradiction
Failure of a uniform positive side fraction gives T≥j with ratio below 1/j for one fixed sign along a subsequence. Parametrize the bounded list of contour pieces at scaled speed O(1), extracting as for the potentials. The displacement bound loses its additive 1/T and gives graphs of Lipschitz constant one over the orthogonal axis, allowing singletons. Off either corresponding union, smaller closed squares eventually meet no such contours and midpoint connectivity gives constant differences, so W is locally affine by Lemma 10. Two opposite graph types intersect in a single diagonal or at most one point, since every pair has equal absolute coordinate differences and two distinct points fix the diagonal for all others. In diagonal coordinates subdivide the rectangle with vertices (±h,0),(0,±h), h=1/20, at the finite exceptional lines. Continuity extends each affine piece to its corners. Summing gives zero alternating difference. Integrating the two gradient estimates along axes from the normalized origin gives at most 2Eh error per corner against the quadratic with Hessian B+J₀B. Its alternating difference is 2(d+e)h² in signed value, larger in modulus than 8Eh. This excludes failure for every fixed w including boundary roots.
#### Lines 77–97 / Parts (a), (b), (c) of the prompt
Take T=√r. The farthest square corner is within (A₀+√2)√r of the root, giving existence with both signs. The prescribed ball has diameter 2C_w√r, yielding sharp power 1/2 in r. For each fixed M choose w=1, ζ=1/√3 and a fixed T≥max(T₁,M/c₁) with A₁/T less than half the gap to other roots (only finitely many have modulus ≥|ζ|/2). For large n the scaled square approaches ζ−A₁/T inside radius 3/4 and stays at least A₁/(2T) from every root. This disproves (b) with ΔU=1. On a row y₀ of length ≥M subtract 3 binom(y−y₀,2) from the polynomial for u to get unit Laplacian and the same data. Conversely a full five-point stencil in a constant code has Laplacian divisible by four, so this literal polynomial reading cannot give such a stencil.

**06 edge**

### Solid squares including the free boundary

#### Lines 900–925 / Lemma 11, outer bound and nondegeneracy
Every exterior fired site has an increasing path to the source. It reaches the radius-r shell of U=O(√r), increasing by at least 1/4 per step. This bounds both exterior U and distance. An occupied non-source has a fired neighbor. Starting at such a neighbor of z, first reach distance R/2 along an increasing path, gaining ≥(R/2−1)/4 in U. At the new center y solve for the divergence term on radius s=εR by convolution as in Lemma 4, at cost C₀s. The stipulated source exclusion and ε<1/4 keep the disk inside B(z,R). On occupied sites the corrected U minus |x−y|²/4 is harmonic. At y it exceeds C₀s by choosing C₀ε<1/40. No vacancy can attain that value, so the maximum reaches the inner rim, forcing U≥(s−1)²/4 there.
#### Lines 928–950 / Lemma 12, rescaling
Consider K and R/K both tending to infinity. The same particular solution has sup O(R), hence vanishes upon normalization by KR. In the inner three quarters any occupied point at h≤−m would give max U≥c m²/4 in its m/2 disk, contradicting U≤KR there for m=C₁√(KR) with sufficiently large C₁. The test disk and twice its radius meet the required containment for large indices.
#### Lines 952–975 / Trace at the moving plane
For a point within R/8 the tangential origin on the plane is at distance ≤R/8+R/8+θR<R/3 from z. The comparison rectangle with one-step margins is inside the three-quarter disk. Orthogonal unit gradients make t²−h² lattice harmonic. The stated polynomial P has side minimum ≥100(1/36−o(1))>2 and top minimum ≥100(1/6−1/36−o(1)), and is ≥−C m/R. For the upper bound subtract h²/2 and p and normalize. On occupied vertices the result is harmonic, ≤O(1/K) at vacancies and ≤1+O(1/K) on the rim. The bottom outer layer is vacant. Hence P plus the stated errors dominates. On the positive part the same function is superharmonic everywhere by 1_A−1≤0 and ≥−O(1/K) on its bottom outer layer by nonnegativity, giving the comparison with −P. In the negative strip omit the quadratic. The resulting subharmonic quantity is bounded above by the positive-side estimate on the upper outer layer with O(1/(KR)) extra, and by vacancy or the original bound elsewhere on the rim. Compare again to P, then evaluate at t=0 and restore p. This gives the trace bound on both sides.
#### Lines 977–1008 / Compactness and improvement
Extract the unit directions and normalized offsets. On each compact set of positive limiting h the sites fire since R/K→∞. The bounded harmonic normalized remainder has O(1/R) nearest gradients by Lemma 4, yielding uniform subsequential convergence on compacta by dense extraction. Testing against smooth compact functions with lattice spacing 1/R gives the harmonic distributional equation by Taylor expansion, hence the limit is harmonic (mollification gives classical harmonic functions converging locally uniformly, preserving circular means). Vacancy and the trace bound give zero on the negative side and equicontinuity at the interface in the limit. On the 1/16 disk at the projection use the odd boundary values in the Poisson formula. Its kernel is the real part of (ω+x)/(ω−x), harmonic inside, of integral one by geometric series, concentrating at the boundary point by its numerator. Thus it gives the continuous boundary limits and vanishes on the diameter by symmetry, agreeing above by the maximum principle. The first two derivatives are bounded on the half disk. Taylor at the projection has only a normal linear term, so v₀ differs from a(h₀)₊ by C₂θ² on radius θ. Fix θ with C₂θ²<θ/2. The function t₊²/2 has 1-Lipschitz derivative. Shifting h by aK therefore realizes the correction with normalized error O(K/R), proving uniform thresholds by contradiction.
#### Lines 1011–1038 / Lemma 13, starting plane
Within O(L) of rν the plane depth and radial depth d differ by O(L²/r)=O(1). For d≥0, S_r=d²/2+O(1+L³/r)=d²/2+O(L). Both x and x* lie within O(L) of rν, where the direct near and second derivative far sums for F yield one affine fit of error O(L) and slope m=O(log r). Expansion of the inversion gives x−x*=−2(d+√L)ν+O(1) since L²/r=1. Thus p=−2(m·ν)d+O(L) including √L log r. Completing the square and taking the positive part costs O(L+log²r). Outside use Lemma 11 and an O(log²r) upper bound for the displaced positive quadratic. This initializes the iteration.
#### Lines 1040–1056 / Stopping scales
Take K fixed for the initial estimate and improvement. Choose the lower bound on l to dominate MK, growth thresholds and K/θ² times the fixed constants. At each step R≥l and the pole is absent. Stopping with h(z)<−θR violates nondegeneracy on radius θR/2. With h(z)>θR the same disk has U>0 by comparison with the quadratic. The remainder after subtracting h²/2 has divergence-form Laplacian and O(KR) size. Lemma 4 gives O(l) affine error on a sufficiently small fixed c₀l disk. With l≤R≤l/θ, if h(z)<l/4 the rounded site a half l outward is occupied by assumption yet h<0 throughout its l/8 disk, violating quadratic growth since KR=O(l). Otherwise the unclipped quadratic works on l/8. Affine adjustments preserve the required Hessian.
#### Lines 1059–1095 / Theorem 2, away from the center
On a solid constant-code disk all positive differences of U are integral and incoming prefix corrections cancel the extra departures, giving ΔU=1 off the stencil margin and source. At |z|≥r/2 approximate U on comparable radius by a trace-one polynomial of Hessian M(z/r), using Lemma 7 with cubic cost O(l³/r) or Lemma 13 with Hessian difference O(1/L), after matching the affine part. Both cost O(l) since l≤L. The harmonic error has second differences O(1/l), so rounding is realized by the actual integer pure and mixed differences with trace one. Multiply the inverse-square relation by (z/r)² and invert near 1 to find the required root. Near a farthest corner when R≥3r/4 and t≤3r, going inward by at most 2t/100+O(1) on each axis leaves radius >r/2. Each site of that inner subsquare has the tested disk of radius min(floor(t/200),L). For t large the roots lie in a finite separated set of modulus ≥1/3, hence agree by adjacency. Comparing across the subsquare gives t/r≤C/l, forcing t=O(L), then l comparable to t. Transport to the whole square costs O(t/r)=O(1/t).
#### Lines 1098–1133 / Central contradiction and integer differences
A failing sequence would have tR/r→∞ by accumulation at zero. Since t≤2R, R²/r→∞ and β=(r/R)²=o(t²). Select a sufficiently small fixed fraction subsquare near the farthest corner with radii comparable with R. The global disk comparison bounds U−S_r by O(r), with Δ equal to div b even through zero in the inner disk. Apply Lemma 4 on a box of radius r/40 about the subsquare center, reducing the chosen fraction if needed. The resulting error after subtracting P_r and an affine term is O(t+β). For k=3,4 subtract its Taylor polynomial of degree k−1 including the affine adjustment. Its Laplacian is exactly one since lattice and continuum agree through cubics and ΔP_r=1 away from the pole. The remaining harmonic function has size O(t+β+r²(t/R)^k), hence kth differences O((t+β)/t^k+r²/R^k).
#### Lines 1135–1175 / Long differences and two regimes
Once this last bound is o(1), integer differences vanish. A long step s comparable to a small multiple of t is a sum of shifted unit differences in each factor. One of the all-x and one-y kth derivatives of the log has size ≥c/R^k at the center by the complex derivative. Its variation on the stencil is O(s/R^(k+1)) up to a fixed k constant. Thus integrating over k length-s intervals gives a lower bound cr²(t/R)^k for the long difference of P_r, bounded above by C(t+β) by vanishing for U. If R=O(r^(2/3)), k=4 works since r²/R⁴=o(1). Then t⁴≤C(R⁴t/r²+R²)=O(R²), contradicting t≫r/R≥c√R. Hence R≫r^(2/3) in the sense of diverging ratio. Now k=3 works and t³≤C(R³t/r²+R) gives t²≤CR. The harmonic second derivative bound then gives C(1/t+β/t²+r²t/R³)≤Cβ/t by t²≤CR. Multiplication by (z/r)² cancels β and inverse square root gives the desired distance for the center. Transport costs O(t/r)=O(1/t), contradicting failure. Opposite corners imply the global O(√r) size.
#### Lines 108–123 / Sharpness and limiting positions
The displaced square with w=1 and T→∞ is at distance between (A₁−2)r/T and (A₁+2)r/T from the isolated root since T²≤r. Side lies between c₁T and 2T, so the order is sharp. The only accumulation of inverse square roots is zero. Diagonal selection over roots approaching zero gives growing sides and that limit as well. Away from zero the inverse-square map has bounded derivative on the short joining segments for large sides.
