# random-rotors: check of the whole proof

This check was written by an AI model. No person has checked the proof. It is the own check of the agent that wrote the text; no separate referee report covers it.

The source that was checked has SHA-256 `16710ac17e6144a725ba5d74c54b7ad1b6808f4585b638383d3af646845e07df`. The check states no checksum; the closing notes of the run that wrote it record this one for the source it reviewed. The file [random-rotors.tex](random-rotors.tex) here has SHA-256 `d5820b9a6d499274f8530ed085e467132193da7c38ea2b25d1450243a191712d`. It differs from the checked source by three comment lines at the top, the label on every page, the notice on page 1, the section "Provenance of this text" and the document data. In addition: sentences referring to unposted texts are removed or reworded, and the heading no longer calls the text a research manuscript.

In the text below, names of files that are not in this repository are now plain words. Nothing else was changed.

# Whole-proof check of the random-rotor fluctuation bounds

I checked the proof in Sections 1–7 and its deterministic appendix.
This report concerns the random initial field. A review of the earlier
aligned result would not by itself check either the random variational
comparison or the displacement construction.

## Statement and logical order

I used the initial sample on the entire lattice once. Each initial
direction is uniform and the directions at distinct vertices are
independent. The first departure is clockwise from the initial
direction, and no walk resets another walk's changes. Starting with a
uniform first departure direction instead gives the same law. I checked
that the bounds concern the cluster for every sufficiently large integer
\(n\) on one probability-one event. In particular a bound only along
a chosen sequence of radii would be insufficient.

The definitions \(r_{\rm in}=\min_{x\notin\mathcal A_n}|x|\) and
\(r_{\rm out}=\max_{x\in\mathcal A_n}|x|\) test the two inclusions
at the origin up to equality conventions. The first zero of \(u\)
has radius at most \(r_{\rm in}\), so controlling its deficit
suffices for the upper bound on the inner fluctuation. For the
opposite bound we must find *vacancies*, since a zero departure
count alone would not suffice.

Here is the dependency order I checked.

* Conservation and the last departures give (1)–(3) for every
  initial field. The concentration step (5) is about optimization
  with deterministic input classes. The random aggregate enters
  only through inequalities valid simultaneously for all traces.
* The deterministic estimates (7)–(18) precede the use of the
  random events. I checked both the quoted starting results and
  the direct proof below. In the direct route the compactness and
  identification in (45)–(46) are proved first using (1), (8), (9)
  and sublinear control of the outer excess. Estimate (A)
  then proves (7) without the random arguments.
* The translated tests give (22)–(23). The separate periodic
  comparison gives (25). It combines with (16) and (18) to
  prove (30). The deterministic list of regularity tests gives
  estimates (42) and (47). Only after that step does the lower proof place
  patches at the deterministic offset \(\lceil C_3\log\log r\rceil\).
* The two limits use different scales. The first excludes sequences
  with \(D_n/\log\log r\) unbounded. The second keeps the signed
  slope in (52) when scaling by \(\log\log r\).

## 1. Stack order and the random energy comparison

At residue zero the last direction of a positive multiple of four is
north. For every phase the differences \(N_d(u+\eta)-N_d(\eta)\)
count exactly the departures in the local interval of the stack and
sum to \(u\). The current is outgoing minus incoming on each oriented
edge. This gives the sign of both divergence identities in (1).
The mean of \(J(\eta)\) is \((1/2,-1/2)\), from the four prefix
probabilities \(3/4,1/2,1/4,0\). In particular the centered initial
current is local on an edge. Its values on adjacent edges need not be
independent.

For a counterclockwise simple circuit, let \(a_1\) be the compass
index toward the predecessor and \(a_2\) the index toward the
successor. Direct subtraction of the centered prefixes gives
\[
 \frac{l}{4}-[(s-a_1)\bmod 4<l],\qquad
 l=(a_2-a_1)\bmod 4 .
\]
For a left turn \(l=1\), for straight \(l=2\), and for a right turn
\(l=3\). The included endpoint is the reverse incoming direction.
If all the indicators equal one, the top arrows on the boundary
and at all interior lattice sites point within the closed polygon.
A finite directed cycle would result. Last departure times preclude
such a cycle precisely where the vertices have fired. Thus at least
one indicator is missing and the lower bound is
\(|\gamma|/2-1-(|\gamma|-1)=-|\gamma|/2\).
The upper bound follows before using acyclicity. On a simple rim
path, closing by an arc controls the signed turns, which is what is
needed even for a winding path. The two endpoint terms are bounded.
Using the oriented multiplicities of an integer flow loses no
traversals to cancellation. After deleting cycles any remaining path
can be started and ended at the rim by interior balance. This yields
(3), including its sign for increasing the field \(q\).

For (4)–(5) I checked the dependence of the classes on all data.
The cap applies to the compensated edge values \(q\), so it does not
grow with the absolute gradient of the background. The possible
restricted divergence at a rim vertex lies in a translate of the
integers in \([-4m^{1/100},4m^{1/100}]\). There are \(O(m)\)
rim vertices. Feasibility, the cap and these residues are fixed before
sampling. Changing one phase changes energy by at most \(C m^{1/100}\)
for every individual competitor, hence for the minimum at a fixed
feasible trace. There are \(O(m^2)\) independent vertex variables.
The exponent in the bounded differences estimate is
\(7/2-2-2/100=1.48\), so after the trace union bound with logarithm
\(O(m\log m)\) we can use \(7/5=1.4\). The same estimate works for
each of the two sums of \(Z_i\). This argument makes no assumption
about independence between compared boxes.

For \(q=-j-DP_0-l_0\) we get exactly
\(q-Z=-J(v)-DP_0-l_0+c_{\rm rot}=DW_0-b[v]\).
For an admissible competitor the difference \(F\) from \(q\) is
integer with zero interior divergence. Expanding the change of
squared energy gives the linear term \(\sum DW_0\cdot F\) plus
the left side of (3). The cap bounds the rim loss by
\(C m^{1+1/100}\). The linear term is minus the potential paired
with the restricted divergence difference, so it is fixed by
the two traces. Thus a feasible minimum can be taken before
comparing environments. Their expectations agree at a common
trace because the same deterministic profile and product law
are used. Two instances of (5) cost at most \(2m^{7/4}\).
This proves (6) even for adaptively selected traces. Translating
the final aligned prefix alone would miss the random part of its
divergence and would not justify this step.

## 2. Deterministic estimates, including the appendix

I checked [Levine and Peres, Theorem 4.1, Proposition 4.2 and
Lemma 4.5](https://arxiv.org/pdf/1611.00411) against the simple
mechanism, arbitrary initial configuration, particle number and
range of radii. The growth lemma is used with a translated center
where the odometer is zero. Its double ball avoids the source by
the displayed distance condition. Their graph Laplacian in the
rotor section agrees with \(\Delta_{\rm lat}\), as seen in their
equation (2) and proof of Lemma 4.4. The departure count is \(4U\).
Dividing \(U\) by a uniform bound for its Laplacian off the source
gives the unit bound in their Lemma 4.5.

For the direct proof of (9), the lattice Laplacian of the numerator
in the Fourier integral gives the denominator times the cosine.
The signs therefore yield \(+\delta_0\). The frequency area factor
\(\sigma^2\) converts a multiplier of size \(\sigma^{j-2}\) into
the stated dyadic estimate. Splitting the sum at \(\sigma=1/|x|\)
gives the claimed power decay. Subtracting the cut-off inverse
square leaves a bounded multiplier with bounded derivatives in
rescaled coordinates because the denominator is
\(|\xi|^2+O(|\xi|^4)\) with the corresponding derivative estimates.
Its nonconstant Fourier coefficients have size \(O(|x|^{-2})\).
The ordinary Laplacian of the radial part has total integral one,
so its radial flux gives \(+(2\pi)^{-1}\log|x|\).
This also fixes the normalization of \(S\).

The harmonic averaging proof after (9) moves the cross-term
difference off the harmonic function. The resulting kernel and
cutoff supply together \(R^{-2-j}\) on \(O(R^2)\) sites.
The constant subtraction is legitimate since the cutoff Laplacian
sums to zero. For a divergence input, first kernel differences
sum to \(O(R)\), second to \(O(\log R)\), third to \(O(1)\).
The multiplier giving the full squared gradient bound is the
projection \(a a^*/|a|^2\) with
\(a_i=e^{i\xi_i}-1\), of norm one off zero. This proof also applies
to localizations in the lift of a finite torus.

For the growth proof, the quadratic in \(G_R\) has Laplacian
\(1/(\pi R^2)\). The double zero of the radial expression allows
the \(C_4/R^2\) subtraction to suppress the outer two layers.
At a positive site all its neighbors remain inside the truncation
radius and can only increase after taking the positive part.
At a zero site the resulting Laplacian is nonnegative. Thus
\[
 \frac{1}{\pi R^2}\sum_{|x|\le3R/4}\widetilde U(x)
 \le \sum G\Delta_{\rm lat}\widetilde U\le C R^2,
\]
using the center zero. The localized convolution of the bounded
Laplacian costs \(O(R^2)\), and harmonic averaging on balls
of radius \(R/8\) converts the mean to a pointwise bound.

For density, a square of diameter \(2\sqrt2 k\) centered beyond
\(20k+20\) permits the growth test when a site is vacant.
The averaged divergence costs \(O(1/k)\) by the rim sum. Choose \(k\)
first, then the fixed \(R_0\) large enough for exponential growth
from \(N_0=1\) to violate the lattice area bound. The shell count
uses distinct last-entry steps, because the particles originate
outside every tested ball and end at distinct sites. At large
\(\rho\) the entire maximum principle region stays away from the
source. The quadratic subtracted there has Laplacian \(1/2\), so
a boundary maximizer still has high average and must be at least
\(\rho/4\) from the center. The resulting site of high potential
is within \(\rho/2\) of the original point. A sufficiently small
\(c'\) with \(3c'<1/2-c'\) makes the growth test exclude zeros
within \(c'\rho\). This proves both parts of (8).

The explicit lattice potential \(S\) has Laplacian \(1-n\delta_0\)
and \(S=P+O(1)\) at radii comparable with \(r\), since \(n=\pi r^2\).
On the full radius-\(r\) ball the remainder after the divergence
correction has nonpositive Laplacian. Its lower bound \(-Cr\)
gives firing to radius \(r-C'\sqrt r\). This uses a fixed large
radius to separate the bounded sites, where the \(r^2\log r\)
term dominates. The remaining \(O(r^{3/2})\) particles give
\(D_n=O(r^{3/4})\) by density in the exterior excess ball.
Inside a known occupied ball the corrected remainder is harmonic.
The boundary bound \(O(d_0^2)\) and \(O(r)\) cost of the correction
give \(|W|\le C(r+d_0^2)\). In the annulus the nearby exterior
zero gives the local quadratic bound, so subtracting the translated
parabola before the divergence estimate proves bounded second
differences. All balls used for that step fit inside the occupied
region.

For (10)–(12), the centered-square current has a matching normal
component on every shared edge and hence divergence \(-1\)
in the annulus. This gives \(\Delta W=\operatorname{div} B\).
Horizontal interpolation of the current uses the tent centered
at the edge midpoint in the edge direction. The gradient of the
bilinear potential uses the tent in the other direction. Each
kernel has unit mass and the same first moment. The difference
of their weights is \(O(T^{-4})\). Subtracting the same constant
from all first differences in this comparison costs zero by
partition of unity. Their remaining size is \(O(T)\), so summing
over \(O(T^2)\) edges gives \(O(1/T)\). Moving a bounded edge
value to the tail costs the same.

The chart has derivative columns \(iX/a,-X/a\). In the weak form
of the equation the change of area and the inverse derivative
give the factor \((DX)^{\mathsf T}\) on the vector field.
With the first component reflected oddly and the second evenly,
\(w_0\) is odd. The first derivative kernels are locally integrable
and their translations are continuous in local \(L^1\), giving
continuous potentials. Differentiating in distributions gives
\((g_0)_t=(w_0)_h-\beta_h^o\) and
\((g_0)_h=-(w_0)_t+\beta_t^o\). Subtracting \(H_1\) removes
the remaining boundary trace, permitting harmonic reflection.
The gradient bound for \(H_2\) is \(C\) under the preliminary
logarithmic bound, and \(C(1+d_0^2/r)\) with only sublinear
control. Subtraction of the kernel at the origin costs \(O(h)\)
nearby and \(O(h\log(r/h))\) farther out. This proves (15) and
(A) in their respective regimes. At a large multiple of logarithmic
depth the quadratic profile dominates (15).

For the alternative derivation of (7), suppose \(R=D_n\) and
\(R/\log r\to\infty\). The preceding estimates with \(R=o(r)\)
give (A). Dividing by \(R^2\) at a fixed rescaled depth \(z\ge3\)
leaves a uniform constant plus
\(O_{t,z}((1+\log r)/R+R/r)\), which vanishes apart from that
constant. This gives the same use of (46) and the two extremizer
tests checked in Section 6 below. Neither (16)–(44) nor (47)
is needed to deduce (7) by this route.

I checked the common slope and the sign of the annular formula
separately. The sources beyond \(20s\) give a harmonic pair on
a neighborhood of the box in (16), with second derivatives
bounded by the integral of \(C/|z|^3\) there, hence by \(C/s\).
Oddness eliminates the constant and tangential term of the first
potential. The stream convention gives the same coefficient on
\(t\) for the second. The conjugate of \(H_1\) varies by
\(O(d_0^2)\) on this box from its gradient bound. In (17) the
kernel for \(w_0\) is \(+\nabla\Gamma\) against the field.
Its derivative at \(-z\) in the second coordinate has components
\((-2th/\rho^2,1-2h^2/\rho^2)/(2\pi\rho^2)\). Both products with
the reflected field are even in \(h\), giving the factor two.
The radial integral of the Taylor error after division by \(s\)
is \(O(1)\), as are the omitted inner and fixed external parts.

For (18), a ball of radius \(d/2\) about the test center lies in
the box of (16) at depth scale \(d\). Replacing chart height by
its affine part costs \(O((d^2/r)(1+\log(r/d)))=O(d)\).
The radial profile satisfies the ordinary Laplacian identity.
Its lattice Laplacian differs by \(O(r^{-2})\), included in the
local convolution. The harmonic remainder, after affine subtraction,
has values \(O(d)\) and interior first differences \(O(1)\).
The near divergence potential has gradient of root mean square
\(O(1)\) on the \(5T\) ball by the projection estimate. The far
part varies in gradient by \(O(1)\) by the summable integral
from \(20T\) outwards. Its possible mean \(O(1+\log(d/T))\)
is removed together with the affine gradient. Rounding this
combined vector to an integer and passing from \(U\) to \(V\)
change the estimate only by constants.

## 3. Translated tests and exceptional centers

For (19) I recomputed the difference in the original lattice coordinates.
The integer shift \(l_0\) from (18) is the same for both samples. The
difference \(F=j(x)-j(x+\tau)-K_1\) is integral and has zero divergence,
since the entire enlarged test region and its translates are fired and
away from the origin. The radial lattice Laplacian need not be exactly
one for this cancellation. The relation between \(q'\) and the shifted
\(q\) has constant term \(H\tau-K_1=-\delta\), with error bounded by
\(C|\tau|T/r\) by the third derivatives along the translated edges.
All required vertices fit in the \(5T\) ball. In particular the
pointwise \(C\log(2T)\) bound fits the cap at side comparable to \(T\)
for large \(T\).

The real squares in the average have side counts differing by at most
one, with both in \([T/2,T]\). The tail weight after normalization is
exactly \(\psi_T\). A one-unit strip in the center variable has area
\(O(T)\), so changing endpoint membership costs \(O(T^{-3})\) per
edge after the two area normalizations. The absolute sums of all
quadratic products are \(O(T^2)\) by (18). The energy loss
\(m^{7/4}/(2T/3)^2\) is \(O(T^{-1/4})\).
In the expanded energy, the shifted square of \(E\) cancels to within
\(O(|\tau|/T)\) by moving the shift onto the weight. The linear term
left over is \(-\delta\cdot\langle E\rangle\) to the same precision.
The terms involving the varying error cost \(O(|\tau|T/r)\) since
that quantity is bounded.

On the linear side it is important to use the whole \(F+\delta\)
before splitting off the varying error. Only the whole field is
known to have zero divergence. After subtracting the square mean,
the unnormalized norms of \(W_0,DW_0,q\) on the needed support
are bounded by \(C T^2,C T,C T\), respectively, in \(\ell^2\).
The shifted difference of \(W_0\) has norm \(O(T|\tau|)\)
by telescoping along a coordinate path. After summation by parts
and translation, the term from the difference of \(q\) therefore
costs at most
\[
 C T\big(T|\tau|T^{-3}+T^2|\tau|T^{-4}\big)=O(|\tau|/T).
\]
The remaining error pairs with \(W_0\) times a weight derivative,
costing \(O(|\tau|T/r)\). The resulting bound is on
\(-\delta\cdot\langle DW_0-E\rangle=-\delta\cdot\langle b[v]\rangle\).
The negative shift and target reverse it. For either quarter turn
\(J_0\) I get \(HJ_0+J_0H=(\operatorname{tr} H)J_0=J_0\),
so the perpendicular test has remainder \(-J_0\delta\)
and the same estimates.

In a typical box the averaged \(Z\) is small by (5), with the same
tail error. The averaged phase gradient costs \(O(T^{-1})\).
In a constant-phase patch, \(Z\) stays fixed under all the shifts
and the phase gradient vanishes. Thus in that case we control
\(B+Z_{\rm const}\) after (12). This difference between the two
uses of (19) is essential to the sign in (51).

I checked (20)–(24) for a variable real \(k\). Bounded \(k\) only
requires the uniform field bound. For large \(k\), pigeonholing uses
\((\lceil k\rceil+1)^2\) points and \(\lceil k\rceil^2\) cells.
If (24) holds, multiplying by \(\lceil1/(k|\delta'|)\rceil\)
gives \(1/k\le|\delta|\le C/k\), and
\[
 |\tau|\le C(k+1/|\delta'|)\le C'/|\delta'|,\qquad
 |\tau|(T^{-1}+T/r)\le C/k^2 .
\]
This gives both shift restrictions in (19). Also \(T\ge d_0^2 k^{90}\),
so the concentration error after division costs at most \(C/k\).
A division by the original remainder need not give this estimate.

If (24) fails, including equality of \(Hw'\) to an integer vector,
the depth and tangential displacement from \(r\nu\) are \(O(s)\).
The short pair gives
\(N_y(s)\le Ck+k^{12}+(1+Ck+k^{-8})s^2/r\).
Thus \(s^2/r\ge c k^{99}\). The inverse square formula for the Hessian
has off-diagonal entry \(r^2 x_1 x_2/|x|^4\). Taking a difference
and applying it to \(w'\) gives the stated norm exactly, using
\[
 |x^{-2}-(x')^{-2}|=
 |x-x'|\,|x+x'|/(|x|^2|x'|^2).
\]
The radii and sum in the numerator are comparable to \(r\) on
the chosen ball. Per vector the image diameter \(O(ks/r)\) and
the tolerance in (24) are bounded, so only a bounded number of targets
enter. Per pair the diameter is at most
\(Cs(k^{12}r/s^2+k^{-8})\le Cs k^{-8}\). Squaring and summing over
\(O(k^2)\) vectors gives the area fraction \(O(k^{-14})\).

On change to physical variables the vector weight is
\(DX\,K/|\det DX|\). On the image its derivative is \(O(s^{-3})\).
Translation by a vector of length \(O(T)\) changes the extended
weight in \(L^1\) by \(O(T/s)\), including the jumps across the
boundary. This also covers arbitrarily shortened last annuli.
The physical strips along the circle, annulus boundaries and finitely
many sector rays have area \(O(sT)\). Outside them the full balls
for (19) fit the prescribed region and have depths in (18). Thus
the exceptional set, the strips and averaging all fit (22) and (23).
This argument never asks an edge across a sector boundary to have
a constant-phase value.


## 4. The periodic comparison

I checked the winding cycles, the two traces and the use of one
comparison vector in all blocks.

* For a quadratic \(Q(x)=x^{\mathsf T}H x/2+b_0\cdot x+c_0\),
  \(D_i Q=(Hx)_i+H_{ii}/2+b_{0,i}\). Thus the residues have period
  \(d\) even for a nonrational affine term. The lifted boxes visit
  distinct vertices modulo \(N\). Boxes separated by \(N\) in an
  axis direction have the same residue classes and interior
  divergence constraints, so (5) need only be imposed \(N^2\)
  times. The failure probability is less than one for large \(m\).
  Translations by \(d\mathbb Z^2\) of that one realization then
  give regular samples in each physical box.
* The divergence of any torus representative of \(-DQ\) is
  \(-1\) modulo integers, hence integral, and its total is zero.
  Tree correction by integers gives the required feasible class.
  The divergence condition on the torus is zero for \(q^*\).
  It is only on the lift that the integer field \(-q^*-DQ\)
  has divergence \(-1\). No integer field with nonzero total
  divergence on a torus is being assumed.
* A unit increment in the positive or negative direction changes
  the tilted cost by \(\pm(q_i^*-Z_i^*-p_{0,i})+1/2\).
  A negative closed walk would include a negative simple cycle.
  An immediate reversal costs one, and every other simple cycle,
  including a winding one, is a legal unit increment. The two
  shortest path inequalities therefore bracket \(D_i\phi\)
  between \(q_i^*-Z_i^*-p_{0,i}\pm1/2\), giving (27).
  Multiplying its divergence equation by \(\phi\) yields
  \(\|D\phi\|_2\le\|Z^*+e\|_2=O(N)\).
  A ball of radius \(N/5\) in the lift has no duplicated vertices.
  Subtraction of the localized divergence potential leaves
  a harmonic function with gradient of bounded root mean square
  on a concentric smaller ball. The harmonic estimate applied to
  the gradient bounds it at the center. This gives the claimed
  \(O(\log(2m))\) pointwise bound after adding back the potential,
  sufficient for the larger cap in (4).
* On the lifted box, the difference of two admissible fields is
  integral, so the error \(e_i\) times that difference plus half
  its square is nonnegative edge by edge. This gives the reverse
  support inequality for the untilted energy with slope
  \(G_z=p_0+D\phi_z\). A minimizer in the periodic sample at the
  physical trace pairs with \(G_z\) exactly as the physical
  field does, since \(p_0\cdot x+\phi_z\) is a scalar on the box.
  Thus the two inequalities are
  \[
  \begin{aligned}
   \langle Dw_Q,q_z^*-q\rangle_\Lambda
      &\le {\cal E}_{Z_z^*}(q_z^*)-{\cal E}_Z(q)+Cm^{7/4},\\
   \langle G_z,q-q_z^*\rangle_\Lambda
      &\le {\cal E}_Z(q)-{\cal E}_{Z_z^*}(q_z^*)+Cm^{7/4}.
  \end{aligned}
  \]
  Here the brackets sum over internal edges. Both comparisons
  use identical deterministic classes on the box. Adding and
  reversing the sign gives (28).

After averaging (28) the corrections to the left side of (25) are
\[
 -\langle Dw_Q-p_0,\overline{q^*}-q_0\rangle_\Lambda
 -\langle D\bar\phi,q\rangle_\Lambda
 +\overline{\langle D\phi_z,q_z^*\rangle_\Lambda}.
\]
For the last term the product must be averaged as a product.
Its mean over a period, including both edge directions, is zero
by the full torus pairing. One may tile complete \(d\)-periods
of tails carrying both edges, leaving \(O(dm)\) other edges.
For the middle term the interior divergence of \(q\) is zero and
the oscillation of \(\bar\phi\) is at most \(C d\log(2m)\).

For the first term write \(q_{\rm per}=\overline{q^*}-q_0\).
Summing its divergence along a vertical period shows that
\(\sum_{j=1}^d(q_{\rm per})_1(i,j)\) is independent of \(i\).
It is zero by the global mean, and the other direction works the
same way. The boundary pairing after summation by parts uses the
missing exterior edge on each side with its sign, including two
edges at a corner. Thus on each complete length-\(d\) piece
the normal sum is zero, even on the side where the tails are just
outside the box. The potential variation there is \(O(d\,m^{1/100})\)
by the gradient bound, while \(O(d)\) leftover terms require only
the global variation \(O(m\,m^{1/100})\). All three corrections
are \(O(dm\,m^{2/100})=O(m^{1.12})\). This verifies (25).

The mean \(q_0\) is taken on the one torus, with
\(|q_0-p_0|\le C\) directly from (27). For any fixed admissible
tilt one can select the same minimizer for every physical block.
Regularity imposes no tests indexed by the tilt. This checks
the quantifier needed when \(p_0\) is chosen from the observed
slope and the estimate is then summed over many boxes.


## 5. From the periodic comparison to a bound at one point

With \(L\ge M^{10^6}\), \(m=\lfloor L^{1/4}\rfloor\) and \(H=L^{2/5}\),
we have \(m^{1/10}\ge c M^{25000}\) and \(m^{1/200}\ge c M^{1250}\).
Thus the denominator \(d\) and both quantities bounded by \(CM\)
fit the hypotheses of Section 4. Also \(H/(m+d_0^2)\) tends to infinity. Since
\(L\le\sqrt r\), all stream comparisons take place far inside the
chart range, including the overlaps of the translated charts.

For (31) apply (16) at the shifted base \(X(t,0)\), scale \(h\).
The slope error after division by \(h'\) is bounded because
\(h'\ge h/4\) and \(h\ge H/4\). The additive constant in the
stream cancels. For (32) the vertical increments have no linear
term. The sum of the starting heights before reaching \(L\) is
\(O(L)\).

I checked the argument excluding a family of points satisfying (33)
without any ordering of the points. On the covered interval
\(F\ge H-10\). From a point won by an index, the value of that
cone gains the full distance along the segment to its center.
Any strict lead over a higher priority competitor stays strict,
and a tie with lower priority cannot cause a loss. Each nonempty
selection set on \(\{F>0\}\) therefore contains its center and
is an interval. On a retained arm of length \(l\), integration gives
\[
 l+(h_i-l)\log(1-l/h_i)\le l ,
\]
with the limit used at \(l=h_i\). Extending the selection before
integrating covers centers outside \(I\), and the lengths sum to at
most \(4L\). This proves (34).

The horizontal move to a point on the selected arm has length
\(\le h_i\), and halving vertically costs \(O(1+\log(h_i/F))\).
After merging the final piece the largest possible relative length
is \(0.1+0.1(1.1)=0.21\). Thus all heights on a piece lie between
\(0.79\) and \(1.21\) times the starting height. The second part
of (31) can be applied from the same sample point to both endpoints,
with total error \(O(1)\) times the piece length. The increments
telescope. The signed excess is at least \(J_1 L/2-CL\), while
the two vertical comparisons and (16) at height \(L\) bound the
absolute excess by \(CL\). This proves the obstruction for either
sign, with an absolute \(J_1\).

I expanded the comparison in (35) in physical coordinates.
The Taylor expansion of \(X-y\) starts with \(t\,i\nu-h\nu\).
The error in replacing \(h\) by \(h_0\) is bounded by the sum
of the rounding error, \(O(L^2/r)\) and \(O(L|e+\nu|)\).
The radial depth is \(2d_0+h+O(h^2/r)\). Since \(h\gg d_0\),
the cubic Taylor error divided by \(h\) is \(O(h^2/r)=O(1)\).
The normal direction error times \(2d_0+h\) is also bounded.
This proves the two comparisons for \(P,Q\), including on the
unit segments needed for their lattice differences. At a lattice
site the terms left after subtracting
\((\omega(A(t,h)-A_*)-K_2)h\) from \(\Phi\) are
\[
 \omega(P-Q+\eta/4)+\omega(A_*+\omega K_2)(h-h_0).
\]
The tilt error is \(O(M)\) once \(M\ge K_2\). The constants used
to choose \(K_2\) thus stay independent of its value. The gradients
in (35) use (18) with \(T=d_0^2\), allowed since the depth is
comparable to \(h\ge H/2\), and the bounded gradient difference of
the two profiles.

Choose \(K_2\) after \(J_1\) and the constants in (16), (35).
The band within four of \(L\) has \(\Phi<0\), and that within four
of \(H\) has \(|\Phi|\le CMH=o(L^{9/10})\). The inverse chart
has norm of derivative \(1+o(1)\) on a sufficiently enlarged
rectangle. Neither exclusion band can be crossed by a lattice
step, and the rounded \(x_s\) differs from the target by at most
three in each coordinate. If above the chosen level, it is inside
the rectangle. Any first lateral exit provides interior vertices
whose projections cover one of the two length-\(L/2\) intervals
within three, even with backtracking. At those vertices \(\Phi>0\)
implies (33). This proves containment for every level in (36)
that is below the value at \(x_s\). No compactness of the full
superlevel set is required.

For the energy argument I checked the following details.

* Every tiled square under consideration stays in (35) and in
  \(B(y,5L)\), since it extends the relevant region by \(O(m+1)\).
  They comprise \(O(L^2)\) vertices. A level chosen uniformly in (36)
  belongs to the range of a particular square with probability
  at most \(C m M/L^{9/10}\). Multiplying by the areas and summing
  yields (37), with a choice avoiding all the finitely many vertex
  values. A square containing a point of the component and a point
  outside must straddle the level by connectivity.
* On the component \(\operatorname{div}_{\rm lat}q=1-\Delta_{\rm lat}Q=0\).
  The global sum of \(Df\cdot Y\) therefore vanishes by finite support,
  since the same \(q_0\) is subtracted everywhere. Moreover
  \(D\Phi-Y=\omega(b[v]-Z+q_0-p_0)\) is bounded. On an edge leaving
  the component the neighboring value of \(\Phi\) is at most \(b_1\),
  so \(|Df|\le |D\Phi|\) there. On internal edges of a full square
  the two signs multiply to \(+1\), giving (25) without reversing
  the inequality for the negative sign.
* The positive full-square sum is bounded by the negative costs
  plus the absolute sum on other edges. There are \(O(L^2/m^2)\)
  full squares and \(O(L^2/m)\) edges between tiles. The remaining
  nonzero edges within tiles are bounded in number by a constant
  times (37). Using \(M\le L^{10^{-6}}\), the three exponents
  in (39) are bounded by \(1.9375,\ 1.750002,\ 1.350003\).
  Each is less than \(1.94\).
* On a full square use
  \(|Df|^2\le2 Df\cdot Y+|Df-Y|^2\) edge by edge.
  For a window of radius \(R\), include all full tiles meeting
  it before using the bound on their positive costs. Their total
  area is \(O((R+m)^2)\), and \(m^2\le L^{1/2}\).
  All other squared gradients are covered by the same edge counts
  as in (39). This proves (40), even for \(R<m\).

For the last Poincaré argument the disk centered at \(x_s+4s\nu\)
has every point beyond the tangent line, since
\(x_s\cdot\nu\ge a-s-1\). Its radius is \(s\) and it lies in the
square of radius \(\lceil10s\rceil\). The zero fraction bounds
the mean of \(f\) by a constant times its root mean square deviation.
In two dimensions the factor \(R\) in the Poincaré inequality
is canceled by the square root of the area on normalizing. Successive
halved squares have bounded area ratio even at the last lattice
step. The sum of their deviations costs
\(O(s+L^{0.97}\log L)=O(s)\) since \(s\ge L^{0.99}\).
The level \(b_1\) is also \(O(s)\). Applying (35) at \(x_s\)
and (31) from \((0,s)\) gives the upper bound on
\(\omega(A_y(s)-A_y(L))\) for both choices of sign. This proves (30).


## 6. Uniform upper bound and boundary compactness

I counted the tests for (41) before any choices from the aggregate.
There are \(O(r^3)\) boxes and \(O(r^2)\) possible translations for
the radial profile. For the quadratic profiles there are \(O(r^2)\)
roundings of the center, at most \(M^2\) integer offsets and at
most \(2\sum_{d\le M^{400}}(2d+1)^3\) directions. These lists
are deterministic. Side \(M^2\) gives exponent \(M^{14/5}\)
in (5), sufficient after all polynomial factors and summation
over \(n\). No union over a continuum of centers, levels or tilts
is needed.

For (43) the length term bounds the minimizing vectors on every
compact scale interval by the cost of a fixed competitor.
The minimum is therefore continuous and nondecreasing, and
adding \(s^2/r\) makes it strictly increasing at positive \(s\).
For \(s\ge S\), \(k^{100}\le M^{200}\) and \(k^{100}\le r/s\).
The lower bound on \(s\) gives \(s\ge d_0^2 k^{100}\), and
\(T\ge S_0/M^{20}\) supplies ample margin for the box sizes.
All boxes and shifts fit (41). The sum of \(M^{-2}\) over the
dyadic intervals is \(O(1/M)\) and the other sum is bounded by
\(\sum_{j\ge0}2^{-j/100}\). The bound is independent of the starting
scale and applies also with the deterministic buffer used in Section 7.

If (44) is needed, the crossing occurs no later than
\(M^{100}\sqrt r=o(r)\). For \(w'=(a_1,a_2)\) the two rows of the
linear system for \((H_{0,11},H_{0,12})\) are \((a_1,a_2)\)
and \((-a_2,a_1)\), with right side \((K'_1,K'_2-a_2)\).
Thus the common denominator can be \(|w'|^2\).
A traceless symmetric real matrix squared is a nonnegative scalar
matrix, giving exactly the stated norm conversion. The bound
\(CM^{200}/S=o(M^{-800})\) is smaller than the first possible
nonzero determinant magnitude. Trace one and determinant zero
therefore give a rank-one orthogonal projection. Choosing the inward
sign costs at most a constant times the operator distance between
the projections, since the latter is the sine of the acute angle.

For \(L\le S/M^{500}\) we have \(L^2/r\le M^{-800}\) and
\(L|e+\nu|\le C M^{-300}\). When \(L\ge S_0\) all the boxes
in (30) belong to the list, since \(d_0=D_n\) is integral and
\(O(M)\), and \(m\gg M^2\). The initial decrease by a ratio at
most \(M^{500}\) takes \(O(\lambda)\) halvings even when the power
steps are unnecessary. Otherwise \(\log L\le M\) is multiplied
by \(0.99\) at each full step, requiring only \(O(\log M)\) steps
to reach \(\log S_0\). Below \(S_0\), the number of halvings is
\(O(1+\log S_0)=O(\lambda)\). Their \(d_0^2/s\) errors form a
geometric sum bounded by \(C d_0^2/h\). This proves (42) with
constants uniform in the base point.

I checked (45) independently of the power steps. On any fixed
compact set of rescaled coordinates the enlarged lattice region
is away from the origin and has exterior zeros within \(O(R)\).
The distance test in (8) holds there by \(R=o(r)\). The logarithmic
kernel after subtracting its scale constant has absolute sum
\(O(R^2)\) on a ball of radius \(O(R)\), and its first differences
have sum \(O(R)\). Thus the bounded Laplacian and harmonic remainder
give first differences \(O(R)\) of \(U\). The bilinear interpolants
are locally uniformly Lipschitz after scaling. Arzelà–Ascoli and
weak-star compactness on bounded sets with separable \(L^1\) predual
give simultaneous subsequences on an exhaustion.

There are \(O(R^2)\) lattice points in the test region, independently
of the rotation. The centered lattice Laplacian of the smooth test
is \(R^{-2}\Delta\varphi\) in the transformed coordinates with
error \(O(R^{-4})\) by orthogonality. Pairing this error with \(U\)
and normalizing by \(R^2\) gives \(O(R^{-2})\). Pairing the bounded
edge field with first test differences costs \(O(1/R)\) after
normalization. Centered-cell averages differ from test values by
\(O(1/R)\) as well. This gives \(\Delta f=\rho\). On compact
subsets of \(\{f>0\}\), all nearby lattice values eventually have
positive departures by uniform convergence and hence their cells
are occupied. The exterior half plane has zero potential by the
assumed outer radius bound.

For (46), \(F_\gamma\) has matching first derivatives on the two
sides of its interface. There is no mass on the line. Where
\(f>F_\gamma\), \(\rho=1\) almost everywhere. Where \(F_\gamma>f\),
\(\Delta F_\gamma=1\). This gives the correct distributional signs
on both strict positivity sets. Local smoothing and passage to the
limit give the submean inequality there. It holds at the other
points of each positive part since its value there is zero. Both
bounded subharmonic functions vanish on a common exterior disk of
radius one. The logarithmic annulus barrier tends to zero at every
fixed distance outside it. This proves uniqueness.

For the upper contradiction, a sequence violating every fixed multiple
of \(\lambda\) has \(R=D_n\to\infty\), \(R=O(M)\).
At each fixed \(z\ge3\) and \(t\) the radial projection gives
\(h=(z-2)R+O_{t,z}(R^2/r)\), eventually in (42).
The contribution \(C h\lambda/R^2\) vanishes and \(C d_0^2/R^2\)
is an absolute bound. Since (42) is uniform in the projection, the
same bound holds at *every* point of the limiting half plane even
though the starting index can depend on that point. On the remaining
strip the distance to an exterior zero is at most \(6R\) eventually
at each point, giving another uniform bound. Thus (46) applies with
\(\gamma=0\).

I checked the case distinction according to the deviation attaining
the maximum in \(D_n\). In the first-zero case the selected vertex
converges in rescaled coordinates to \((0,1)\) and has value zero,
contradicting \(F_0(1)=1/2\). In the outer-excess case the selected
vertex approaches \((0,-1)\), whether or not it has fired. The ball
of radius \(R/4\) around it satisfies (8) and contributes a positive
amount of normalized occupation including its centered cells within
the test cutoff. This contradicts vanishing limiting density there.
The contradiction works over arbitrary sequences of samples in the
specified events. Thus \(C_2\) in (47) is deterministic.


## 7. Construction of both signs

I checked that the deterministic choice \(d_0=\lceil C_3\lambda\rceil\)
is made after obtaining the uniform implication (47). For every \(n\)
the arc, centers and phase prescriptions can thus be fixed before
sampling. All the signs in the proof refer to the same normal convention,
with inward depth positive.

For (48), when \(w'_2\ne0\), subtracting three times any integer
from \(w'_1+\sqrt2 w'_2\) leaves an absolute value at least
\(c/|w'_2|\). Indeed the product with the conjugate is a nonzero
integer and the conjugate has size \(O(|w'_2|)\) in the only case
that the difference could be small. When \(w'_2=0\), the second
row uses the nonzero \(w'_1\) in the same way. The perturbation error
relative to \(1/|w'|\) is at most \(2 M^{-1000} M^{400}=o(1)\).
For longer vectors the length term in (20) suffices. Minimizing
\(x+cs/x\) for positive \(x\) gives the lower bound
\(\min\{M^{200},c'\sqrt s\}\). This is at least \(M^{200}\)
at \(S_0\) and at least \(\lambda^{200}\) for \(s\ge s_0\).
Also \(d_0^2 k^{100}=O(\lambda^{202})\ll s_0\) for \(k=\lambda^2\),
and \(r/S_0\gg\lambda^{200}\).

The probability estimates use vertex sets. The prescribed disk costs
at most \((2R_p+3)^2\log4=(0.0004\log4+o(1))M\) in negative log
probability. Outside the disk each test uses only vertices of a box
or its stated translate because the edge data use just their endpoints.
The number of local tests is polynomial in \(S_0\), with logarithm
\(O(\lambda)\). The exponent from side \(\lambda^4\) is
\(\lambda^{28/5}\). Their simultaneous success has probability
\(1-o(1)\) and is independent of the prescription. This leaves the
claimed margin for \(r^{-1/10}\).

At radius \(a\sim r\) the short arc still has length at least
\(c r M^{-1000}\). The chord and arc lengths there have ratio
tending uniformly to one. Separation \(120S_0\) leaves disjoint
radius-\(50S_0\) neighborhoods and at least \(c r M^{-1000}/S_0\)
trials for each sign after changing the constant. The product of
this count and the lower probability exceeds \(r^{1/2}\) eventually,
since \(S_0 M^{1000}=r^{o(1)}\). This proves (50) by independent
trials for a fixed \(n\). A union bound with (41) and summability
over integer \(n\) suffice. There is no conditional independence
assumption about events involving \({\cal G}_n\).

For the exterior annuli, \(|X(z)-y|=(1+o(1))|z|\) up to \(2S_0\).
At radii starting at \(4R_p\), a box within \(2T\) of a center and
its shifts by at most \(T/10\) avoid the prescribed disk, since
\(T/s=\lambda^{-20}\). They are within \(50S_0\), and the lower
side count \(T/2\) is much larger than \(\lambda^4\).
The sum of the errors from (22) is \(O((1+\log S_0)/\lambda^2)\).
The fixed factor of 16 across the transition contributes \(O(1)\).
For the inner annuli through \(R_p/4\), all the sectors needed in
(23) are in the prescribed disk. Their number stays bounded.

I recomputed (51) using the signs in (1), (17) and (23). The four
values in order north, east, south, west are the four corners with
signs \((-,+),(+,+),(+,-),(-,-)\), respectively.
The column vectors of \(O_y\) are \(i\nu,-\nu\).
For \(\theta=0\) the vector \(O_y k(\theta)=-\nu\) lies in the
negative quadrant at the chosen arc. Thus the first sector for
\(\omega=1\) has initial phase east, and reversing \(\omega\)
reverses the rotor. The final contribution is small in (23), leaving
the term \(-\omega (O_y k)\cdot Z_{\rm sec}\), which is half the
sum of the two absolute components. Over \(0\le\theta\le\pi\) each
of them integrates to two, since the angle traverses \(2\pi\)
at speed two. The measure \(d\rho/\rho\) and factor \(1/\pi\)
give \(2/\pi\) per logarithmic radial unit. Replacing the chart
derivative by \(O_y\) costs \(O(s/r)\) on each such annulus,
summable to \(O(R_p/r)\). The \(O(\lambda^{-2})\) terms sum to
\(o(1)\). Both remainders in (17) are bounded, as is \(A_y(S_0)\)
by (43). The signed main term is therefore
\[
 \frac2\pi\big(\lambda/2-1000\log\lambda-\log400\big),
\]
up to \(O(1)\), giving (52) uniformly.

In the last limit \(R=\lambda\) and \(d_0/R\to C_3\). From
\(t'=a\arg(X_R/\nu)\) near zero and \(h=a\log(a/|X_R|)\) I obtain
the coordinate expansions in Section 7. At every fixed \(t\)
and \(z\ge 2C_3+2\) one has \(|t'|=O_t(R)+o(1)\) and \(h\asymp_z R\),
both small compared to \(s_0\). Estimate (16) at \(s_0\) bounds
the horizontal change in slope by \(O(1)\). Descending at fixed
\(t'\) gives the error \(O(d_0^2+h(1+\log s_0))\) in the potential.
After normalization the height-dependent term vanishes because
\(\log s_0=o(R)\). Meanwhile
\[
 \frac{A_y(s_0)h}{R^2}\longrightarrow
       (\omega/\pi)(z-2C_3).
\]
The difference of \(z^2/2+(\omega/\pi)(z-2C_3)\) and
\(F_{\omega/\pi}(z)\) on that half plane is a constant. The strip
and exterior are bounded as for (47), with constants depending
only on the fixed \(C_3\). Thus (46) really identifies the whole
limit, and \(\rho=\Delta f\) gives the density in (53).

For the positive sign the limiting value at
\(z=-1/\pi+\varepsilon/2\) is \(\varepsilon^2/8>0\).
Rounding costs \(O(1/R)\) in the rescaled coordinates. For the
negative sign a test supported strictly inside the selected ball
would see its full positive integral if every lattice vertex there
were occupied, because the cell diameters tend to zero. Weak-star
convergence to zero there forces a vacancy. The strict margin in
\(z\) absorbs the \(O(R^2/r)\) error in the radius on this compact
set. Thus one sign gives occupation beyond the outer threshold and
the other gives a vacancy inside the inner threshold.

Every sequence of violations for a fixed sign and \(\varepsilon\)
at unbounded particle numbers on the specified events would have
the convergent subsequence just checked, since all error estimates
hold uniformly in the successful locations and samples. Thus for
large \(n\) the failure probability is at most
\(\exp(O(M)-M^{14/5})+2\exp(-r^{1/2})\le\exp(-M^2)\).
The starting index may depend on \(\varepsilon\). Taking both signs
and a countable sequence of \(\varepsilon\) decreasing to zero
proves the simultaneous lower limit.


## Supplementary finite checks

I used three scripts. The proof of the asymptotic estimates is
independent of all the computations.

* The integer calculations in a script that is not in this repository check the prefix
  identities, net divergence of actual aggregates and their last
  departures. For eight rational projections of denominators one,
  two and five and two signs of the tilt, three trials each give
  48 periodic minima on \(10\)-by-\(10\) tori. Flow changes by
  units on negative cycles are allowed to wind. The final residual
  inequalities certify the minima. Pairing them with three fired
  \(5\)-by-\(5\) boxes each gave 144 exact comparisons of the two
  traces. All passed. In 266 out of 288 exchanges the competitor
  changed when minimized in the other environment. These finite
  optimizations were uncapped. They check the deterministic
  pairings before the large-box concentration bound.
* In a script that is not in this repository I enumerated capped fields on \(3\)-by-\(3\)
  squares, using the four unit-face circulations as an integer
  basis at fixed trace and interior divergence. Each face meets
  the rim along two edges on which no other face coefficient
  contributes, so the cap bounds each coefficient. In this test
  the fixed profile was a rounded radial one, and the cap was
  the smallest common cap fitting the two fields. Among 72 pairs,
  56 had nonzero interior divergence of the compensated fields,
  and 61 would have lost balance on translating the final prefix
  alone. The differences of the physical currents were balanced
  in every case. I checked 144 trace exchanges, totaling 3,248
  feasible fields at the chosen caps, using the exact difference
  of the two minima in place of the concentration bound. Enlarging
  the cap by one strictly reduced the comparison minimum in five
  cases.
* In a script that is not in this repository I used centered differences of the
  reflected first-derivative potential for sources on a unit
  semicircle, with 32,768 angular cells, six normals and both signs.
  The largest absolute difference from \(2/\pi\) after signing was
  less than \(2\cdot10^{-9}\). At the central normal the upper
  sectors in increasing angle are E, N, W, S, E for positive sign
  and W, S, E, N, W for negative sign. I also evaluated the initial
  field directly from the two endpoints of each lattice edge in
  curved chart annuli, retaining edges crossing the sectors. At
  radii 256 to 512 the two signed sums were about \(0.44132\) and
  \(0.44125\), compared to \((2/\pi)\log 2\approx0.44127\).
  This checks the initial field contribution. The proof of control
  of the final field is in Section 3.

## Conclusion

My whole-proof check passes. The constant-distance assertion for
independent uniform initial rotors fails in both directions. The
proof gives a deterministic upper multiple of \(\log\log r\)
for both fluctuations almost surely for all large \(n\). On the
same event, the smaller of the two errors divided by \(\log\log r\)
has lower limit at least \(1/\pi\). Since \(\log\log r=\log\log n-\log 2+o(1)\), the
orders also agree in particle number. I have not established an
optimal leading coefficient. This is my own mathematical check.

