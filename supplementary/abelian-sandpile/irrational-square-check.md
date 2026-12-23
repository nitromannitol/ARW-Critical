# irrational-square: referee report

This report was written by an AI model. No person has checked the proof.

The source of [irrational-square.tex](irrational-square.tex) that was checked has SHA-256 `46aac876ed586bfa569118a1bc0edfdf250ad8901eed361421d33a99e17547ea`. The file here has SHA-256 `98508d6ac4d59a591ab0ce5e6b17fba2a9287e4f54044fe11f1a9b054dee0ee6`. It differs from the checked source by three comment lines at the top, the label on every page, the notice on page 1, the section "Provenance of this text", the empty author field and the document data. In addition: the one bibliography entry, an unposted note, and the words that pointed to it are removed. The report names no checksum of the file it read. The version above is identified by the line numbers the report cites, which match it. The report follows in full; links to files that are not in this repository are plain words, and file names that are not links are of files that are not in this repository.

---

# Referee report on *Boundary growth without physical recurrence on the square lattice*

## Verdict

**PROVED**

Theorem 1 gives a negative answer to OPEN problem 1. The matrix in §1 is admitted and is approached by excluded matrices. For **every** witness at that matrix the proof constructs a finite lowering with the specified drop. I found no failing inference.

## Match to the question

The question in `sources/OPEN.md`, lines 3–5, agrees with `sources/OPEN-1.md`, lines 1–3. It quantifies over every allowed cover with its weights and caps and every boundary matrix for that rule. It asks for **some** capped integer witness with no nonzero finite lowering. One allowed rule and one boundary matrix for which **all** witnesses can be lowered suffice to refute it.

* **Rule.** In the conventions of `sources/RESULTS.md`, lines 18–24, the single type has four slots back to itself with displacements $\pm e_1,\pm e_2$, weights one and cap zero (TeX 41–48). All sites communicate by directed coordinate steps. The rule is translation invariant, $\pi=1$, $b=\bar b=0$, and the normalized corrector is zero. Thus $L=\Delta$ with the displayed sign.
* **Growth.** A01 (lines 30–32) and `sources/README.md`, lines 3–5, require an integer $u$ with $Lu\le c$ and two-sided error $u(x)-x^TAx/2=o(|x|^2)$ uniformly as $|x|\to\infty$. There is just one type. TeX 48–50 uses precisely this set in the real symmetric matrices. No periodicity of $u$, bound on its negative Laplacian, or linear error estimate for an arbitrary witness is imposed.
* **Lowering.** The whole-cover comparison in `sources/RESULTS.md`, lines 124–126, agrees with TeX 51–59. The difference $u-u'$ must be nonnegative, nonzero, integer and finitely supported, with $u'$ capped. Such a change automatically preserves growth. Theorem 1 allows every site and every integer $N\ge1$ after $u$ is given. The lowering may depend on all three choices. Taking $N=1$ at the origin alone suffices.
* **Location.** For $r=(1,\sqrt2)^T$, $n=r/\sqrt3$ and $\lambda=1/2$, the matrix is $-rr^T/6$ as stated. Adding $t rr^T$ changes $\lambda$ to $1/2-3t$, still in $(0,1)$ for $|t|<1/6$. Proposition 3 thus gives the required relative interior (OPEN lines 17–24). More generally $n\cdot v=0$ for a nonzero integer $v$ would put its integer quarter-turn on $\mathbb R n$. Thus $Av$ is nonzero on that line and cannot be rational, since denominators could be cleared. This checks the remaining case independently of the earlier positive results.

## Proof audit

All line numbers below refer to `irrational-square.tex`. Equation numbers agree with the PDF.

### §2, equations (1)–(2) and Lemma 2 (82–127)

For $|y|\le M$ the expression in (1) is at most $C+M|x|-(1-\kappa)|x|^2/2$, uniformly below the competitor $g(0)$ outside a ball. This gives attainment and local finiteness. Completing the square gives $H_0(y)=q(y)-\operatorname{dist}(y,\mathbb Z^2)^2/2$ and (2). Both maxima in (1) are locally finite maxima of affine functions, so their difference is continuous and locally piecewise affine.

For a maximizer $x$ at an off-grid $y$ with nearest lattice point $k$, comparison with the neighbor gives
$$
g(x+\sigma e_i)-g(x)\le \sigma(x_i-k_i)+\tfrac12-\sigma(y_i-k_i), \qquad \sigma=\pm1.
$$
The last two terms together lie strictly between zero and one. Integrality gives exactly the stated rounded bound. The four slacks are nonnegative with sum $-\Delta g(x)\le0$, so each vanishes.

Along a generic segment local finiteness permits one fixed active $x$ on a final interval before a crossing, even with ties. At $y_i=k_i+\sigma/2$ the unrounded bound equals the rounded one, so $x+\sigma e_i$ ties there. Its line slope is $x\cdot a+|a_i|$, a lower bound on the right derivative of $H_g$. The left derivative is $x\cdot a$. This covers extra simultaneous ties in $H_g$. The jump for $H_0$ is exactly $|a_i|$. Between crossings subtracting the affine $H_0$ preserves convexity, so no slope decreases. Small endpoint perturbations in the open convex domain avoid grid vertices and tangencies (only finitely many grid lines nearby). Continuity passes the segment inequality to the limit. On a full-dimensional common cell the gradient is $x-k$, and every open affine piece contains such a subcell.

### §2, Proposition 3 (129–158)

The error in replacing $j s_x-j^2/(2\lambda)$ by the integer affine competitor is at most $|x|/\sqrt2+1$ with nearest-coordinate rounding. The former expression equals
$$
\lambda s_x^2/2-(j-\lambda s_x)^2/(2\lambda).
$$
It tends to $-\infty$ for fixed $x$ as $|j|\to\infty$. The nearest integer to $\lambda s_x$ loses at most $1/(8\lambda)$. These bounds give both sides of the claimed growth. At a center the maximizing affine function is harmonic and at most the maximum at every neighbor. Thus $\Delta w\ge0$ and $-w$ witnesses admission.

For a witness at $A+\varepsilon I$, negation gives an integer subharmonic $g$. Absorb its error into $\varepsilon |x|^2/4+C$, giving line 147 and the bound required by Lemma 2 with $\kappa=\lambda<1$. Dropping $-\varepsilon s_x^2/4$ is valid. The minimum of $\varepsilon t_x^2/4+(t_x-T)^2/2$ over real $t_x$ occurs at $2T/(2+\varepsilon)$ and equals $\varepsilon T^2/[2(2+\varepsilon)]$. The distance correction in (2) is at most $1/4$. Convexity on the whole plane would force $2F_g(0)\le F_g(Te)+F_g(-Te)$, impossible as $T\to\infty$. Exclusion for arbitrarily small positive $\varepsilon$, together with admission, proves boundary membership without any closure theorem.

### §3, Lemma 4, splitting the path (163–210)

The kernel of $z\mapsto t_z$ is $\mathbb R n$, so lattice projections are distinct. In particular no edge is level. On path vertices (3) and $v\le0$ imply $(s_x/|x|)^2\to0$ since $\lambda>0$. Hence $t_x/|x|\to1$ under the lemma's orientation. Unit-length interpolation preserves $s_z=o(t_z)$.

A positive site cannot be a path vertex. Its level misses all path vertices, and there are finitely many crossings since the tail stays above it. For a level above $h$, the full count is odd because the path starts below that level and eventually stays above it. For two adjacent positive sites above $h$, their edge stays above $h$ and is disjoint from the path since square-grid edges can meet only at common vertices or by coinciding. Only finitely many path edges meet the swept band of levels. Between vertex events a crossing could change its inclusion only by meeting the moving endpoint. At a vertex to its left, one crossing is exchanged for one, or two are born or lost. A vertex to its right contributes no change. The initial endpoint is below the band. This proves parity invariance without assuming a monotone path.

For (4), at $t_x>h+1$ all neighbors are above $h$. A retained center keeps all positive neighbors and replaces nonpositive values by zero. A zero center has only nonnegative neighbors. For (5), the tail estimate and a bounded initial polygonal arc give $|s|\le C_\eta+\eta t$ at every crossing above $h$. To the far left the count is zero, to the far right odd. This gives exactly the lower bound on $\sigma s_x$ for each label.

### §3, localization and the ray limit (212–222, 275–328)

Each of $v_+,v_-,v_0$ is integer, nonnegative and bounded above by $\lambda s_x^2/2$ plus the absolute error in (3). All satisfy the quadratic bound for any fixed $\lambda<\kappa<1$ after adjusting $C$. A nearest site gives at least $-1/4$ before the distance correction. Dropping $-q(y)$ and using $|y|\le\sqrt{1+b^2}\,t$ gives lines 279–280. Dividing by $t^2$ for $t\ge1$ bounds $|x|/t$ by a fixed $K$ at **every** maximizer. On that range the normalized error is at most $\varepsilon K^2+C_\varepsilon/t^2$. Taking the upper limit first and then $\varepsilon\downarrow0$ justifies uniformity even for bounded $x$.

In (6) the transverse terms equal
$$
-\frac{1-\lambda}{2}\left(s_x-\frac{s}{1-\lambda}\right)^2
+\frac{\lambda s^2}{2(1-\lambda)}.
$$
For $t_x\le h+1$ and $t>h+1$ the resulting upper bound is
$$
-\tfrac12\left(1-\frac{\lambda b^2}{1-\lambda}\right)t^2+O(t)+o(t^2).
$$
Choosing $0<b<\sqrt{(1-\lambda)/\lambda}$ makes the leading coefficient negative, so one $T_0$ excludes all these sites for all three functions. The cone truncated at $T_0$ is open and convex. Thus (4) supplies precisely the local hypothesis of Lemma 2 for both cuts. For (7), a maximizing site for $v_0$ lies above the cut and realizes its value in at least one side. Both sides are everywhere bounded by $v_0$, and $v\le v_0$. The common correction in (2) preserves these comparisons.

For (8), fix $0<d<b$. Along hypothetical positive maximizers on the opposite ray,
$$
0\le \frac{(-\sigma s_x)_+}{t}\le C_\eta/t+\eta K
$$
by (5). Taking the upper limit and then sending $\eta$ to zero controls the **positive part** of $s s_x=-\sigma dt s_x$ by $o(t^2)$. The first line of (6) retains $-d^2t^2/2$, contradicting the nearest-site bound. A maximizer with site value zero gives at most $-\operatorname{dist}(y,\mathbb Z^2)^2/2$ before correction, and nonnegativity gives the reverse bound. Thus the transform is exactly zero there.

A supporting plane exists at every point here. Indeed an open affine piece of a convex function supports throughout its convex domain by the segment inequality from an interior point of the piece. Local finiteness and continuity give a touching piece by closure even at a crease. Fix **one** such plane $p\cdot y+c$ on $D$. For each fixed $d$, (8) yields $t p\cdot(e-\sigma dn)+c\le0$ eventually. Divide by $t$, let $t\to\infty$, then let $d\downarrow0$. No uniform threshold in $d$ is needed. Hence $p\cdot e\le0$. At $Te$ this gives the inequality in lines 324–325 because $T'-T<0$. Fixing $T'>T_0$ in (7) gives the asserted upper bound.

### §4, choice of slope and finite lowering (333–382)

Proposition 3 applies to the stated unit vector and $0<\lambda<1$. For arbitrary $u$ of this growth, $w=-u$ is integer subharmonic and satisfies (3), hence the global quadratic bound with $\lambda<\kappa<1$. Lemma 2 applies on $\mathbb R^2$. At a site $x$ nearest $Rn$ the penalty and correction in (2) cancel. Since $s_x=R+O(1)$ and $|x|=R+O(1)$, the lower bound at line 340 follows. A single gradient on all open pieces would make $F_w$ affine by continuity along generic segments, contradicting this quadratic lower bound.

The two distinct integer gradients have distinct projections by injectivity. Write $e=(\alpha,\beta)$. Both coordinates are nonzero with irrational ratio, since otherwise $n$ would be parallel to an integer vector. Among $M+1$ fractional parts of multiples of $\alpha/\beta$, two fall in the same one of $M$ equal bins. Subtraction and multiplication by $\beta$ give a nonzero integer combination of magnitude at most $|\beta|/M$. Its multiples meet the desired open interval once this magnitude is smaller than the interval length. This yields a single $m$ independent of $k$.

For each integer $k$, subtracting $m\cdot x+k$ preserves integrality, subharmonicity and (3). In (1) it shifts the argument by $-m$ and subtracts $k$. The distance term in $H_0$ is invariant under this lattice translation, giving $H_0(y-m)-H_0(y)=-m\cdot y+q(m)$. Thus each global support $p_i\cdot y+c_i$ for $F_w$ gives the lower bound
$$
F_v(Te)\ge T(p_i-m)\cdot e+c_i-p_i\cdot m+q(m)-k .
$$
The positive slope forces divergence at $+\infty$, the negative one at $-\infty$, for each fixed $k$.

An infinite component contains simple paths of unbounded length from a fixed root because balls are finite. Successively choosing a next edge allowing arbitrarily long simple continuations works by finite branching. The resulting simple ray escapes every finite ball. As in §3, $s_x/|x|\to0$, so $|t_x|\to\infty$ and increments of magnitude at most one prevent further sign changes. Lemma 4 now applies with $e$ or $-e$ to this path in $\{v\le0\}$, contradicting the corresponding divergence. This proves finiteness for every $k$.

With $k=w(x_0)-m\cdot x_0+N-1$, one has $v(x_0)=1-N\le0$, including equality for $N=1$. Every site outside its component $S$ adjacent to $S$ has integer value at least one, since otherwise it would belong to $S$. After setting $v'=1$ throughout $S$, every neighbor of each modified center is at least one. Outside, only neighbor values can increase. Thus $\Delta v'\ge0$ everywhere. Subtracting the affine term from $-v'$ gives a capped integer $u'$ with $u-u'=v'-v$, positive exactly on finite $S$ and equal to $N$ at $x_0$.

### Scope (384–397)

Equal outgoing weights within each opposite pair preserve affine harmonicity. In Lemma 2 the weighted sum of the rounded bounds is zero and every weight is positive, so every slack still vanishes. The maximum, cutting and replacement comparisons use only positive neighbor weights. The geometry is unchanged. Arbitrary such site weights need not be periodic, but the argument also works for that broader rule. The example itself has constant weights. On the unit grid $x_1(x_1-1)/2$ is integer even for negative $x_1$, with horizontal second difference one and vertical second difference zero. Adding $c$ times this function shifts the cap by $c$ and the matrix by $c e_1e_1^T$, with only a linear remainder. The inverse subtracts it, so boundaries translate and lowering differences are unchanged. No endpoint assertion is needed.

## Sources and issues

* **Minor — availability of reference [1].** The only external citation is at lines 93–95, with locator §§1–3 of *The full tight integer-apex cone for nearest-neighbor coordinate pairs* (400–403). The named Markdown file is absent. `sources/RESULTS.md`, P18, lines 206–210, repeats the attribution and links to the same file. I cannot verify what those sections contain. The citation credits the method. No mathematical assertion has to be imported from it. The precise result needed is local convexity of $H_g-H_0$ and integrality of its open-piece gradients under the bounds and maximizer hypothesis above. Lemma 2 proves both in full. Its uses in Proposition 3, Lemma 4, §4 and the weighted remark are checked above. Supplying the note would make the attribution checkable.
* **Minor — wording of the parity argument.** At lines 193–195 the change by two at a turn refers to counts just before and after passing a vertex on the counted half-line. A turn beyond the moving endpoint changes the count by zero. At the exact turning level a tangency can count as a single intersection. Only the one-sided counts matter, since the two sites being compared are off all vertex levels. Stating this explicitly would remove the ambiguity.

I found no serious or fatal issue. No earlier classification, recurrence criterion, or claim of verification in the supplied materials is needed for the proof.

## Coverage

I checked the mathematical text line by line from the abstract through the scope remarks, including equations (1)–(8), the example and both extensions. I compared the five PDF pages via text extraction with the TeX and checked Figure 1's signs and ray directions from its drawing commands. The three plotted crossings at level 2.10 occur at approximately $-1.485,-0.260,0.965$, as marked. I skimmed the typesetting code. I compared OPEN §1 with its standalone copy and checked the conventions, A01 and the physical-height definition directly. I checked the README’s growth convention and skimmed the other project summaries for context. I did not review the unrelated open problems, audit the earlier classification papers, or use the Lean formalization as evidence.
