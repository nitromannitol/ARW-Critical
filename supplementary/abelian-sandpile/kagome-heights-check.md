# kagome-heights: check of the text

This report is by an AI model. No person has checked the proof.

[kagome-heights.tex](kagome-heights.tex): source that was reviewed `44671a5df28cc53a46131eacbc006ab1adb277cddb79f8bf4c5f2e26bf01ba5f`, file here `5bb4b176f27df37a34795f43d329af37b13784428a6fa5e8bc681f15ea6353da`. Line numbers in the report refer to the source.

The file here differs from that source as described in its section "Provenance of this text". No theorem and no step of a proof is changed.

Links in the report to files that are not in this repository are removed. Nothing else is changed in its wording, except that lines naming private folders are left out.

---

## Report of the referee (GPT-6.3 Astra), 27 December 2026

## Referee report on *Directional dependence of minimal-height correlations on the kagome lattice*

**Overall verdict — CORRECT. No mathematical repair is required.** I recommend accepting the counterexample to C8. The kagome minimal pair has a nonzero fourth angular harmonic at order $r^{-4}$. The coefficient stays strictly negative. Two fixed rays on the same sublattice give different limits, and changing the second type on a single ray also changes the limit. The separate local proof gives another valid contradiction to a common strictly negative coefficient.

I reviewed the frozen counterexample.tex, SHA-256 `44671a5df28cc53a46131eacbc006ab1adb277cddb79f8bf4c5f2e26bf01ba5f`. It matches both the brief and the supplied checksum. Line numbers below refer to this file. I read Ahmed's original question and the primary papers first, recorded an independent calculation before opening the TeX, and consulted no prior verdict. I use the TeX notation in this report.

### What fails in C8

Ahmed Bou-Rabee's *Mathematical tests of predictions from the physics literature*, section C (line 154) and C8 (lines 213–223), uses the wired recurrent law. First take the infinite-volume limit at fixed sites. Then take Euclidean separation $r\to\infty$ with unit bond length, fixed ordered sublattices and one-based heights. The ranges are $1,\dots,4$ on square and kagome and $1,\dots,3$ on honeycomb. In particular $C_{11}$ is a covariance of **minimal** indicators, with zero powers of $\log r$.

Take the unit vectors $u,v$ at angles $0,\pi/3$. With $T=2\mathbb Z u+2\mathbb Z v$, the site types are $A=T$, $B=T+u$ and $C=T+v$. The only possible unit steps in the ambient triangular grid are $\pm u,\pm v,\pm(v-u)$. Omitting the fourth parity class $T+u+v$ leaves exactly the kagome bonds. Write $\theta$ for the direction of $y-x$ from $u$ and set
$$
\alpha_A=\pi/6,\qquad \alpha_B=5\pi/6,\qquad \alpha_C=\pi/2
\quad (\bmod\,\pi).
$$
My result for types $i,j$ is
$$
\begin{aligned}
a&=\frac1{36}+\frac{\sqrt3}{6\pi},\qquad
s=(1/2+2a)^{-1},\qquad
p=\frac{(1/2+2a)(1-2a)}8,\qquad F=\frac{p^2}{3\pi^2},\\
r^4 C_{11}(x,y)
&=-\frac F2\left[(6+s)^2+(6-s)^2
\cos(4\theta-2\alpha_i-2\alpha_j)\right]+O(r^{-1}).
\end{aligned}
$$
The constant and cosine coefficients are approximately $-0.004511458514$ and $-0.001802451372$. The bracket divided by two ranges from $12s$ to $36+s^2$. This proves the power and strict negativity uniformly, including along changing directions. It gives a limit for a convergent angle, with the displayed dependence on the two types.

| $x=0$, second site | Types | Actual $r$ | Limit of $r^4 C_{11}$ |
|---|---|---|---|
| $2n(u+v)$ | AA | $2\sqrt3\,n$ | $-F(36+s^2)\simeq-0.006313910$ |
| $2nu$ | AA | $2n$ | $-F[36+s^2-\tfrac34(6-s)^2]\simeq-0.003610233$ |
| $(2n+1)u$ | AB | $2n+1$ | $-F(36+s^2)\simeq-0.006313910$ |

The second limit exceeds the first by $3F(6-s)^2/4>0$. Interleaving those sequences still has $r\to\infty$ with types AA and yields no limit. Rows two and three keep the direction fixed. Thus the kagome matrix required by C8 does not exist. This disproves the conjunction for the three lattices.

The square and honeycomb minimal coefficients are respectively $-\tfrac12[2(\pi-2)/\pi^3]^2$ and $-3/(32\pi^2)$, independent of direction and type. The manuscript makes no proof claim for the powers $\log r$ and $(\log r)^2$ when one and two labels exceed one. For a minimal index the identity $A_{ab}A_{11}=A_{a1}A_{1b}$ is tautological whenever those entries exist. For two nonminimal indices it is a separate constraint. Its status for a directional or averaged matrix, and the full square and honeycomb assertions individually, remain outside this counterexample.

### Itemized verdicts

Each verdict covers both the statement in context and the proof.

| Item and TeX lines | Verdict | Decisive check |
|---|---|---|
| Theorem 1, 38–64 and 212–220 | **CORRECT** | The long axes and the three actual site sequences give squared sines $0,3/4,0$. |
| Lemma 2, 66–87 | **CORRECT** | Deleting independent marked sites gives the required bijection. A star contributes a Gram factor $1/d$. |
| Lemma 3, 89–134 | **CORRECT** | The dipole solution has integrable Fourier transform and vanishes at infinity. After contraction, the remainder is a smooth term plus an error of order one in frequency. |
| Lemma 4, 136–193 | **CORRECT** | The three local spectra, Green differences, probabilities and responses agree with direct calculation. |
| Proposition 5, 195–210 | **CORRECT** | The Schur determinant starts with a negative squared norm. The first omitted covariance error is $O(r^{-5})$. |
| Lemma 6, 222–240 | **CORRECT** | The energy bounds imply positivity and the strict inequality needed to invert the last matrix. |
| Lemma 7, 242–252 | **CORRECT** | Eliminating the two triangle sums gives the triangular six-neighbor equation locally. |
| Proposition 8, 254–282 | **CORRECT** | Equal norms force translation invariance. Polarization on the zero-sum planes justifies applying the matrix $W$ twice. |

### First proof and independent coefficient calculation

#### Lemma 2. Finite-volume probabilities

The scope is a finite wired box, with distinct pairwise nonadjacent interior marks of common degree $d$. Sink edges count with multiplicity. The identity also allows different marked sites to share an unmarked neighbor.

[Járai v3](https://arxiv.org/pdf/1401.0354v3), Theorem 2.11(i) and §2.3 give the recurrent count and the uniform law. Definition 4.1, Lemma 4.2 and Exercise 4.5 in §4.1 use $\eta\geq\deg_U$ at some vertex of each nonempty $U$. With $h=\eta+1$ this is exactly $h>\deg_U$. Lemma 4.2 alone supplies necessity. The induction at line 82 supplies the count needed for sufficiency even without relying on the exercise. Deleting one sink edge accounts for $h_z<\deg(z)$, while the maximum label burns $z$ first and gives the principal cofactor. Both base cases are right. A component cut off from the sink fails its full-set test and gives a zero determinant.

For remaining vertices let $m_z$ count incident edges into the marks. In the test on $U$ enlarged by all its marked neighbors, none of those neighbors can witness the strict inequality. A witness in $U$ therefore satisfies $h_z-m_z>\deg_U(z)$. Singletons give positivity, and the degree reduction gives stability. Conversely a witness for the remaining part of a test set still works after restoring heights, since the set contains at most $m_z$ marked neighbors of $z$. A test entirely on the marks passes by independence.

Restoring one arbitrary incident edge per mark adds leaves. Their unit diagonal pivots undo the degree increments at their neighbors, including repeated increments at a common neighbor. For the incidence matrix $Q$ of the other edges the ratio is
$$
\frac{\det(L-QQ^{\mathsf T})}{\det L}
=\det(I-Q^{\mathsf T}L^{-1}Q).
$$
This is an **avoidance** minor. In [Járai §5.1](https://arxiv.org/pdf/1401.0354v3#page=29) the inclusion kernel is called $Y_G$ and its complement $K_G$. They correspond to $K,D$ respectively in the TeX. No random choice of parent, extra multiplicity or identification with the leaf event under an arbitrary burning order is needed.

For each star $\sum b_e=L\delta_z$ gives $D\mathbf1_z=0$ by nonadjacency. On projecting the retained $d-1$ coordinate vectors to $\mathbf1^\perp$, their Gram determinant is $\det(I_{d-1}-\mathbf1\mathbf1^{\mathsf T}/d)=1/d$. The determinant of the restriction uses orthonormal coordinates. Multiplying these factors proves (1), including the singular case.

#### Lemma 3. The wired Green differences

This assertion concerns the three displayed embeddings. The small-frequency hypotheses used here would require checking on any other periodic graph. In physical coordinates the edge quadratic form in lines 107–111 is correct. A zero-energy Bloch wave is constant on a connected graph, so there are no additional poles modulo the reciprocal lattice. The inverse Fourier measure is $V\,dk/(2\pi)^2$.

Write $P=\mathbf1\mathbf1^{\mathsf T}/m$. The embedding is harmonic at every site. The total second moment **per cell**, summing unoriented edges once, is $(md/4)I$. On kagome the three unit directions $u,v,v-u$ each occur twice. A single kagome star has unequal principal second moments. This distinction is critical. The scalar block is $c|k|^2+O(|k|^4)$, $c=d/4$, and each mixing block is $O(|k|^2)$. Inverting the analytic complementary block and then the scalar Schur complement proves the expansion in lines 113–117. In particular after subtracting the pole, the complementary diagonal block equals its value at zero plus $O(|k|)$, while the other blocks are bounded with smooth polar dependence.

For a fixed dipole, $P\widehat b_f=O(|k|)$. Thus $L(k)^{-1}\widehat b_f=O(|k|^{-1})$ is locally integrable in two dimensions. Its inverse transform solves the required equation and tends to zero. Extend the wired solution by zero outside. The maximum principle bounds its difference from the plane solution inside by the exterior boundary supremum of the plane solution. This proves convergence for fixed edges along any exhaustion, with no use of absolute pointwise Green values on a recurrent lattice.

After factoring the physical phase, the pole contributes
$$
\frac{(1-e^{ik\cdot w})(1-e^{-ik\cdot z})}{mc|k|^2}
=\frac{(k\cdot w)(k\cdot z)}{mc|k|^2}+O(|k|).
$$
For the remaining blocks, the complementary diagonal contributes a constant at zero. Each other block has at least one incidence projection vanishing there. Subtract the constant with a cutoff equal to one near zero. Polar smoothness gives derivative bounds $O(|k|^{1-|\gamma|})$ on the error. Mere boundedness before contraction would have been insufficient. Away from zero the periodic cell gauge in line 125 removes the possible boundary terms from physical phases. On a dyadic annulus of radius $t$, area $O(t^2)$ times amplitude $O(t)$ and integration by parts give $O_N(t^3(1+rt)^{-N})$. Splitting at $1/r$ gives $O(r^{-3})$ for $N>3$, uniformly in angle. There are finitely many site and bond types.

For the sign, replace the cutoff on the leading multiplier by $e^{-|k|^2}$. Their difference times $k_i k_j/|k|^2$ is smooth and rapidly decreasing. With $b=r^2/4$ the differentiated heat integral in lines 127–133 equals
$$
\frac{\delta_{ij}(1-e^{-b})-2n_i n_j[1-(1+b)e^{-b}]}{2\pi r^2}.
$$
Absolute integration after the two derivatives is justified by $\int_1^\infty O(t^{-2})\,dt<\infty$. The multiplier $k_i k_j$ implements the **negative** spatial second derivative. The cell areas $1,3\sqrt3/2,2\sqrt3$ and site counts $1,2,3$ give $\kappa=V/(2\pi mc)$ equal to $1/(2\pi),\sqrt3/(2\pi),1/(\sqrt3\pi)$ in square, honeycomb, kagome order. Thus the leading edge kernel is $\kappa w^{\mathsf T}H_n z/r^2$ for $n=(y-x)/r$ and $H_n=I-2nn^{\mathsf T}$.

**Separate normalization check.** View kagome sites as honeycomb edge midpoints. Let $B$ be the unsigned incidence between triangle centers and these edges. Then $L_K=6I-B^*B$ and $L_H=6I-BB^*$. At nonzero frequency,
$$
L_K^{-1}=\tfrac16(I+B^*L_H^{-1}B).
$$
The identity term vanishes between disjoint bonds. Applying $B$ to a kagome dipole cancels the shared center and gives a difference between two centers displaced by twice the original vector, since the kagome sites are midpoints. Such a difference is also a sum along a bounded path. The honeycomb edge length here is $2/\sqrt3$. Under uniform rescaling, its area and the quadratic dispersion coefficient both scale by length squared, leaving $\kappa_H$ unchanged. This gives $\kappa_K=(4/6)\kappa_H$ as above.

#### Lemma 4. Local entries and eigenvalues

Edge transitivity applies to all three lattices. For kagome use translations, rotations about triangle centers and the half-turn about a vertex. The finite boxes need not share these symmetries, since the limit is exhaustion independent. Summing the diagonal transfer entries over unoriented cell edges integrates $\operatorname{tr}(L(k)^{-1}L(k))=m$ with normalized measure. This yields $2/d$ per edge. Row sums on a full star are one. Nonnegativity on that star follows by applying the maximum principle to a dipole with positive pole at the center. The finite sink is also harmonic if restored, since the two charges sum to zero. Polarizing two edges from the center with endpoints $i,j$ gives $2/d-R(i,j)/2$.

Let $X_x$ have the outgoing bond vectors as rows. Its columns have sum zero. With $D_x$ the one-star restriction of $I-K$ to the mean-zero space, the quantities to check are $p_x=\det(D_x)/d$ and $M_x=X_x^{\mathsf T}D_x^{-1}X_x$.

**Kagome.** For order $u,v,-u,-v$, triangle neighbors have transfer entry $1/4$. The two other off-diagonal values are $a$ for opposite edges and $b=1/4-a$ for the other pair, both nonnegative. Acting on the three sign vectors of (3) gives eigenvalues of the restricted complement
$$
\frac12,\qquad \frac12+2a,\qquad \frac12+2b=1-2a .
$$
In axes $(u+v)/\sqrt3,u-v$, the columns of $X$ are $\sqrt3$ times the first normalized vector and once the second. Hence the response has eigenvalues $6,s$, and $p=\det D_x/4$ as stated. Already $1\le s\le2$ rules out isotropy.

Here is my integral evaluation. Put $t=2k\cdot u$, $q=2k\cdot v$ and
$A=1-\cos t$, $B=1-\cos q$, $C=1-\cos(t-q)$, $J=A+B+C$ just for this calculation. The physical symbol has diagonal 4, with upper entries $-2\cos(t/2),-2\cos(q/2),-2\cos((t-q)/2)$. Its determinant is $12J$ and the $BB$ cofactor for the **site type** is $16-4\cos^2(q/2)=12+2B$. The opposite neighbors have that same type, at separation $2u$. With normalized torus mean $\langle\cdot\rangle$,
$$
a=\frac12-\frac12R(u,-u)
=\frac12-\left\langle\frac{A(1+B/6)}{J}\right\rangle
=\frac{1+\langle A^2/J\rangle}{12}.
$$
Here torus automorphisms permute $A,B,C$, so $\langle A/J\rangle=1/3$ and $\langle A^2/J\rangle+2\langle AB/J\rangle=1$. For fixed $t\ne0$, the $q$-average of $1/J$ is $1/\sqrt{A(6+A)}$. Symmetry under $q\mapsto t-q$ also gives the manuscript's $q$-average of $B/J$ as $(1-\sqrt{A/(6+A)})/2$. Thus
$$
\left\langle A^2/J\right\rangle
=\frac4\pi\int_0^1\frac{1-z^2}{\sqrt{4-z^2}}\,dz
=\frac4\pi\int_0^{\pi/6}(1-4\sin^2 h)\,dh
=\frac{2\sqrt3}{\pi}-\frac23.
$$
This gives exactly $a$ above. The resulting $p$ expands to
$85/1296+7\sqrt3/(432\pi)-1/(24\pi^2)\simeq0.070298273832694$.
Both the opposite half-resistance $1/2-a$ and the other half-resistance $1/2-b$ match the negatives of the corresponding relative Green entries in [Liu et al. v1, (37)–(40)](https://arxiv.org/pdf/2609.10352v1#page=19).

**Square.** The map $(z,h)\mapsto(z+h,z-h)$ is a two-to-one torus map preserving normalized averages. The numerator becomes $2\sin^2 z$ and the denominator $4(1-\cos z\cos h)$. Integration in $h$ gives $|\sin z|/2$ almost everywhere, with mean $1/\pi$. The perpendicular and opposite transfers are $1/2-1/\pi$ and $2/\pi-1/2$. The restricted eigenvalues are $2/\pi,2/\pi,2-4/\pi$, all positive. The two odd modes give $M=\pi I$, and dividing the determinant by four gives $2(\pi-2)/\pi^3$.

**Honeycomb.** The threefold site symmetry and row sums give diagonal $2/3$ and off-diagonal $1/6$. Thus $D_x=I/2$ on the two-dimensional space, $p=1/12$, and $X^{\mathsf T}X=3I/2$ yields $M=3I$ on either type.

#### Proposition 5 and Theorem 1. From two stars to angles

For sufficiently distant sites the stars satisfy Lemma 2. First take their fixed-site wired limit. The cross block $E$ of $K$ has zero sums in both directions, so the restricted complement has diagonal blocks $D_x,D_y$ and cross blocks $-E,-E^{\mathsf T}$. Its Schur complement gives
$$
C_{11}=p_xp_y[\det(I-Z)-1],\qquad
Z=D_y^{-1}E^{\mathsf T}D_x^{-1}E.
$$
Here $Z=O(r^{-4})$. The determinant correction beyond $-\operatorname{tr}Z$ is $O(r^{-8})$. Substituting $E=\kappa r^{-2}X_xH_nX_y^{\mathsf T}+O(r^{-3})$ costs $O(r^{-5})$ in the covariance from the mixed terms. Cycling the trace gives (4) with no factor of two,
$$
r^4 C_{11}=-p_xp_y\kappa^2\operatorname{tr}(M_xH_nM_yH_n)+O(r^{-1}).
$$
The trace equals $\|M_x^{1/2}H_n M_y^{1/2}\|_F^2>0$ by positive definiteness and invertibility of the reflection. The scalar cases use $\operatorname{tr}(H_n^2)=2$ and give the constants stated above.

The reflection sends the line of angle $\beta$ to $2\theta-\beta$ modulo $\pi$. Expanding $M_i=sI+(6-s)P_{\alpha_i}$, for orthogonal projection $P_{\alpha_i}$ onto the bisector, gives
$$
2s^2+2s(6-s)+(6-s)^2\cos^2(2\theta-\alpha_i-\alpha_j).
$$
This is (5) and gives the cosine form at the beginning of the report. The cell triangle has bisector directions $u+v,v-2u,u-2v$ at $A,B,C$. The three squared sines in the TeX are therefore correct. Averaging the trace over an angle period gives $(6+s)^2/2$. Equally weighting the second type at a fixed limiting angle gives the same cancellation by the three cube roots of unity. This last statement is about the angular functions. It requires no single exact ray containing all three types and makes no assertion about finite radial bins.


### Second proof by local averaging

#### Lemma 6. Energy and decay

Completing the square proves the variational formula. If $h=\sum c_e b_e$ has finite support as an edge combination, $|h^{\mathsf T}g|\le\|c\|_2\sqrt{\mathcal E(g)}$ for one orientation per edge. Thus the supremum is bounded by $\|c\|_2^2$. Exhaustions give the same supremum over finitely supported potentials. Polarization gives the transfer limit. In a box, summing over all edges once, including the labeled sink edges, gives $\sum_f K(e,f)^2=K(e,e)$. First restricting to a finite set of original edges and then exhausting gives $\sum_f K(e,f)^2\le R$. This suffices for decay with one edge fixed.

The trial voltages $\pm1/5$ cost $(4+6)/25=2/5$ and earn $4/5$ in the linear term. For the reverse bound the direct edge and the remainders of its incident triangle and hexagon are edge-disjoint paths of lengths $1,2,5$. The energy is at least $17t^2/10$ at voltage difference $t$. Maximizing gives $R\le10/17$. These bounds use no explicit Green values.

The diagonal, within-triangle and remaining entries are $R,R/2,a,b$, with $a+b=1-3R/2$. Acting on (3) gives $d_1=2-3R\ge4/17$, $d_2=R+2a\ge2/5$, $d_3=R+2b\ge2/5$. Hence $3d_2-d_1\ge6R-2>0$. All conclusions used later follow.

#### Lemma 7. Local triangular harmonicity

The two triangles through $A_t$ have sums $U_t,V_t$. Through $B_t,C_t$ the second sums are $V_{t+i},V_{t+j}$. Each pair counts its vertex twice, which explains the factor 6. In shift notation let $S=1+T_i+T_j$, with $T_i$ translation by $i$. Summation gives $3U=SV$ and $3V=S^*U$. Now $SS^*=S^*S$ equals three times the identity plus the six shifts by $\pm i,\pm j,\pm(i-j)$. Substitution yields the claimed averaging for both sums and then for each component. All these are finite identities, valid wherever every harmonicity equation used lies in the neighborhood. No global boundedness is needed.

#### Proposition 8. The common-limit contradiction

The hypothesis quantifies over **all fixed** $x,y$ in kagome. For each pair, $2nu$ is a cell translation, types stay fixed and $|2nu+y-x|/(2n)\to1$. C8 would give exactly this common limit. The contradiction specifically needs $L_0<0$.

1. Use only the exact determinant step of Proposition 5, available from Lemmas 2 and 6. In the notation of lines 261–266, $Q(E)=\|D_x^{-1/2}ED_y^{-1/2}\|_F^2$ on the mean-zero spaces. Lemma 6 gives $E_n\to0$. Thus $-C_{11}/p^2=Q(E_n)(1+O(Q(E_n)))$ implies $(2n)^4Q(E_n)\to -L_0/p^2>0$. Diagonal extraction works on the countable set of pairs, with only pairwise boundedness needed before extraction.
2. Keep the star order fixed under cell translations. At each finite $n$ a transfer entry as a function of the first edge is a potential difference, since finite cycle sums vanish. The potential is harmonic off the second edge's endpoints by the star sum. The same holds with the variables exchanged. For any fixed stencil the exceptions eventually leave it. Apply Lemma 7 to both endpoints of each difference and pass to the simultaneous limit. For translation of one site by a cell the inner product defining $Q$ stays the same. If $E$ is the average of its six translates $E_\ell$, then $\sum_\ell Q(E_\ell-E)=\sum_\ell Q(E_\ell)-6Q(E)=0$. This proves separate invariance.
3. With the other oriented edge fixed, reversal, zero sums around finite cycles and zero divergence persist in the scaled limit. Integrate along paths to obtain a harmonic potential. Its increment under a fixed cell translation is constant on the connected graph by invariance of all differences. A linear function on the plane matches the two primitive increments and is harmonic because the four outgoing vectors sum to zero. The residual periodic harmonic function is constant on the connected finite quotient. Therefore opposite outward values are negatives of each other in each variable.
4. Take the triangle array $Z$ of lines 272–281 with both its row and column sums zero. To check the two-sided use of $W$, let $A_i$ send a cyclic edge triple $z$ with zero sum to the star $(h,k,-h,-k)$ at the vertex opposite edge $i$. The two incident values are signed entries of $z$, and the opposite edge has square $(h-k)^2$. With $c_\ell=1/d_\ell$,
$$
(A_i z)^{\mathsf T}D_i^{-1}(A_i z)
=c_1(h+k)^2+c_2(h-k)^2
=\sum_e W_{ie}z_e^2,\qquad
W=2c_1\mathbf1\mathbf1^{\mathsf T}+(c_2-3c_1)I.
$$
Polarization gives the corresponding bilinear identity on the zero-sum plane. The block for vertices $i,j$ is $A_i Z A_j^{\mathsf T}$. Every column and row of $Z$ belongs to the relevant plane, so the two applications give $\sum_{e,f}W_{ie}W_{jf}Z_{ef}^2$. This justifies line 281 without requiring a diagonal identity on the whole three-dimensional space or symmetry of $Z$.

If the nine norms squared are all $q>0$, inversion forces $Z_{ef}^2=q/(3c_1+c_2)^2$ for every $e,f$. Indeed $W$ has eigenvalue $3c_1+c_2$ on constants and $c_2-3c_1<0$ on their complement. No row of three real entries of that common nonzero magnitude can sum to zero. This completes the second argument. It does not use the asymptotic estimates or the exact resistances of the first argument.


### Source and scope checks


- [Liu et al. v1](https://arxiv.org/pdf/2609.10352v1), §§2.3, 3.1–3.3, (8), (12)–(15), Tables 3, 5, 7–8 and §§5.3–6, use the same labels and unit lengths. Their field expansion predicts the factors underlying C8. Their numerical procedure bins displacements by radius and averages the kagome sublattices. Table 7 gives fits and Table 8 infers coefficients. The exact kagome calculation in §5.3.1 is for one site. Neither the fits nor the averaging identity at line 220 tests all fixed-type, fixed-ray limits.
- [Poncelet and Ruelle v2, §5.1](https://arxiv.org/pdf/1707.09296v2#page=22) give the square minimal pair in (5.3). Their (5.9), (5.11), (5.12) give the one-minimum log coefficients $-P_1^2/2$, $-(\pi-2)(8-\pi)/\pi^6$, $(\pi-2)(\pi+4)/\pi^6$ for the other heights $2,3,4$. Equation (5.10) is intermediate. These results are consistent with the scope claimed here.
- [Chiarini, Cipriani, Rapoport and Ruszel v1](https://arxiv.org/pdf/2309.08349v1), Theorem 1.2, Theorem 3.2(2) and Corollary 3.7, concern separated interior points under mesh refinement. Corollary 3.7 is hypercubic. The general-graph discussion in §5.2, especially Ingredient 3, highlights isotropic vertex neighborhoods. A kagome star has second moments $3,1$ along its axes. The paper proves no general kagome assertion that would preclude the counterexample. Both this paper and Poncelet–Ruelle appear in the TeX bibliography as background and carry no step of the proof.
- [Azimi-Tafreshi et al. v2, (4.3)–(4.5)](https://arxiv.org/pdf/0912.3331v2#page=8) give the same leading honeycomb coefficient for the two choices of the far type. Their cell distance corresponds to physical distance multiplied by $1/\sqrt3$ up to bounded offsets. The factor $9$ in bond units agrees with [Liu et al. (25)](https://arxiv.org/pdf/2609.10352v1#page=16).
- The fixed-set argument in the manuscript already gives the required marginals in every subsequential weak limit. For the whole measure, [Benjamini, Lyons, Peres and Schramm, Theorem 10.1](https://rdlyons.pages.iu.edu/pdf/usf.pdf#page=35) gives one end per wired forest tree. Indeed each graph has a discrete transitive unimodular action. Use translations, adjoining the half-turn about a bond midpoint for honeycomb or the $120^\circ$ rotation about a triangle center for kagome. These finite extensions of the planar translation group act transitively on the types. The graphs have quadratic growth and bounded degree, excluding rough isometry to the line. [Járai and Werning v2, Theorem 3](https://arxiv.org/pdf/1110.4523v2#page=8) then gives the unique wired sandpile limit. Theorems 1–2 there also give related minimal-configuration determinants. The manuscript independently proves the needed special formula, including the case of a disconnected deletion.

### Computations

These are checks of the reasoning above. The limits follow analytically.

- Exact finite check and output. I enumerated the class reachable by grain additions from the maximal stable state. Every stable state reaches that maximum without a toppling, so this gives the recurrent class independently of the burning test. For every nonempty subset of the indicated marks I checked the deletion count, the projected determinant using a nonorthogonal basis with Gram correction, and all retained-edge choices, totaling 135 minors.

| Graph and marks in integer lattice coordinates | Nonsink sites | Recurrent | All marks minimal |
|---|---:|---:|---:|
| Square $(0,0),(1,1)$ | 8 | 35,840 | 324 |
| Honeycomb, all three neighbors of the origin | 10 | 15,876 | 0 |
| Kagome $(0,0),(2,0)$ | 9 | 85,100 | 768 |
| Kagome $(0,0),(-1,2)$ | 9 | 85,100 | 768 |

The wired domains consist of the marks and their neighbors. The honeycomb deletion isolates the origin. Kagome coordinates use $u,v$.

- Plane check and output. I generated the cell symbol from distances, computed its adjugate as integer Laurent polynomials and integrated one angle analytically. For a denominator $A-B\cos(t-\delta)$ with $A>|B|$, the mode $j$ contributes the factor $[B/(A+\sqrt{A^2-B^2})]^{|j|}/\sqrt{A^2-B^2}$ times its phase. Since the numerator coefficients sum to zero, I could subtract one from each exponential before integration. I integrated the remaining angle by composite Gauss–Legendre quadrature and used one omitted edge on each star. All ordered type pairs across three lattices, five cell directions and six sizes gave 420 checks. Doubling from 80 to 160 panels changed the computed $r^4 C_{11}$ by at most $1.54\times10^{-14}$ on this sample. This is a convergence check, with no certified interval claim.

| $n$ | $AA$ along $u+v$ | $AA$ along $u$ | $AB$ along $u$ |
|---:|---:|---:|---:|
| 16 | −0.006308303 | −0.003636975 | −0.006310302 |
| 64 | −0.006313560 | −0.003611897 | −0.006313653 |
| 256 | −0.006313888 | −0.003610337 | −0.006313894 |
| Analytic limit | −0.006313910 | −0.003610233 | −0.006313910 |

- Local algebra check and output. On the four-dimensional space of balanced $3\times3$ arrays I tested the four basis vectors and six pairwise sums. With nine outputs and four choices of basis weights on the two sides, these 360 rational comparisons determine the quadratic identity by polarization and bilinearity. I also checked the affine star eigenvalue identities.

To reproduce the outputs from the review folder, run the following with Python 3 and NumPy available.

```sh
python3 -B work/check_finite.py
python3 -B work/check_local.py
OPENBLAS_NUM_THREADS=1 python3 -B work/check_plane.py
```

### Whole-proof check and editorial suggestions

The exact route is Lemmas 2 and 3 for fixed-site probabilities, Lemma 4 for the invertible local blocks, Proposition 5 for the uniform leading term, then Theorem 1 for the two separate failures of independence. The local route uses Lemmas 2, 6 and 7 and the finite-dimensional Schur identity, then Proposition 8. Neither route assumes a logarithmic field ansatz, exchanges the two limits, or relies on the numerical checks. The second route alone rules out a common negative coefficient. The first route also determines the power, sign and angle.

**Required repairs — none.** Three optional clarifications would make the scope easier to see.

1. At line 101 insert “On the three lattices in the table” to make the scope of the dispersion calculation explicit.
2. At line 220 say “at a common limiting direction, averaging the three coefficient functions equally” to distinguish this operation from sampling lattice points in an annulus.
3. At line 261 order the other two vertices by their type names and use that order in every translated cell. This makes the entrywise mean-value argument at line 268 literal.

The frozen source was left unchanged. The input hashes and review hashes use paths from the review folder. This is a mathematical referee review only.
