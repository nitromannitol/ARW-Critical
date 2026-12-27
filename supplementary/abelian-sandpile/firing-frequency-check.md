# firing-frequency: checks of the text

These reports are by AI models. No person has checked the proof.

The file here is [firing-frequency.tex](firing-frequency.tex), SHA-256 `23c10e93d5edf66a2a88f185034d81b7470ae859370f88b2a09c53f96db40db7`. It joins the following sources, in this order. Their SHA-256 are:

- `tilted.tex`: `fee17d033452a3570cba896f31b0c840df6f09a678e4dbc0faf5238a28a6c5ee`
- `islands.tex`: `532dc2626fff7ab41c86141aeb96b339a15d6528bedb694c36c2bb8f0b027d9a`
- `local.tex`: `671cf330524bc3015b720515faeee890d0e2939e1490215af156ad6739a32fec`
- `mesh.tex`: `266c5c86ec3de5e9d490d234618ab39e769b41e8fafd45e19104c1cda1e30404`
- `spatial.tex`: `d008bdcbbbc4394dbbc5c3a1c1fc6c2b8d924d806067652b4749c8a08f6f1e8c`
- `continuity.tex`: `17c6145f9f0c757f8b78d93e2f81f1dbb7a1983dfe689a22fbad4b0cc98df62d`
- `flat.tex`: `23928a7725780c53d0e8c6d3753c5648fbe4073aa5bc76a18362b73a9cfbf77b`
- `annuli.tex`: `5ddc3424926decc8ae4bb083bb8521117b256c1f3ed42d2afc233b47e6adf1c0`
- `tests.tex`: `61a3f4e301072c267bcb46d2b2c95cab4f3ce80fad3abfe97ad094b241de5596`
- `extension.tex`: `af4891057f44e549e7c01196f0b8206492ff12702bd68691138ceb4fd17a099a`
- `profile.tex`: `76c428e6a4a71d6bcc32b8195ffd457846bc025c22f6cfa47ae780a8bfba2106`
- `contacts.tex`: `63ef5b4d1ad851bbff5b9726705b4227288d14fa62a2a0eac794f84a2ee085e2`
- `minima.tex`: `7227d852128596dd1d2e9c47377f51dd4b9c313b12fbef75cdbfbdbc9b0406e1`
- `winding.tex`: `592398f955dee7c3d6142e05483b89b0627617c8630e67b9a86fb352c90d5121`
- `peaks.tex`: `b0d037acf870fa7601687dde8a7cde1a08a11902ff07f26be4a1ebabe53f951b`
- `scales.tex`: `cc1c6d2f2e787ca9acb4af972ef029700bae36e67b1ceacc6a87b2fb979bc23d`
- `curvature.tex`: `d929d973aa051fcbf8efe0db23bb6c142bf30ef557f2553a9b5ae7f3851270ff`
- `strips.tex`: `f503105e7720f6d62628d89326d07190926fcb259265cee140710fb840ca3d8e`
- `tails.tex`: `5436b3fbdbcf54af24de490b2d8af771ece049b61554bb0e61f290e2168f99c6`
- `frequency.tex`: `4ddbc5a02b548b0a60d24d1bbf5afcbf455fe77bac260b7480af671a20d75910`

A program compared the joined text with the sources word by word. The proofs agree. The differences are those described in the section "Provenance of this text".

---

## Comparison of the joined text with the notes (Claude), 27 December 2026

Two AI agents each read about half of the parts and opened every place that a reference between parts points to, 129 references in Parts 1 to 13 and 83 in Parts 14 to 20. They did not referee the proofs again and did not open the published papers that are cited.

- No reference points to a statement that is wrong or missing, no part uses a later one, and nothing used in the proof is missing from the text.
- A few pointers in the notes were inexact. They are corrected here: a lemma number in Part 8, two section numbers in Part 11, and pointers in Parts 9, 11, 18, 19 and 20 that named the wrong part, only one of two places, or a result without its number.
- The repair that the referee asked for is stated where the recursion is introduced and is kept at each of its uses.
- Talagrand's inequality is used only in Part 6. Both readers think that the proof of the main theorem does not need that part.

---

## Report of the referee on the sources (GPT-6.3 Astra), 26 December 2026

It covers the main note, Part 20 here, and what that note uses from the other nineteen. The line numbers refer to the separate notes, and `F` means the main note. The one repair it asks for, the restriction $\rho r\ge10$ in the auxiliary recursion, is made in this text. Links to files that are not in this repository are removed. Nothing else is changed in the wording.

## The firing frequency of the independent two-or-four pile

### Independent referee report

**Overall verdict — CORRECT AFTER REPAIR.** The proof supports almost sure convergence at every fixed density, including any exceptional density of the earlier bounds. I found one overstatement in the auxiliary recursion. Require the smaller radius $r$ to satisfy $\rho r\geq 10$ at lines 411–425. Both applications already have this property. No change to the theorem, the scales used in its proof or the formula is necessary.

| Item in frequency.tex | Lines | Verdict |
|---|---|---|
| Theorem 1, including its proof | 51–64, 836–945 | CORRECT AFTER REPAIR |
| Update, comparisons and three inputs | 34–50, 81–124 | CORRECT |
| Lemma 2, from a path to a disk | 128–134, 135–179 | CORRECT |
| Lemma 3, lower contacts on a curve | 201–212, 213–258 | CORRECT |
| Corollary 4, exponential propagation | 260–267, 268–280 | CORRECT |
| Lemma 5, gain for a disk | 297–302, 303–354 | CORRECT |
| Proposition 6, sum over active pairs | 356–363, 364–383 | CORRECT |
| Auxiliary recursion, as quantified | 385–425 | CORRECT AFTER REPAIR |
| Initial estimate and negative cut | 427–473 | CORRECT |
| Rank rule, with the same uniformity | 475–509 | CORRECT AFTER REPAIR |
| Lemma 7, descent at any fixed depth | 511–520, 521–534 | CORRECT |
| Lemma 8, local exclusion | 542–551, 552–645 | CORRECT |
| Proposition 9, activation | 647–651, 652–739 | CORRECT |
| Theorem 10, exceptional curvatures | 742–751, 752–831 | CORRECT |
| Radial estimates and closing induction | 834–945 | CORRECT |
| Finite-data formula and endpoints | 51–68, 76–78 | CORRECT |

**How to read the verdicts.** The two ranges for each numbered item give its statement and its proof, in that order. Each numbered intermediate result is assessed on its stated parameters. One correction covers the general recursion and its use in the rank rule. I grade Theorem 1 with its written proof, including that assertion. If the large starting scale from `curvature.tex` is understood throughout, even that issue reduces to making an implicit hypothesis explicit.

**Scope.** F refers to `snapshot/frequency.tex`. All line numbers count from one, including blanks. Other named TeX files are in `snapshot/`. The main review is followed by an audit of the inputs and a whole-proof check. I read the frozen target first, used the frozen proofs for dependencies and consulted no prior verdicts or author checks. The input hashes are in `results/SHA256SUMS`.

### 1. The statement and its reduction

Let $Th(x)$ be the largest $a$ with $\sigma(x)+\sum_{y\sim x}\lfloor h(y)-a\rfloor\geq0$, and write $w_N^t=T^N\ell_t-\ell_t$ for $\ell_t(x)=t\cdot x$. The slope is $t$ and $N$ is the number of steps.

#### F 34–50, 81–102  ·  CORRECT

At a parallel step a firing site loses four and each site receives at most four. Thus heights stay in $[0,7]$, and chip conservation at a site gives $\sigma+\Delta u_N$. For integer neighbor data the largest feasible real threshold is $\lfloor(\sigma+\sum h(y))/4\rfloor$. Substitution gives the old count plus exactly the next firing indicator. In particular $w_N^0=u_N$.

The real threshold exists by left continuity and the two limits at infinity. Monotonicity and constant shifts give the neighbor maximum bound for $Th-Tf$, hence continuity. The increments of an integer linear form sum to zero and pass through the floors. The four increments at $q=(1/2,1/2)$ give floor sum $-2$ at the proposed excess $1/2$ and $-6$ immediately above it. This works at both heights.

For $Th\geq h+s$ and $Tf\leq f+r$, a neighbor gains at least $s-r$ in $h-f$. When $s=r$, prefer a strict increase. If none exists, set $D=h(x)-f(x)$. The neighbor values of $f+D$ dominate those of $h$, and both thresholds must equal $h(x)+s$. Some neighbor with $h(y)-Th(x)$ integral must be unchanged. Otherwise a sufficiently small increase of the threshold is feasible for $f+D$. A cycle would consist entirely of tied steps, giving $js\in\mathbb{Z}$ for its positive length $j$. Irrationality excludes this. The exit argument only needs the inequalities at the visited interior sites.

The compact function exists by `mesh.tex` 48–70. The excess above a plane has Laplacian at least $-4(1+|s|)$ where positive, by the averaging bound. A downward quadratic nonnegative on the domain and outer boundary bounds the excess by $O_s((R+1)^2)$. Admissibility is closed, is preserved by maxima and includes the plane. A coordinate could be raised if its upper inequality failed, since $T$ ignores its own site value. Inclusion, monotonicity in the bits and dependence on the bits in the domain follow.

#### F 60–79, 110–124  ·  CORRECT

At each slope $U$ is the infimum of thresholds $a$ for which the chance of $\max_{B_N}w_N^t\geq aN$ decays at least polynomially. For $L$ use the supremum and $\min_{B_N}w_N^t\leq aN$. Write $m=\min L$ and $M=\min U$. The constants and all exceptional scale sets may depend on the fixed $p$.

For $0<p<1$ the bounds are periodic and Lipschitz. Their minima exist. The reduction is $U(t)=\max\{L(t),M\}$ with $0\leq L\leq U\leq 1/2$, by `minima.tex` 27–59, 340–398. Thus $m=M$ suffices. A strict gap allows an irrational $m<s<M$ with $0<s<1/2$. In particular every argument at an intermediate rate has genuine room. The three inputs at this $s$ are checked below. Neither equality of the minima nor continuity in the density is an input.


### 2. High paths and the lower-contact curve

At the chosen rate $s$, write $h_R$ for the greatest nonnegative competitor in $B_R$ with zero exterior data. Write $P_R(K,\eta)$ for the probability of height at least $KR$ along a path of diameter at least $\eta R$, and $D(R,H)$ for that of height at least $H$ throughout $B_{R/20}$ (F 97–109).

#### Lemma 2  ·  F 128–179  ·  CORRECT

A marked bond requires its endpoints to have sufficiently high compact functions on their own balls. The resulting law on all lattice bonds has the translations, reflections and quarter-turns of the bit law. Increasing bond events pull back to increasing bit events, giving positive association. Dependence of neighboring marks causes no problem.

The power bound needs the quantitative proof. I checked [Köhler-Schindler and Tassion, arXiv:2011.04618v1](https://arxiv.org/pdf/2011.04618v1#page=16), Theorem 1, §1 and §§5.1–5.2, especially pp. 16–17. For $l=4^j$ the comparison after $(*)$ uses $f_1\circ f_{20}\circ f_1$, since $1-f_1^{-1}(1-x)=f_1(x)$. With $d_i=2000^i$, concavity gives $f_i(x)\geq(x/d_i)^{d_i}$. This yields a fixed positive power uniformly in the mark law. Merely knowing that the comparison function is a homeomorphism would be insufficient.

Here $\eta R/160\leq l\leq\eta R/40$. Every vertex of the original high path is marked by domain inclusion. Start at one diameter endpoint toward the other. The first displacement $4l$ in maximum norm gives a short-direction crossing after rounding as at F 156–165, among $O_\eta(1)$ rectangles. The four long crossings separate the central ball by the first exit from the concentric square of half-side $6l$. All used vertices are within $20l$ of its center. At each covering center within $B_R$, the marking balls fit since $R+20l+2R<8R$. Strict comparison with the translated $q$ plane fills $B_l$ at height $KR/2$. Its variation over the enclosure is $O(l)$, absorbed for large $K$. The target radius is at most $0.8R$, so $O_\eta(1)$ centers suffice. Positive association multiplies the crossing bounds.

#### Lemma 3  ·  F 182–236  ·  CORRECT

The event $\mathcal{C}_r(Q)$ allows a contact site anywhere in $B_r$ with an upper inequality on the radius-$r$ ball there and a lower support of quadratic part $\kappa Q$ up to its outer boundary. Reducing bits preserves the witness. Only the bits in $B_{2r}$ enter the inequalities. I read F 198–199 as referring to finite-radius tests. The final almost sure event is obtained by countable operations and continuity in slope.

The perturbation at F 214–223 forces $|z|\leq\sqrt{2}L/100$ by comparison with zero. Radius $L/2$ and the extra boundary step therefore fit. Both differences $Q-\widetilde Q$ dominate $\nu|z|^2$. For the negative minimum on the parameter square of half-side $u=\nu\kappa L/100$, mollification preserves the gradient bound $L$. The integral of the Hessian trace is at most $8uL$. The norm of the vertical derivative of the gradient is bounded by this trace pointwise. On almost every vertical line there are only finitely many ties. Test at interior points of successive affine pieces and use Fatou to get average variation at most $4L$. One such line of variation $O(L)$ suffices.

### 3. Separation and propagation of rare contacts

#### Lemma 3, separation  ·  F 238–258  ·  CORRECT

In the contact frame F 182–188 uses

$$
Q_1=\mu X^2-Y^2/16,\qquad Q_0=(\mu/2)X^2-Y^2/4,\qquad Q_-=(\mu/4)X^2-3Y^2/8.
$$

The variation argument uses $Q_1$ to obtain $Q_0$, or $Q_0$ to obtain $Q_-$. Use the two supports with the full common quadratic part $\kappa(Q-\nu|\cdot|^2)$ before weakening to $\kappa\widetilde Q$. Their affine difference switches sign between $y$ and $y'$, so the deficit of the second support at $y$ is at most $d|y-y'|$. Taking their maximum gives F 244–245 with the average gradient. This also covers two parameters that might have the same minimizer.

Put $r_d=d/(100\kappa)$. On its outer vertex boundary $r_d<|z|\leq r_d+1\leq 2r_d$ for large $d$. Both weaker forms satisfy

$$
\kappa\widetilde Q(z)+d|Y|/2
\ \geq\ (\mu/4)\kappa X^2+(1/2-3/400)d|Y|
\ \geq\ \mu d^2/(40000\kappa).
$$

Indeed $d|Y|\geq 50\kappa Y^2$. The boundary fits well inside the original ball by the parameter range. Rounding the mean gradient to $q+\mathbb{Z}^2$ costs at most $|z|$. For sufficiently large fixed $d$ this uses less than half the displayed gain. If $|y-y'|<\mu d/(80000\kappa)$, the rounded plane matching $f$ at $y$ lies strictly below $f$ on the boundary. The strict rate gap $1/2-s$ forces a walk from $y$ increasing plane minus $f$ until exit, a contradiction.

Choose that fixed minimum spacing and avoid finitely many exceptional parameters by an offset. There are at least $c\kappa L$ samples for sufficiently large $\kappa L$. Their separation is at least $c|i-j|/\kappa$, and their polygonal length is bounded by the variation. Convexity of the ambient ball keeps the segments in $B_{2L}$.

#### Corollary 4  ·  F 260–280  ·  CORRECT

Use Lemma 3 with $Q_1$ giving $Q_0$ at the sampled sites. After thinning by $\lceil C'\kappa r\rceil$ with large fixed $C'$, keep a deterministic number $\lfloor c'L/r\rfloor$ of vertices, with $c'>0$ sufficiently small. Choose $C_0$ large for both size conditions. The radius-$r$ contacts restrict from radius $L/2$, including the vertex boundary. Rounding moves each center by at most $r$ and leaves separation above $18r$. Each translated event uses bits in its $2r$ ball only.

For each fixed rounded list those events are independent. The first position has $O((L/r)^2)$ choices and the total absolute grid displacement is $O(L/r)$, including the rounding cost. Signed compositions give $\exp(O(L/r))$ lists per start. Taking $\delta_0$ sufficiently small beats this bound. This proves propagation from rare $Q_0$ to rare $Q_1$ in the same frame and at the same $\kappa$. It does not assert propagation for an unchanged form.


### 4. Growing disks and counting active pairs

#### Lemma 5  ·  F 282–354  ·  CORRECT

Here $\kappa=2^{-n}$ and $R=2^i$. Activity means there is a frame and a radius $r$ with $\kappa r\geq C_0$, $r\leq R/C_2$ and $\Pr(\mathcal{C}_r(Q_0))<\delta_0$. Fix one deterministic witnessing frame and radius. The witnessing probability in F 284–291 persists for later indices. Corollary 4 applies to $2^{-17}R$ since its ratio to $r$ is at least $2^{-17}C_2$. The grid for $B_{1024R}$ has fixed size. A quarter-turn is a lattice symmetry even if the frame is oblique. A union bound for these two frames makes the probability of their joint absence of contacts at least $1/2$ for large $C_2$. This absence is increasing.

With $L=1024R/5$ and $H=2^{-18}\kappa R^2$, the side estimates are

$$
9\mu\kappa L^2/H=9/104857600,\qquad
\kappa(R/64-2^{-16}R)^2/(16H)=1046529/262144>3.
$$

The far end has negative trial value even with $H/8$ in the affine terms. The first near strip is in the seed. The strip width $2^{-16}R$ accommodates the forbidden radius and an extra lattice step. A negative minimum in the remaining rectangle would give exactly the excluded lower support, since the translated quadratic differs only by affine terms and $TF\leq F+s$. The loss at $|Y|=2^{-12}R$ is $H/1024$, giving F 329. The second near strip fits that first conclusion since $0.9L+R/64<L$. The rectangles fit by $128R+3.3L<1024R$. On the second centerline the bound is at least $H/32$, and $128R+1024R/20<0.9L$.

The 100 seed events are independent in their disjoint balls. Activity gives $H/R\geq 2^{-18}C_0C_2$ and $R\geq C_0C_2$. A disk contains a path of diameter $R/20$ for large $R$, so F 112–114 makes $D=D_{i,n}$ uniformly small. For $D\leq 1/100$, $1-(1-D)^{100}\geq 100D/(1+100D)$. Use association of the union with the increasing absence event. Finally $2^{20-25}=1/32$ gives the stated shift.

#### Proposition 6  ·  F 356–383  ·  CORRECT

At fixed $i$, increasing $n$ lowers the disk threshold $H_{i,n}=2^{-18}2^{2i-n}$, increasing $D_{i,n}$. Hence $F(i,n)=\min(m',-\log_2 D_{i,n})$ is nonincreasing in $n$. The gain pays one unit even at $D=2^{-m'}$, and the difference is nonnegative below threshold, including at zero. Split the difference at $F(i+10,n)$. Active $i$ at fixed $n$ form a terminal interval, costing at most $10m'$. The other differences are nonnegative, costing at most $25m'$ even over a subset. In bins $2^{-j}\leq D<2^{1-j}$, the small tail divided by $N+1$ is bounded by $35\sum_{j\geq m_0} j2^{-\alpha(j-1)}$. For fixed $m_0$ all larger entries have bounded $i$ by F 112–114 and activity. This gives uniform little-oh.

### 5. The size condition in the upper recursion

#### F 385–425  ·  CORRECT AFTER REPAIR

At F 385–405 the event with probability $Y(R,b,\theta,H)$ uses an upper test polynomial with quadratic part $(\gamma |z|^2-(v\cdot z)^2)/b$ and $\gamma\leq\theta$. The comparison $Th\geq h+s$ is required wherever $h\geq P-HR$. There must be a path at or above $P$ near the center, but no path strictly above $P$ in the ball, both with diameter at least $\rho R$.

**Required edit to the proof.** In specifying the lists at F 411–413, add “Use the recursion only for $\rho R_{j-1}\geq 10$.” Carry this standing condition into F 475–509. The original list in `curvature.tex` 60–69, 109–116 grows from $K_0 b$, so large $b$ supplied this automatically. The general list at F 411–425 gives only ratios and a lower bound on $b$. The proof at `curvature.tex` 235–238, 247–252 also needs room for one lattice edge. This is a genuine restriction on the general inequality.

**Check against the unrestricted reading.** For this local test take any $0<p<1$ and $0<s<1/2$. Fix small $\rho$ with $B=100/\rho$ a power of two. Set $r=1$, $R=B$, $\theta=\gamma=0$, $H=H_1=H_2=2$, $\lambda=2000b$. Then $T_0=2000$ and both F 421 inequalities hold for arbitrarily large $b$. At a child, $B_{2\rho}(x)$ is a singleton, so both probabilities on the right are zero. For the parent use $x=0$, $v=(0,1)$ and $h(z)=P(z)=-z_2^2/b$, including the boundary. With all fours in $B_R$, neighbor variation is at most $(2R+1)/b$, giving

$$
Th(z)\geq h(z)+1-(2R+1)/b>h(z)+s
$$

for large $b$. Equality $h=P$ gives both path conditions, using a segment of length 100. The environment has probability $p^{|B_R|}>0$. This tests the local inequality independently of the global contradiction hypothesis.

**Why the edit suffices.** In `curvature.tex` 212–239 the strict component is within the parent and has diameter below $\rho R$. On it and one step beyond, the quadratic change costs at most $10^{-9}(200+1/r)^2T_0$. Thus $P'-P\geq T_0/100$ and $P'-2H_1r$ dominates the old exterior data. A stopped path fits $B_{2\rho r}$ since $\rho r+1\leq 2\rho r$.

In the other branch (240–267) the starting level is at least $-4\rho^2T_0$. A stopped maximizer reaching outside $B_{r/2}$ would stay beyond $r/3$ for small $\rho$, forcing the first branch. The new cutoff fits by F 421. Two centers separated by at least $\rho R-r$ still have disjoint $2r$ determining balls after grid rounding. A bounded union proves the recursion. Both perturbations preserve $v$. At F 522 the smallest radius tends to infinity at each fixed depth. At F 765–773 it is at least $K_0 b$. Neither use admits the counterexample.


### 6. Initial estimates and the scope of the rank rule

#### F 385–410, 427–455  ·  CORRECT

Write $Y$ for the probability with **all** $\gamma\leq\theta$ allowed. It is nondecreasing in $\theta$ and nonincreasing in $H$. A witness remains one when bits increase. Its inequalities use bits in $B_R(x)\subseteq B_{2R}$, even though exterior values may be needed. The same holds for a fixed restriction on $v$. Existence over real data is measurable on this finite bit space.

Use $s$ for $s_0$ of `curvature.tex` 37–55 and choose $s'$ strictly between $m$ and $s$ for its auxiliary rate. Choose $\delta_s<(s-s')/1000$ for projection, then its $D_0$ from `strips.tex` 409–443. This bound is independent of the later radius ratio, event tolerance and probability allowance. With $A$ from F 112–114, take $H_*>10^5(A+D_0+1)$, $G>10^6 H_*J^2$. Then $h_0K_0=10^{-5}G/J^2>10H_*$. The choices $B=100/\rho$ dyadic, $K_0=\rho^{-3/2}$ give $g=G\rho^{3/2}$, $\rho^2/g=\sqrt{\rho}/G$ and $\rho K_0=\rho^{-1/2}$. They simultaneously meet F 439, 450, 559–560 and allow $4K_0>A$. No dyadic restriction on $K_0$ is needed.

For $R=K_0b$ and $2^n\leq b<2^{n+1}$, work in the single ball of radius $\lceil 8K_0 2^n\rceil$, containing $B_{4R}$. Use the projection bound at $s'$ there, taking the path tolerance smaller by a fixed factor. For $-g\leq\gamma\leq g$, put $l=10\rho R$. Matching the tangent projection perpendicular to $v$ costs at most

$$
2\delta_s l+4g l^2/b+D_0^2 b/4\ \leq\ 4\delta_s l
$$

on $B_{2l}$ by $40G\rho\leq\delta_s$ and $D_0^2\leq40\delta_s\rho K_0$. On a sufficiently small fixed $\tau b$ ball the absolute error is at most $\delta_s l$. A subpath to displacement $\tau b/2$ thus has a point of excess at most $\delta_s l$ for the comparison function, except on the projection event. The gap $s-s'$ gives $h-P\geq -6\delta_s l+i(s-s')$ through displacement $l$. This respects the cutoff and contradicts the upper path condition on the last half. These are `curvature.tex` 156–189, with one fixed probability allowance for the entire bin. The negative branch below is uniformly small. This proves F 446 for each prescribed tolerance off a set of upper Banach density zero.

#### F 475–509, if uniform in all auxiliary parameters  ·  CORRECT AFTER REPAIR

The same size qualification matters if the rank rule inherits F 422 uniformly in $g',U_0$. Take the one-step list $1,B$ of Section 5, $v_j=(j+J)^{-2}$ and $g'=U_0=10^6J^2 b$. The weight conditions hold and all cutoffs exceed one, since $H_{0,1}=10e^a$ and $H_{1,1}/H_{0,1}=B(J/(J+1))^2$. All initial probabilities vanish. At any parent stop $\gamma\leq-U_0$. Wherever $h\geq P$,

$$
\Delta(h-P)\geq 4s-4-(4\gamma-2)/b>0 .
$$

From a point on the witnessing path one could therefore follow strict increases of $h-P$ to exit. After the first step and before exit this gives a path of diameter at least $\rho B$ strictly above $P$, impossible. Thus the stopping probabilities also vanish. Yet $\theta_{1,1}>0$ admits the all-four example in Section 5. Take $A_1$ with $2C_1 e^{-A_1}<1$ and $e^{-A_1}<p^{|B_R|}$, where $R=B$. This violates F 494 at rank one.

For **fixed** $g',U_0$ the restriction is automatic for large $b$. At any nonstopping step $\lambda<(g'+U_0)/2$ and F 421 forces $r>1000b/\lambda$. This also checks both actual parameter choices independently of the starting radii.

### 7. Negative tests and the rank induction

#### F 456–473  ·  CORRECT

For $\gamma\leq-u$ take $c'>0$ with $200c'\leq u$ and $10c'\leq h_*$. The auxiliary quadratic has Hessian at least $(uk/R)I$. Rounding a tangent slope and lowering by $R/(uk)$ gives an integer-slope affine minorant by completing the square. The best minorant is attained at each site, by quadratic growth of the cost in the slope. At that site compare to the attaining plane to preserve the lower operator inequality.

On the witness the sum is at least $(10-400\rho^2)c'kR-R/(uk)\geq 8c'kR$ for large $k$. Positivity implies $h>P-10c'kR$, and in the band starting at radius $R/2$ implies $h>P$. A passage to $3R/4$ would violate F 399–400. Cutting the component to zero only raises adjacent exterior data. This gives a compact competitor on $B_{2R}$. For the base estimate at $\gamma\leq-g$ use `curvature.tex` 128–154 with $A'=A$ and $gK_0=G$. For F 471 take $c'=1$, giving strength $4k$ at radius $2R$.

#### F 475–509, rank calculation on the stated repair  ·  CORRECT

With the size condition in Section 5, at $r=R_{j-1}$ and $T_0=\lambda r^2/b$ the recursion gives

$$
Y_j(\theta,H)\leq C_1 Y_{j-1}(\theta-c\lambda,H_1)
+C_1 Y_{j-1}(\theta+\lambda,H_2)^2.
$$

The first alternative improves the curvature, and the second gains a square in the probability. Use $\lambda=g'f_{j,t}/2$. At a nonstopping rank write $f=f_{j,t}$, $t'=\lfloor t/2\rfloor+1$. The ratio condition gives

$$
f_{j-1,t+1}\leq (1+c/4)f,\qquad
f_{j-1,t'}\leq 100v_j+f/2 .
$$

For the second, use $e^{at'}\leq e^a\sqrt{e^{at}}$ and complete a square. The change $D'_j-D'_{j-1}=100v_j$ gives the two required threshold directions. Since $f<1+U_0/g'$, both ranks fit below the previous $M$ with its factor 10. Both preceding cutoffs times $r$ are at most $4\cdot10^{-5}T_0$ by the first bound and $t'\leq t+1$. The parent allowance is at least $2\cdot10^{-5}B^2T_0$. Finally $2t'\geq t+1$, giving F 509.

#### Lemma 7  ·  F 511–534  ·  CORRECT

At fixed depth $l$ all cutoffs diverge and each negative stopping probability tends to zero by the negative cut and F 112–114. Take $A_1$ satisfying both F 492 and 525. At the root the minimum cutoff coefficient is $2\cdot 10^{-5}ge^a/(16J^2)>h_1$. At rank one of the last step it is at most $h_0$ and $\theta_{l,1}\geq g$. Therefore a root probability below $e^{-A_1M_0}$ contradicts the terminal lower bound. This includes $l=0$. The bound is independent of $l$, while the starting point for “eventually” can depend on $l$.


### 8. Excluding a lower contact

#### Lemma 8  ·  F 536–645  ·  CORRECT

The normalization is exact. Space is divided by $R$ and height by $kR=R^2/b$, so the lower coefficient is $b\kappa\in[1,2)$ and the upper coefficient is one. Subtracting the contact tangent is only notation for value estimates. A nearest integer shift of a slope in the original lattice costs $O(1/k)$ on the scaled unit ball. No equivariance of $T$ under a real tilt, a general rotation or a height rescaling is used.

**Probability, F 555–587.** With $d=100\sqrt{g}\,l$ one has $d^2/h_1=10^{-14}$. The requirements $\rho<d/1000$ and $10^8g<\mu$ are compatible since both $\rho^2/g$ and $g$ tend to zero. Localize one test by a fixed grid, translate two copies to within $2\zeta$ of $(0,\pm d)$ and use positive association. The event controlling $G_0$ can be imposed by subtracting its failure probability, bounded by $P_{4R}(A,\rho/4)=o(1)$. Its scaled small value is at most $4A/k$. All bits used lie in $B_{10R}$. One may take $\xi=(c_\zeta\delta')^2/2$ for sufficiently large parameters, uniformly in the frame.

**Crossings, F 588–623.** Relative to any forbidden contact the starting points are within $3\zeta+2\rho<d/10$ of the displayed targets. Expanding the square with $|v_X|\leq g$ and $v_Y^2\geq1-g^2$ bounds $P$ by $3g(x')^2-0.9(y')^2+o(1)$. In units $gl^2$ its positive part is at most $12+o(1)$ in the walk box. The integer tilt of $G_0$ gives the lower bound $-200-o(1)$ for $h$ there, keeping $P-h<h_1$ in scaled height. From transverse level $30\sqrt{g}\,l$ outward the polynomial is at most $12-810+o(1)$ in those units. From $x'=-l$ leftward the walk bound is at least $100-o(1)$. Either wrong exit would give a strictly high subpath longer in diameter than $\rho$, using the last traversal. The two signs therefore make the stated crossing. Lattice errors vanish at the fixed positive margins.

**Intersection, F 625–645.** The $q$ comparison gives $f\leq o(1)$ up to exit. At a vertical side the support is at least $b\kappa(\mu l^2/16-3d^2/2)+o(1)>0$. A crossing must be met. Intersecting interpolated lattice paths share a vertex, including for a rotated rectangle. Section 9 checks the comparison from this vertex.

### 9. From local exclusion to activation

#### End of Lemma 8  ·  F 634–645  ·  CORRECT

At the common vertex $h-f\geq-500gl^2$. For the ensuing walk use $(Y-Y_0)^2\geq 7Y^2/8-7Y_0^2$ and $(X-X_0)^2\leq 2X^2+2X_0^2$. The two coefficients in $P-f$ are bounded by $6g-\mu/4$ and $-0.9(7/8)+3/4$. The remaining constant is less than $30d^2+o(1)$ since $|Y_0|\leq 1.1d$. Hence

$$
P-h\leq 30d^2+500gl^2-(\mu/8)|(X,Y)|^2+o(1).
$$

The constant is below $h_1$ and below $\mu/128$. The walk therefore stays legal through radius $1/3$ and lies strictly above $P$ on the last traversal from $1/4$. Both comparison domains contain this region with room for the exterior step. The equal-rate walks use precisely the irrationality argument at F 84–94. The final traversal violates F 399–400.

#### Proposition 9  ·  F 647–710  ·  CORRECT

A violating sequence can be taken with $b,k\to\infty$. A finite cover of the unit circle by bins of radius $g$ gives one fixed bin on a subsequence, losing a fixed factor in $\delta$. Lemma 7 gives one positive lower bound at every fixed depth. Lemma 8 thus gives the same $\xi,\zeta$ for every fixed finite list, once sufficiently far along the sequence. Translation supplies each lattice center. If $\Pr(\mathcal{C}_R(Q_0))<\delta_0$, the choice $r=R$ certifies activity since $\kappa R\geq k$. It suffices to force this probability to zero in the fixed frame.

Suppose a $Q_0$ contact occurs. Lemma 3 gives $Q_-$ contacts of radius $R/2$ at the vertices. Each edge receives mass $c/\kappa$ spread uniformly. Its length is at least that mass. Its mass is $o(R)$ and the total is at least $aR$ even after subtracting the one missing edge. The density $w$ and the arclength derivative have norms at most one. The distance between any two vertices dominates all mass between them. This is why a long edge cannot stand in for many contact sites.

For block length $D=Ar$, take a dyadic refinement factor $F_*$ large relative to $A/\zeta$ and $C/a$. Since $B$ is dyadic, separating the selected depths by a sufficiently large fixed gap makes all partitions and refinements nested, including the truncated last block. Block averaging is orthogonal projection in $L^2$. The squared changes for $(z',w)$ thus sum to at most $2CR$. Among sufficiently many depths one change is at most $\tau R$.


### 10. The probability cost of the curves

#### Proposition 9 continued  ·  F 695–739  ·  CORRECT

At the selected scale, blocks with mean $w<a/(4C)$ and the final incomplete block can carry at most $aR/4+D$ mass. Here $D\leq aR/100$. Thus at least $aR/(2D)$ full blocks have the required mean. At most $\tau R/(\epsilon^2D)$ violate the small-change bound on a block. Choose $\epsilon\sqrt{F_*}<a/(8C)$ and $\tau/\epsilon^2<a/4$. On a retained block every refined mean of $w$ is then at least $a/(8C)$, by the squared-change bound.

Every refined interval contains a vertex, since its mass is at least $aD/(8CF_*)$ and each edge has mass $o(R)$. This use of $D/R$ fixed is legitimate only **after** choosing a finite list. At refined endpoints Cauchy–Schwarz bounds the displacement from the chord by $\epsilon D$. Between them add $2D/F_*$ for the curve and chord, and $D/F_*$ to reach a vertex. The choices give $\epsilon D+3D/F_*\leq\zeta r/10$. Vertices in the end intervals have intervening mass at least $(a/(4C)-2/F_*)D$, so the chord length is at least $(a/(4C)-4/F_*)D$.

Keep every sufficiently large fixed number of these blocks in order. Their intervening whole selected blocks have mass at least $aD/(4C)$ each. Vertex separation and the chord approximation give separation $5D$ between retained chords with at least $c_2R/D$ retained. The constants in these two lower bounds are independent of $A$.

#### Enumeration and the order of limits

Round to a lattice grid of mesh comparable to $\zeta r/100$. The start lies in $B_{2R}$ and a step is at most $D$ before rounding. With subsets included, the logarithm of the number of choices is at most

$$
2\log(C'R/(\zeta r))+C'(R/D)\log(C'A/\zeta).
$$

For each eligible rounded list and subset prescribe centers deterministically along the rounded chords, rounding to lattice points and allowing slack for the spacing $25r$. Each retained chord gives at least $c_3 A$ centers. Their $10r$ balls are disjoint within and between chords. The centers are within $\zeta r$ of actual vertices, with $R/2\geq r$, so each exclusion event must fail. Independence costs at most $\exp(-\xi c_2c_3 R/r)$.

Choose $A$ large to beat the second logarithmic term. Then take the refinement, tolerances and number of depths as above. Start the list late enough for the first term and the sum of the resulting $\exp(-c_4 B^j)$ bounds to be arbitrarily small. Only then pass to the sequence limit. There is no union over uncountably many random curves or assumption of independence across scales.

### 11. Exceptional inverse curvatures

#### Theorem 10  ·  F 741–805  ·  CORRECT

The exceptional indices are bins $n=\lfloor\log_2 b\rfloor$ admitting some $k\geq k_*$ with $R=kb\leq 2^I$ and $Y(R,b,g/2,gk)>\omega$. The bound sought is $o(N)$ such bins in $[I-N,I]$, uniformly over $I\geq N$.

The intervals $[K_0 B^j,K_0(3B/2)^j]$ overlap eventually and every point in each is attained by a list of allowed ratios. Take $k_*$ beyond the first permanent overlap, independently of $\omega$. For each exceptional bin choose a single pair $b,k$. Discard a bounded set and the upper Banach density zero set for the fixed $\delta$ in F 758–762. These cost $o(N)$ uniformly. At the start of the list the probability in F 768 is at most $\delta$. At the end it exceeds $\omega$ by monotonicity in the two parameters. Thus the suffix starting at the last small value is well-defined and nontrivial.

Let $p_j=P_{2R_j}(4k_j,\rho/2)$, $\alpha=a/(2A_1)$ and $q_J=1+1/J$. If the sum of $p_j^\alpha$ were below $\eta$, the weights at F 784–786 would satisfy

$$
v_{j-1}\leq q_J^2 v_j,\qquad
\sum_{j=1}^{J_1}v_j\leq 1/J+\eta\left(1+2/(q_J^2-1)\right).
$$

The first inequality holds termwise, including the baseline. All weights are at most $J^{-2}+\eta$. Choose $\eta$ small after $J$. This gives F 788–790. Since $B^j/(j+J)^2\geq J^{-2}$ all cutoffs exceed $H_*$. At the root $v_0\geq J^{-2}$, so the rank count only shrinks and the cutoffs only grow. The choice of $\delta$ proves the initial estimates.

At a negative stop, $gf_{j,t}\geq U_0=10^9$ gives $H_{j,t}\geq10^4 k_j$, more than required. The cut at F 456–472 bounds the probability by $p_j$. Taking account of the ceiling in F 488 gives

$$
e^{-A_1M_j}\geq e^{-4A_1}
\left(\frac{v_j}{10(1+U_0/g)}\right)^{A_1/a}
\geq c_* p_j^{1/2}.
$$

For sufficiently small $\eta$ this dominates $p_j$, including zero. The rank bound now follows. At the terminal first rank $\theta_{J_1,1}>g/2$ and $H_{J_1,1}<gk$, so the probability in F 747 is below $\omega$. This contradiction proves the positive lower bound on the sum, independently of the list length.


### 12. Charging the count and making the radial cut

#### Theorem 10 continued  ·  F 807–831  ·  CORRECT

For large $n$ the inverse curvature exceeds the threshold in Proposition 9. Within a bounded number of suffix steps $k_j\geq K_0B^j$ exceeds its other threshold. Every positive suffix index has $Y_j(g,h_0 k_j)>\delta$. From the first eligible $j_0$ we have activity once $2^i\geq C_2R_{j_0}$. Skip a further fixed number $h$ with $16B^h\geq C_2$. This point matters if $C_2>16$. Increase the skipped count if needed for Lemma 2. Every skipped $p_j$ is at most $P_{2R_j}(A,\rho/2)=o(1)$ uniformly as $n\to\infty$. A suffix that ends too soon cannot supply the required sum.

The retained indices $i_j=\lceil\log_2(16R_j)\rceil$ are distinct and in $[n,I+4]$. Lemma 2 at radius $2R_j$ gives a disk at $2^{i_j}$ of height $4k_jR_j\geq2\kappa R_j^2$, while the required height is at most $2^{-8}\kappa R_j^2$. Hence $D_{i_j,n}\geq c'p_j^{a'}$. Each remaining exceptional $n$ contributes at least $(c')^{\alpha/a'}\eta/2$ to the sum with exponent $\alpha/a'$. Apply Proposition 6 with top $I+4$ and length parameter $N+4$. This gives $o(N)$ uniformly in $I\geq N$. The argument selects witnesses separately per bin and never sums a probability over a continuum of $b$.

#### F 836–876 and tails.tex 172–233  ·  CORRECT

Only the geometric cuts of `tails.tex` are used. Write $0<\lambda_0<g/1000$ for the radial exponent parameter, $D_1^{\lambda_0}/10>40$, $r=R/D_1$, $w=\rho d_1R=\eta_0 R$. Fix $d_1$ sufficiently small for all cuts. A maximum of the minimum on paths is attained because only finitely many vertex sets occur. Stopping on first reaching diameter $w$ gives diameter at most $w+1$ without losing the level.

The support $Q_0$ in `tails.tex` 195–207 has $H\geq0.99KR$ and $|t|\leq K/50$, and stays positive through radius $3R$ about the start. Thus even paths leaving the support of $h_R$ obey the upper test. If the band at radii $r$ to $3r/2$ has no path strictly above $H-7Kr$, the cut component fits in $B_{2r}$ and retains $6Kr$. Rounding to a $3r$ ball yields strength $2K$. Otherwise the band gives a path with $h-W>10Kr$ for the radial power $W$ of `tails.tex` 220–224.

### 13. The two geometric inequalities

#### F 843–876 and tails.tex 224–295  ·  CORRECT

The radial power $W$ exceeds $KR/2$ on the radius-$3R$ ball, so a stopped maximizing path lies within radius $2R$ of the initial start. It meets $h\leq Q_0$. At that meeting $Q_0-W>10Kr$, forcing a fixed positive relative distance, since $Q_0-W\leq (KR/10)(|z|/R)^{1-\lambda_0}$. For $d_1$ small this places its start $y$ at distance at least $dR$ for fixed $d>0$.

The Hessian at $y$ has tangential eigenvalue $-m_0$ and radial eigenvalue $\lambda_0m_0$, with $m_0$ comparable to $K/R$. Choose $b$ from a finite list of multiples of $R/K$ approximating $2/m_0$ within relative error $g/100$. In units $1/b$ the two quadratic coefficients of $Q-W$ are $g/2-1+m_0 b/2$ and $g/2-\lambda_0m_0 b/2$. The third derivative error $O_d(K|z-y|^3/R^2)$ leaves the bounds $g/4$ and $g$ of `tails.tex` 243–246 on the $3d_1R$ ball. The new maximizing level loses at most $4gw^2/b$. An attaining stopped path reaching beyond $d_1R/2$ would stay beyond $d_1R/3$ and beat the old radial maximum. The support after cutoff remains positive. This gives exactly the upper test at radius $d_1R$, parameter $g/2$ and $H=gd_1R/b$.

For the independent central cut take $d_2<d/100$ and then $d_1$ small compared with $d_2^2$. The rounded tangent lowered by $d_2^2KR/1000$ retains at least $d_2^2KR/2000$ on the first path. On the band from $d_2R/2$ to $d_2R$ it lies above $Q_0$ for large $K$, since rounding costs at most $d_2R$. The cut thus gives radius $2d_2R$ and strength $d_2 K/4000$. Each pair of grid events has disjoint dependence regions, by $d_1,d_2<d/100$. The bounded grid and finite list are fixed before $\omega$.

#### The rough comparison  ·  tails.tex 298–343  ·  CORRECT

For the four slopes there, let $l=10^{-5}R$ and $w\ll l/10^4$. If starts cluster within $l/100$, the opposing coordinate contributes at most $-0.003Kl$, while the linear correction costs at most $Kl/5000$. This forces the cut at $H'-Kl/1000$. The stopped path loses at most $K(w+1)/10$. Hence $a=10^{-5}$, $c=1/2000$, $a/c=0.02$. Otherwise use disjoint cuts of radius $u=l/10^4$ about two starts. The band loss $Ku^2/(4\cdot10^4 R)$ dominates the lowering $Ku^2/(10^5 R)$ and rounding $O(u)$. The grid balls of radius $2u$ remain disjoint. This proves F 847–849 with fixed positive constants.


### 14. Uniformity and the closing induction

#### F 868–927  ·  CORRECT

For each fixed cap $2^I$ the two bounds at F 843–849 concern $P_R(K)=P_R(K,\eta_0)$. At ordinary indices the bound is $C P_{\lambda R}(2K)+C\omega P_{\lambda'R}(\tau K)$. All indices have the bound $C' P_{aR}(cK)+C' P_{a'R}(c'K)^2$.

Take $K$ sufficiently large that $d_1R/b\geq k_*$ for each listed multiple. If $K\leq\sqrt{R}$ and $R$ is large, then $b\geq1$ and $b\leq d_1R/k_*\leq 2^I$. The floors of $\log_2 b$ differ from $n=\lfloor\log_2(R/K)\rfloor$ by one of finitely many integer shifts. For $n\in[I-N,I]$ it suffices to count their exceptional images in $[\max(0,I-N-C),I]$, adding a bounded number of endpoint indices. Theorem 10 gives uniform $o(N)$ for their union. This is a statement for each top $I$, which can change the exceptional set.

Give ordinary indices the factor $2^{-\varepsilon}$ and others $A_0$. Let $W_I(n)$ be the largest suffix product on $[0,n]$, including 1. A suffix of length $l$ ending at $n$ lies in the interval ending at $I$ of length $l+I-n$. Its base-two log product is bounded by

$$
-\varepsilon l+(\varepsilon+\log_2 A_0)o(l+I-n).
$$

For large combined length bound the second term by $\min(\varepsilon/2,1)(l+I-n)$, and cover bounded lengths by a constant. Thus $1\leq W_I(n)\leq C_3 2^{I-n}$ uniformly. Extending a maximizing suffix or deleting its final factors gives F 897–902, with the extra $1/A_0$ when extending through an exceptional parent. This does not require a uniform bound on the products for all subintervals ending below $I$.

For the induction target $C_4W_I(n)K^{-k}$, use a logarithmic partition of radii so all children are in earlier intervals. For $K>\sqrt{R}$, F 116 with $l=2k$ gives $O(R^{k/4}K^{-2k})=O(K^{-k})$. Bounded $K$ uses $W_I\geq1$, and bounded radii also have the quadratic bound. In the remaining range take $R,K$ large, so $n\geq L_0$, child radii and strengths are at least one, and child indices at most $I$.

Choose $\varepsilon,k,A_0,\omega$ in the order at F 909–912. The two ordinary relative costs are bounded by $2C2^{-k}$ and $C\omega\tau^{-k}(2+A_0^{L_0})$. At other indices the first child decreases the index by $a/c<1/4$, giving cost at most $2C'c^{-k}/A_0$. Apply induction to only one factor in the square. The other costs at most $P_{a'R}(A,\eta_0)=o(1)$ for $c'K\geq A$. Its fixed multipliers therefore cause no problem. All thresholds can be fixed before the uniform induction constant $C_4$, with no use of $C_3$.

### 15. Equality and the value of the speed

#### F 929–945  ·  CORRECT

Take $I=\lceil\log_2R\rceil$. For $n\geq0$, $2^{I-n}<4K$, and for $n<0$ the weight is one. Thus $k\geq6$ gives a uniform $K^{-5}$ bound. Extend bounds to $0<K<1$ trivially when needed. A component at height at least $KR/2$ containing a peak of height at least $KR$ either supplies the path or fits in a ball of radius $\eta_0R$ about the peak. Subtract $KR/2$ and put zero outside the component. Positive sites still satisfy the lower inequality. A grid with at most $100\eta_0^{-2}$ choices covers each such support by a ball of radius $2\eta_0R$ when $\eta_0R\geq2$. The new strength is $K/(4\eta_0)$.

The recursion contracts since $100\eta_0^{-2}(4\eta_0)^5=102400\eta_0^3<1/2$. Use the deterministic bound for bounded radii. Choosing one fixed $K$ with $C_6K^{-5}<1$ contradicts `peaks.tex` 59–64. Thus $m=M$. The identity at F 74 now gives $L(t)=U(t)$ at **every** slope. No parameter $p$ was discarded. In particular potential jumps of monotone functions of density need no limiting argument from nearby densities.

#### F 51–78  ·  CORRECT

For each rational slope and each fixed positive tolerance, use the two polynomial estimates with strict slack and sum along $\lfloor(1+1/j)^l\rfloor$ for fixed positive integer $j$. Borel–Cantelli applies. Every fixed site is eventually in the tested balls. The time increment bound one fills in intermediate times with error $O(1/j)$. Intersect over countably many slopes, tolerances and $j$, and let $j\to\infty$. The estimate $|w_N^t-w_N^{t'}|\leq N|t-t'|_\infty$ from `tilted.tex` 51–70 and continuity of $L$ give the simultaneous assertion. The common probability-one event is for each fixed $p$. The deterministic value at slope $t$ is $L(t)$ and may depend on $t$.

At zero slope this yields $v(p)=L(0)=U(0)$ for $0<p<1$. For all $0\leq p\leq1$ the finite-data formula is

$$
v(p)=\lim_{N\to\infty}\frac{\mathbb{E}_p u_N(0)}{N}
=\lim_{N\to\infty}\frac{1}{N}
\sum_{E\subseteq B_N} p^{|E|}(1-p)^{|B_N|-|E|}u_N^E(0).
$$

The first equality in the display uses bounded convergence since $0\leq u_N(0)/N\leq1$. Inputs outside lattice distance $N-1$ cannot matter. The Euclidean ball $B_N$ contains this entire dependence set. Thus all exterior assignments give the same count. The sum includes both the empty and full sets, reading F 56 inclusively. At $p=0$ nobody fires, and at $p=1$ everybody fires and keeps height four. This gives 0 and 1, respectively. The formula determines the constant by finite probabilities in a limit. It provides no quantitative error estimate.


### A. High paths and the moment hypothesis

The appendices check the results used by the target, including their inputs. Verdicts apply to the indicated results in the ranges used here. The review does not require every stronger statement in the companion papers.

#### F 112–114 from scales.tex 38–54  ·  CORRECT

Fix $m<u<s<1/2$, $u+3\eta<s$. At a minimizing slope for $L$ there are arbitrarily large $N$ with a low count at level $uN$ in $B_N$ of probability at least $N^{-1}$. Otherwise $L\geq u$ there. At `scales.tex` 62–107 the minimum over times with drift $u+\eta$ and a spatial penalty of slope $\eta$ gives $g=f-\ell_t\geq0$ touching zero. At $g<\eta N$ use the time just preceding a positive minimizing time to obtain $Tf\leq f+u+2\eta$.

Let $v=1/2-s$. An ordinary step gains $v$ against $f$ using $q$ and raises $g$ by at most one. Minimizing $g(y)+K|w-y|$ after each step returns a supporting site. Jumps have total length at most $D/K$ for $D=\lfloor\eta N/10\rfloor$, and the final displacement is at least $vD/2$. From such a site the ordinary exit to radius $\rho R$ takes $O(\rho R)$ steps by the supporting inequality. A translated path at height $100KR$ cannot meet this exit. At a positive maximum in the comparison, $g$ is bounded by $D+O(R^2)<\eta N$ for fixed $R$ and large $N$.

In `scales.tex` 110–183 the rescaled exits are in a compact family of Lipschitz curves of nonzero displacement. Each has a differentiability point of positive speed and hence a robust short straight crossing. A finite subcover, quarter-turn and localization of a high path followed by positive association give a uniformly positive obstruction probability if $P_R(100K,\rho)$ is bounded below. The constants for a fixed $\rho$ are independent of $R$ once $\rho R$ is large.

At 186–281 take any sufficiently long finite list of such separated dyadic radii. Bounded total chord increase and disjoint intermediate jump ranges permit the simultaneous choice at 214–220. After discards, projection gives order $D/(LR)$ separated long chords. Each has order $L$ disjoint trials whose success would exclude nearby supporting sites. The cost $\exp(-c\pi D/R)$ beats the rounded list count at 244–249 for large fixed $L$, then large $N$. This contradicts $N^{-1}$ and proves the convergence needed. Enlarge a real radius to the next dyadic one, doubling $A$ and using half the relative diameter. The same $A$ works for every fixed diameter fraction.

### B. Moments and polynomial probability tests

#### F 115–117 from peaks.tex 97–103  ·  CORRECT

There is a hypothesis to check here. The literal theorem at `islands.tex` 73–81 assumes positive probability of a slow liminf at slope zero. The gap only gives $s>\min L$. The explanation in `annuli.tex` 93–118 is valid. Failure of the bound would imply `islands.tex` 366–374 and then 376–427 at **all** slopes and every positive strict level below $s$, contradicting $\min L<s$.

Here is a shorter independent check of that implication using Appendix A. In the square notation of `islands.tex` 111–171, $W_R=1+M_R/R$. At $R=B m'$ the four negative supports give either one smaller square with $W_R\leq C W_{m'}$ or two disjoint squares of radius $3\lfloor m'/10^4\rfloor$ with heights at least $cM_R/B^2$. In the second case use the smaller height and then independence. Bounded $M_R/R=O(B)$ is absorbed. The grid costs are $O(B^2)$ and $O(B^4)$, respectively, giving 117–118 for $k\geq2$,

$$
\mathbb{E}W_R^k\leq CB^2 C^k\mathbb{E} W_{m'}^k
+CB^4(CB)^k(\mathbb{E}W_{m'}^{k/2})^2.
$$

If $\|M_R\|_{k_0}=O(R^{1+\epsilon})$ failed for some $k_0\geq1$ and $\epsilon>0$, take $0<2\delta<\epsilon$, $B$ large and $k\geq k_0$ large with $k>2$. Inclusion and monotonicity of norms transfer the failure to powers of $B$ as at 174–195. There are arbitrarily large records of $Z_j/B^{\delta j}$ for $Z_j=\|W_{B^j}\|_k$. The single-square term costs at most half by $C B^2(C B^{-\delta})^k<1/2$. Hence at $m'=B^{j-1}$ the half moment is at least $c Z_j^{k/2}$ and the $k$-th moment at most $Z_j^k$. Cauchy–Schwarz forces height $2c_2m' Z_j$ with probability at least $2c_2>0$. For fixed large $l$, the record bound and a grid union at scale $m'/B^l$ cost at most $C B^{2l}(c_2^{-1}B^{-l})^k<c_2$. Cutting the peak component then gives a path of fixed relative diameter at height $c_2m' Z_j$ by 207–214. Inclusion into $B_{2m'}$ contradicts A since $Z_j\to\infty$ along records.

This proves all the needed moment estimates. Use exponent $1/8$, inclusion of balls in squares, and Markov's inequality for F 116. Subtracting the maximum reduced plane over a ball and its boundary loses only $O(R+1)$, uniformly over all slopes. At radii at most $N^{1-\gamma}$ choose a sufficiently small moment loss and a sufficiently large moment order. A grid or a union over $O(N^4)$ centers then gives the simultaneous height estimate of `annuli.tex` 94–101 with any prescribed polynomial failure power.

### C. Spatial tests and the extrema in slope

#### Polynomial tests, tests.tex 23–67, 81–166  ·  CORRECT

Write $C_n$ for a true upper inequality touching its lower plane and $E_n$ for high excess on a path, with the radii and tolerances at `tests.tex` 37–46. The $C_n$ event gives the low time test by $n$ steps of comparison. Conversely a high compact maximum of excess $\eta n$ gives a high time test of length $\lfloor\eta n/(4+4|s|)\rfloor$ at that maximum. In `mesh.tex` 107–121 the comparison keeps excess at least $\eta n-(2+|s|)l$ up to time $l$, so it is legal, also for a smaller time. A bounded cover suffices for fixed $\eta$.

For the other directions use `tests.tex` 88–165. With a strict gap in the proposed bounds choose an intermediate $s>\min L$ below $1/2$. For the high side one can always do this since the qualitative path threshold dominates $L$. Indeed if high paths are unlikely, the greatest function on $B_{4n}$ has small excess somewhere in $B_{n/4}$ with high probability. Penalize by $4\eta$ times distance and normalize to obtain $C_n(s+4\eta)$ as at `annuli.tex` 79–86. On the low side it suffices to compare the unindexed thresholds directly.

Choose $m'=\lfloor N^{1-\zeta}\rfloor$ with $\zeta$ small enough that the $O((N/m')^2)$ grid cover preserves polynomial rarity. Appendix B bounds every relevant smaller maximum by $o(N)$. A high time test gives a compact function with a linear height margin at a strictly faster rate. Its high component reaches $m'$ by cutting. At a maximal path level a small-excess site of the slower local function initiates a strictly increasing comparison. The last half of the walk beats the maximal level. A low time test instead yields a penalized minimum with an upper inequality until excess $\delta N$. At a positive comparison maximum the smaller compact function has excess below this cutoff. It must therefore touch at the minimizing point, producing a local $C$ test. These contradictions give precisely the strict polynomial equivalences at `minima.tex` 72–76, with $J^*=U$ and $B^*=L$.

#### Bounds on the rate  ·  tilted.tex 626–652  ·  CORRECT

The constant-two plane speed is $d(t)=\min_i\operatorname{dist}(t_i,\mathbb{Z})$ by the four floors. For $p<1$, except on an event of probability smaller than every inverse power of $n$, every site of $B_n$ is within $\sqrt{n}$ of a two. The half-speed cone based there dominates every reduced initial plane after matching its value. Away from the cone tip at least one neighbor is closer, and the tip has height two. The ceiling test at 647–649 verifies the upper inequality. This proves $0\leq d\leq L\leq U\leq1/2$.


### D. Recurrent limits at fixed size ratios

#### contacts.tex 62–127 and profile.tex 54–99, 276–283  ·  CORRECT

Keep the countable probability coordinates, including the path-shape and rectangle coordinates at `contacts.tex` 64–75, 906–919. The product is compact metrizable. Doubling the ratio coordinate is an invertible continuous shift. Any weak limit of empirical measures on intervals of lengths going to infinity is invariant by telescoping and supported on subsequential limits. For each basic open set, its nonreturning part has disjoint forward iterates, hence zero measure. Apply this to countably many preimages and a countable base. Almost every limit point under the measure is recurrent.

Write $B_P$ for the infimum of positive-coordinate contact rates, $J_P$ for the supremum of positive-coordinate high-path rates at some positive tolerance. A strict rate gap permits rational nets of slopes, since a linear shift costs at most the maximum norm of the shift in one step. For arbitrary fixed ratios enlarge a path domain or restrict a contact domain to a grid of smaller balls. Positive coordinates at reversed strict inequalities recur with the same positive lower bound up to a factor two at arbitrarily large **fixed** ratios. This last point permits a very large ratio to be fixed before sending the underlying sizes to infinity.

By the time comparisons and the small-excess construction in Appendix C,

$$
L\leq B_P\leq J_P\leq U,\qquad B_P(q)=J_P(q)=1/2 .
$$

At any $s>\min L$ below $1/2$, the uniform path bound from Appendix A also holds at fixed multiples of a radius, uniformly in slope after reducing the plane. This proves the input at `strips.tex` 72–85 without requiring any estimate on isolated peaks.

#### The minimum in contacts.tex 140–194  ·  CORRECT

If $\min L<b<c<1/2$, the probability that **some** slope has a contact at rate $c$ at size $m'$ is bounded below independently of $m'$. In the walk of `local.tex` 87–115, 133–154, ordinary starts support the excess from below by a cone. Minimize after adding $\eta|y-z|^2/(2m')$. The minimizer lies within $2Km'/\eta$. The shifted quadratic gives an exact affine contact at a new slope, with one-step cost at most $5\eta$ on the $4m'$ ball. The greatest competitor at $c$ is below it by the $O((m'+1)^2)$ deterministic bound and $b+10\eta<c$, taking $N$ large at fixed $m'$. It gives a true contact by restriction. A slow count therefore forces order $N/m'$ such marked squares in a connected family of order $N/m'$. The traversal count and finite coloring give exponential decay if the marking probability is sufficiently small. That would contradict $\min L<b$. A finite net with slack now gives $\min B_P=\min L$, also immediate if the minimum is $1/2$.

### E. The two derivative tests

#### strips.tex 344–374 with contacts.tex 446–647  ·  CORRECT

The derivative arguments are needed to apply `strips.tex` to arbitrary intervals of indices. They work along a sequence converging to a recurrent $P$. Below write $B=B_P$, $J=J_P$. The proof requires no differentiation of a function of density.

At `contacts.tex` 465–481 the counting bound is uniform in the fixed initial spatial multiplier except for a polynomial prefactor. Track the deviations from $ine$ by refreshing a grid approximation only after a displacement comparable to the tolerance times $n$. Lists of variation $\delta Mn$ cost $\operatorname{poly}(M)\exp(o_\delta(1)M)$. Projection along the unit direction $e$, discarding jumps longer than $2n$, leaves a fixed fraction of mutually separated centers. Independent failures at those centers beat the count by a binomial bound. A stronger success has to imply ordinary success at all nearby centers. Both strengthened events in 498–500 and 588–597 have that property.

**Nonzero derivative of $J$ in a gap.** At 483–555 use the normalized derivative $e$ and the comparison at `spatial.tex` 139–164, 177–224. For the ray-distance square the gradient is twice the residual from projection, with nonpositive $e$ component. Thus all needed tangent slopes have $J(p')\leq j-19u$ with $u=|\nabla J|\kappa\lambda/20$. Tests at $j-10u$ are absent with probability tending to one on every fixed enlargement. Over a step of length $d'=\lfloor\beta l\rfloor$ the tangent loss $4\lambda(d')^2/l+2\tau l$ is below $u\beta l$ for $20\lambda\beta<u$ and $\tau<u\beta/1000$. The $9u$ step gain refreshes the last piece of length in displacement $\tau l$ before another comparison. Repeated gains force exit. At the terminal piece this yields exactly the ray-distance gain of `contacts.tex` 531–535.

Start at the highest allowed level on a path from the recurrent larger ball. The sum of squared transverse errors divided by step length is at most $2\kappa D$, and jumps cost at most $2\kappa\lambda D$ in total level. Thus after grouping $I$ steps the count of discarded groups and the sum of deviations satisfy 540–548. Absence of a jump precludes a path above the overshoot tolerance. The good groups supply all three strengthened conditions. Fix the large ratio so the failure cost is less than half the recurrent event probability, then let $n$ grow. This proves the required crossing estimate at a fixed ratio.


### F. Thin strips and contacts with a plane

#### The crossing implication  ·  CORRECT

For the preceding $J$ case choose $B(t)<r<s<s_1<J(t)$. The use of `annuli.tex` 120–192, 215–286 at `contacts.tex` 557–581 needs only one fixed ratio with contact probability bounded below. The controlled crossing from Appendix E can be taken at a smaller fixed ratio. Adding $4bn$ and subtracting the radial penalty of `annuli.tex` 139–143 costs less than the reserved rate gap. The overshoot prohibition confines the positive component by the same crossing-of-a-band argument as `spatial.tex` 388–401.

Grid translates put barriers at excess $3bn$ on either side of a possible contact. The two half-integer planes with opposite longitudinal drift give low walks from it. Their excess is below $bn$, preventing transverse escape. The strict drift forces longitudinal displacement of order $n$. Localize and translate this low event to two bands. Both events are decreasing, with probabilities bounded below. On their intersection the controlled high crossing can be cut between them. Indeed the penalty in `annuli.tex` 254–270 excludes reaching the outer radii, and transverse exit would meet a low path. Failure of the thin-competitor event is also decreasing. Association bounds its probability times the low-event probability by the vanishing crossing failure. The constants of the resulting thin crossing are independent of its prescribed width. This is condition (II) of `strips.tex` 206–209.

#### Nonzero derivative of the contact threshold  ·  CORRECT

At `contacts.tex` 583–647 start instead at a recurrent true contact at rate $b+u$, $b=B(t)$. Minimize against the opposite ray-distance perturbation when no nearby drop by $an$ is available. An interior minimizer would give $B(p')\geq b+19u$. The tangent error is at most $\lambda|z|^2/n$. Adding that quadratic near the minimizer costs at most $5\lambda\nu$ in one step. Since $10\lambda\nu<u$, this makes a forbidden contact at rate $b+10u$ in the radius-$2\lfloor\nu n\rfloor$ ball. Hence each ordinary displacement is between $(1-3\nu)n$ and $n$.

Nonnegative excess and the step estimate at lines 629–633 give the telescoping bound at `contacts.tex` 629–643. With $\kappa$ small and then $N/n$ fixed large, all steps and comparison balls fit in $B_{2N}$. Every ordinary start has no jump, hence gives the stronger event in 588–597 after penalizing by distance. The count in Appendix E forces the claimed supply of contacts with probability tending to one. Small linear shifts allow the rational parameters at 651–665. In this case it remains to establish condition (I) of `strips.tex` and to obtain thin crossings at another slope.

### G. Parallel paths and the strip comparison

#### contacts.tex 667–751, 774–930  ·  CORRECT

The closed family of possible limiting high-path shapes at 678–690 uses the recorded countable base. Every shape is connected, and paths stopped upon first reaching diameter $an$ supply shapes of arbitrarily small prescribed diameter $a$. For any finite list of shapes and translations, their open-neighborhood occurrence events are increasing with positive limiting probabilities. Association and the dense contact just proved give all these events together. A low walk of length $\lfloor\eta n/10\rfloor$ from the contact has positive linear displacement and misses them all by strict comparison. A diagonal limit gives a single Lipschitz curve avoiding robust crossings by any translated shape.

Two independent nonzero derivatives of the curve would force one robust crossing. A small shape has transverse projection comparable to its diameter in at least one of the two frames. Translate to that differentiability point and use the subarc with transverse error little-oh of the diameter. Therefore all derivatives are parallel almost everywhere. The curve covers a nonzero segment, so every sufficiently small shape has zero transverse range. Compactness gives 668–671 and condition (I).

For the shift of slope at 795–880 choose two disjoint slabs in one common narrow band. Short-path confinement keeps the relevant components inside that band. The height cap for paths comes from Appendix A uniformly in $w$. A very high short path cuts directly. Otherwise maximize a path minimum of $F-\Lambda U^2$. Its value is at least $7\eta$ and a maximizing short path meets $|U|<L_0$. In 849–866 the tangent penalty confines the cut since $\mu_0 R/4-\epsilon_0-\Lambda R^2>0$. Changing the reference slope cancels its affine part. The remaining radial and finite-net costs are below $s-s_0$. These choices are independent of $w$.

For each pair of original disjoint rectangles the two existence events use disjoint bits. The bounded longitudinal choices and $O(1/w)$ common bands give $\xi/2\leq(C/w)p_n(w)^2$. Rational intermediate rectangles and the finite slope list give one slope on a sequence of widths. Packing order $w_0/w$ disjoint translates makes failure at fixed width $w_0$ at most $\exp(-c w_0/\sqrt{w})$ in the limit. This gives (II) at the shifted slope at rate $s_0>r$. In particular the proof uses the original disjoint supports for independence before passing to centered probabilities.

### H. Why the recurrent thresholds agree

#### strips.tex 87–187, 212–341, 344–402  ·  CORRECT

Let $e'$ be transverse and $\psi-t$ parallel to $e'$. If $B(\psi)>r$, choose $r<a<\min(s,B(\psi))$ and the local competitor $g$ at $(a,\psi)$. Its excess is small somewhere on each long path with probability tending to one, by Appendix A at scale $ln$. It is at least $cln$ near zero with the same probability. Indeed a smaller value would give a true contact by adding $10c$ times distance and normalizing, at rate $a+10c<B(\psi)$. This uses $a>\min L$.

For the selected near-maximal crossings, compare $h$ with $g$ tilted by integer vectors within one of $\pm(4\epsilon/l)e$. The gain $s-a$ forces exit and the band hypothesis keeps the walk confined. For a wrong exit take the part since the last traversal of longitudinal coordinate $\pm4ln/5$ toward that side. This part has diameter at least $ln/5-2$ and exceeds the overshoot limit since $4(4/5-1/3)>1$ and the error terms are at most small multiples of $\epsilon n$. The two signs give the full crossing with $h-g>Hn/2$. Two such bands and an actual contact $f$ trap the increasing $g-f$ walk. On the barriers $f\geq h>g$ by comparison. In the trapped strip the transverse slope difference costs less than the starting margin, so $g>\ell_\psi$ even at the proposed exit, impossible.

The last-height selection at 226–265 uses finitely many lengths independent of the width. In (I) existence of a fixed witness is increasing even with the overshoot constraint, since one may retain the witness. Association and dense contacts suffice. In (II) packing thin disjoint translates gives as small a failure probability as needed before intersecting a localized positive-probability contact from recurrence. Thus (I) gives $B\leq r$ on $t+\mathbb{R} e'$. Under (II) one can change to any fixed slope on the line at small cost in height by narrowing the band. At the intersection with its quarter-turn, four high crossings enclose a disk, filled by a shifted $q$ plane. This rules out $B<s$ there. The transfer argument then rules it out on the entire line.

In the $J$ derivative case (II) contradicts $B(t)<s$. In the $B$ derivative case the rotated line from (II) at rate $s_0$ meets the (I) line with $B\leq r<s_0$. Both Lipschitz functions therefore have zero gradient wherever differentiable in the open gap. Integration on almost all coordinate lines and continuity give local constancy there. A gap component would be closed as well as open, contrary to equality at $q$. Thus $B_P=J_P=V$ for every recurrent limit, with $\min V=m$ by Appendix D.


### I. Transferring the strict inequalities

#### minima.tex 61–91, 102–337  ·  CORRECT

At a recurrent profile $V$ from Appendix H the two strict estimates at `minima.tex` 85–86 hold along its sequence of sizes, including compact slope sets by Appendix D. The transfer lemma uses only these strict estimates and Appendix C. For a finite connected polygonal set $D$ of slopes and $z$ in its convex hull it has two directions.

- If $V>r$ on $D$ and $L(z)>r$, then $L\geq r$ on $D$.
- If $V<r$ on $D$ and $U(z)<r$, then $U\leq r$ on $D$.

The summable rate losses $d_j$ are much larger than the path tolerances $\eta_{j-1}$. For $B_j=\lceil\exp(K(j+1)^2)\rceil$ the logarithmic interpolation of slopes at 141–164 fits between $A_1n$ and $R$ with $1000A(R+A_1n)<\eta_j N$ throughout $B_j n\leq N\leq B_j^2 n$. Its local linearization error is at most $d_j/100$ times displacement.

On the contact side there is a central size-$n$ contact. A negative minimum against one interpolated plane at distance at least $20n$ gives a second contact after a distance penalty. Otherwise the lower bounds for the finitely many slopes giving $z$ imply $f\geq\ell_z-40An$ in the inner ball. A distance penalty there gives the polynomially rare contact at $z$.

On the path side take the highest level attained throughout a path of diameter $2\eta_{j-1}n$. A slow local comparison with a gap $\Delta\geq d_j$ from a point of excess at most $\Delta n/1000$ gains at least $\Delta n/4$ on a new piece. The size inequality keeps the original lower inequality legal. At the original slope this forces the central test. Against an interpolated slope a level above $100An$ forces a separated second test. Otherwise each short piece meets $F-\ell_z\leq110An$ by choosing one of the old planes at its start. Repetition at gap $4\sigma_0$ contradicts this bound unless a test at $z$ occurs. Its tolerance shrinks, but the time comparison at 283–293 costs only $O((j+1)^C n^{-a})$ by the strict margin at $z$. There is no need for uniform polynomial estimates as the tolerance goes to zero.

### J. From the profiles to the minimum formula

#### The iteration and local constancy  ·  CORRECT

The fixed grids in `minima.tex` 295–308 keep separated tests independent, even with all slopes in $D$ allowed. The resulting bound is $CB_j^{10}(p_{j-1}(n)^2+n^{-a})$. The initial probability can be arbitrarily small at a single sufficiently large recurrent size $n_0$. Products of the $B_j$ and their squares give intervals covering all sufficiently large lengths, since the logarithmic sums grow cubically. The bound $e^{-c(j+J_0)^3}$ closes by choosing $c$ small for the polynomial term, $J_0$ large for the squared term and then $n_0$ large for finitely many initial cases. This is polynomial in $N$. On the upper side $\eta_j\to0$ suffices for each fixed tolerance. This verifies `minima.tex` 310–337.

Here is an independent check of the local constancy used at `extension.tex` 72–77 and `peaks.tex` 113–124, 223–231. It shortens the chain of imports. For each $V$, $L$ is locally constant on $L<V$ and $U$ on $U>V$. In a small ball with $\sup L<\inf V$, two distinct $L$ values would admit a level between them. Apply the first transfer to the joining segment with $z$ the higher endpoint. The second transfer works in a ball with $\inf U>\sup V$, taking the lower endpoint.

Write $\bar B,\bar C$ for the averaged thresholds of `annuli.tex` 49–65 and `extension.tex` 45–68. If $\bar B(t)<U(t)$, a contact coordinate at a strict intermediate rate has positive limiting average along some prefix sequence. Take rational data with slack and pass to a limiting measure. A positive coordinate occurs at a recurrent point, yielding $V(t)<U(t)$. Similarly $L(t)<\bar C(t)$ gives a recurrent $V(t)>L(t)$ from a high-path coordinate. This gives exactly the two local constancy assertions after $J^*=U$. The argument uses neither the minimum formula nor the peak theorem.

#### The convex principles  ·  CORRECT

At `tilted.tex` 654–759 the projected slope of the regularized cone is on the boundary outside the central patch. The projection is nonexpansive, so the tangent error is at most $2\eta m'$ by first choosing $\lambda$ small, then $\alpha$ small. For the favorable patch use all fours for $T$, all twos for its dual. Both have positive probability for $0<p<1$. Large dyadic failures sum after the grid cover by 709–713. Smaller favorable events have fixed positive probability by association with the patch and pack independently at spacing $O(n^{1-\zeta})$. The variable steps leave at most $3\alpha n$ unused. Taking continuity exponents down to zero gives $\min_K L=\min_{\partial K}L$ and $\max_K U\leq\max(\max_{\partial K}U,\max_K d)$ uniformly on compact convex bodies with interior.

### K. Convex extension and planar intersection

#### annuli.tex 368–486 and extension.tex 79–257  ·  CORRECT

On the lower side, from $L(t)<r<\bar B(t)$ take the closed convex hull generated iteratively by paths in $\{\bar B>r\}$ and convex combinations. A boundary point cannot lie in the open set, by the path operation. To check $L\leq r$ on the generated set, a contrary finite construction would have a uniform strict margin. The penalized low time test gives the lower support at `annuli.tex` 398–407. Convex combinations preserve it. At a short step, a minimizing point near zero gives the new allowance. A distant one gives a contact by the penalty at 419–446 and the simultaneous moment bound in Appendix B. If all steps succeed, comparison to time $\lfloor D_I\rfloor$ gives a polynomially rare low count at the final slope. Choose the exponent $\gamma$ small as at 468–473 to absorb the grid. Otherwise every candidate scale gives a failed test at the same initial center. The dyadic indices occupy a positive fraction of the full logarithmic range. The vanishing average permits a positive fraction with probabilities uniformly tending to zero, then a fixed further thinning to disjoint annuli. Their product beats every polynomial even after summing over the initial centers.

On the upper side use the path minimum at `extension.tex` 110–150. Each old slope has a low point somewhere on a short piece. Choosing a plane below the combination at the start costs at most $M(2l+2)$ along the piece. If a step fails away from zero, the dyadic size $m'$ with $16m'\leq|z|\leq32m'$ puts its enlarged grid test in the annulus $\lambda R/3\leq|y|\leq R$. Otherwise the $10\epsilon$ comparison gain contradicts the old support. For the final slope use the smaller common scale $m_0$ and the cover at 197–212. Each full step gains $4\epsilon m_0$ on a usable last piece. The first $\lfloor D_I/(4m_0)\rfloor$ steps fit and beat $\alpha_I R$ with room for the next loss. Continuing gives a connected path of diameter $l$ above this level, since endlessly increasing endpoint values are impossible in the finite ball. The same disjoint-annulus product now proves $U\geq r$ on the generated set and $\bar C\geq r$ on its boundary.

Both extensions use only a finite list of operations for each generated point, followed by closure. This allows thresholds tending to $a$ from above or to $b$ from below in `extension.tex` 302–318 even at endpoint equalities.


### L. The gap set and the two minima

#### extension.tex 260–373  ·  CORRECT

Let $S=\{L\leq a,\ U\geq b\}$ be nonempty with $a<b$ and $b>M$, and $h=(b-a)/4$. At any $z\in S$ the construction there gives a compact convex body enclosing the disk of radius $h/2$ about $z$ whose whole boundary is in $S$.

If $\bar B(z)\geq a+h$, the lower extension yields $L\leq a$ throughout and $\bar B\leq a$ on the boundary. For a bounded body the maximum principle for $U$ gives a boundary point with $U\geq b$ since $d\leq L\leq a$. Local constancy and connectedness then give this on the entire boundary. If $\bar C(z)\leq b-h$ use the upper extension and the minimum principle for $L$ in reverse roles. If neither holds, both values persist on the small disk by the Lipschitz bounds and Appendix J.

An unbounded extension cannot contain arbitrarily large disks by periodicity and the respective bounds at $q$ or a minimizer of $U$. A recession direction must be rational, since an irrational forward ray is dense modulo the lattice. The sections perpendicular to the ray are nested with bounded lengths. Translating them back by integer periods gives a limiting strip with the interior bound and both boundary-line bounds, as in `flat.tex` 282–315. The additional bound holds on a whole line or nowhere there by local constancy. The alternatives agree by intersection with the quarter-turned lines. On a rectangle cut off by far translates of the perpendicular lines the corresponding extremum principle forces the desired alternative. This supplies the compact body in this case too.

Repeat at a rightmost point of the last connected subset. A new boundary disjoint from it encloses it, by connectedness. Otherwise keep the union. The horizontal range increases by at least $h/2$ each time. This proves the large connected sets used by `minima.tex` 92–99.

#### minima.tex 340–398  ·  CORRECT

Suppose $b=U(t)>\max(a,M)$ with $a=L(t)$. Choose $\max(a,M)<r_1<r_2<b$. The two-color crossing on a fine triangulation gives an integer-period arc in $V>r_1$ or $V<r_2$ by taking more than the number of residue classes of vertices. Concatenation and its quarter-turn intersect and have full convex hull. Transfer with $z=q$ or a minimizer of $U$ gives $L\geq r_1$ or $U\leq r_2$ on that arc. Every small neighborhood of $S$ contains an integer-period arc by its large connected subsets. Rotate for nonparallel periods. The resulting infinite paths cross, so the original compact arc has distance zero to closed periodic $S$. This is impossible in either case. Hence $U=\max(L,M)$.

### M. Slope selection and exceptional scales

#### peaks.tex 105–238 and strips.tex 404–443  ·  CORRECT

Take the uniform closure of the family of common recurrent profiles. It is compact by their Lipschitz and periodic bounds. Transfer on any fixed finite connected polygonal set where $V>r$ with $L(z)>r$ passes to the closure by strict slack. The same holds on the upper side. In particular the local constancy argument in Appendix J applies to each profile in the closure.

No straight line can have $V\geq a_1$ throughout at $a_1>m$. At an intermediate strict level $r$ the open component would contain an integer-period arc by closing a short gap between points close modulo integers. It then contains the intersecting infinite continuation and quarter-turn. Transfer with $q$ gives $L\geq r$ throughout this component. Translates of the line and its quarter-turn enclose a minimizer of $L$ in a rectangle, contrary to the minimum principle. Thus any line through $t$ perpendicular to a given projection direction meets $\{V<a_1\}$. Take a slightly higher level below the comparison rate and a small projection tolerance. Compactness over $V$, unit directions and reduced $t$ gives a uniform distance $D_0$, before choosing observation scales.

At a sequence tending to a recurrent limit use that limiting profile's low slopes as the deterministic set in `strips.tex` 413–419. Their path-event union tends to zero by the strict gap, a finite net and domain inclusion. If the exceptional indices for a fixed probability allowance occupied a positive fraction of arbitrarily long intervals, an invariant limit of the interval averages would give positive mass to their closed set of tail limits, by applying the closed-set inequality at each tail. This contradicts recurrence almost everywhere and the preceding choice. This proves the upper Banach density assertion used in F 443–455. For a finite list as in `peaks.tex` 137–162 take the sum of probabilities and pass through slowly decreasing thresholds to obtain ordinary density zero exceptions and a common $V_j$.

For the other slope selection at `peaks.tex` 170–179, take $m<a_0<a_1<a_2<s$ and the last point $t_0$ of level $a_0$ before $q$. All profiles equal $a_0$ there by Appendix J since $L$ is not locally constant. The closure of the generated convex set has boundary $V\geq a_1$. If unbounded and proper, translating the boundary and passing to a limit gives a line by the convex graph or inverse-graph argument at 206–221. If bounded, the connected boundary has one constant $L$ value at most $a_0$ by the minimum principle and Appendix J. The segment after $t_0$ therefore forces $q$ inside. Transfer on the boundary component of $V>r$ for $a_0<r<a_1$ contradicts this low value. The generated set is dense in the plane. A finite subcover with slack to $a_2$ gives the four slopes with uniform construction length.


### N. The peak theorem as used in F 118–119

#### peaks.tex 59–64, 83–103, 240–432  ·  CORRECT

Here $s$ is the gap rate at F 78–79 and $s_0$ is chosen strictly between $s$ and $M$. If the limsup at $s$ for a fixed $K_0$ were below one, packing at least $c(K/K_0)^2$ disjoint balls of radius $R$ inside radius $KR/K_0$ gives $X_s(R,K)\leq CK^{-2}$. The larger test has the same required absolute height. This also bounds $X=X_{s_0}$ since raising the rate decreases the competitor. The order is important. The packing conclusion is conditional only inside this contradiction.

For $b=2^j$ use the infimum $\phi_b$ of the central excess over slopes in a radius-$C_0 b$ ball. Its upper tail on $B_R$ is bounded at 249–254 by a zero-slope covering. If no enlarged path event occurs for a low profile slope $t$, then $f=h^{s,t}_{B_{3C_0 b}(x)}$ satisfies

$$
f(x+z)-\ell_t(x+z)\geq\phi_b(x+z),\qquad
f(x)-\ell_t(x)\leq\phi_b(x)+\delta n
$$

for $|z|\leq n\leq C_0 b$, with $n/b$ bounded below. The upper bound cuts a component above $\tau b$ of diameter at most $\tau b$ and changes to any slope within one, costing $4\tau b$. Integer shifts cover all slopes. Follow $h-f$ with gain $s_0-s$ to distance $n/2$. This rules out the upper contact of $h-\phi_b$ at 263–267 since $\delta<(s_0-s)/1000$. No assertion about $\phi_b$ satisfying an operator inequality is needed.

For the saddle in 299–350 take $D>1000(1+A^2)/\delta$, $\gamma<\delta/(100D)$ and $n=\lfloor D/\kappa\rfloor$. Projection from Appendix M and completion of the transverse square give the error $5\delta n$ at each perturbed maximizing point. Taking $K=\kappa R$ large covers the lower cutoff. Each such point therefore has an exceptional tile of side $b$. The convex-envelope variation argument as in F 225–236 allows contacts along one parameter line to be visited on a curve of length $O(R)$. Here the bound is for a suitably chosen line, with uniqueness off finitely many ties.

### O. Counting peaks for the imported theorem

#### peaks.tex 368–500 and winding.tex 139–166  ·  CORRECT

For parameter distances in $[q,2q)$ at spatial distance at most $10^{-6}q/\kappa$, the minimum of the two supports gives the upper cusp at `peaks.tex` 368–375. On the outer boundary at radius $q/(100\kappa)$, split at half that radius in the longitudinal coordinate. Either the transverse square or $-q|u|/2$ dominates the $2\cdot10^{-6}q^2/\kappa$ error with room for the stated $10^{-5}q^2/\kappa$ loss. Rounding costs only $O(q/\kappa)$ for sufficiently large $q$. Thus either there is a peak of order $q^2/\kappa$ or $\phi_b$ exceeds that order locally. The packing bound gives $O(q^{-2})$ for each tile of side $q/\kappa$. In the $\phi_b$ case the grid cost $O(q^2)$ multiplies an $O(q^{-4})$ bound because $\kappa b$ stays in a fixed compact subinterval of $(0,\infty)$.

A largest dyadic label $q$ can occupy at most $O(q)$ parameter length in any such tile, or a farther pair would force a larger label. Unpaired parameters use side $b$ with length $O(q_0+c_+)$ per tile. For tiles of side $l$ marked with probability at most $\pi$, `winding.tex` 139–166 bounds the expected maximum number visited by $C(R/l)\sqrt{\pi}$. Indeed color into independent classes and count the signed displacements between distinct visits. The cost for $k$ visits in a color is at most $[C\pi(1+R/(kl))^2]^k$. When $(R/l)\sqrt{\pi}<1$ use the total mean instead. Hence the total expected parameter length is at most $o_{q_0}(1)K+CK/q_0$ for fixed lower label $q_0$. Markov's inequality, then $q_0\to\infty$, proves the saddle bound. The exceptional set for the unpaired tiles is fixed independently of $q_0$.

For a saddle of $h$ itself, 461–482 either pay $O(K^{-2})$ for large $\phi_b$ or maximize after subtracting $\phi_b$ and the small isotropic penalty. The new longitudinal coefficient is $0.35\gamma\kappa<\gamma\kappa/2$ and the transverse coefficient is below $-\kappa/2$. Loosening to half curvature and radius retains the cutoff. For bounded $K$, 437–459, 483–500 instead give a small peak. A component extending to $\rho n/2$ would meet a small-excess site and contradict the contact by the rate gap. Integer rounding on the confined component costs less than $\delta n/2$.

### P. Contradiction in the peak theorem

#### peaks.tex 502–645, 647–754  ·  CORRECT

$Z$ tests a local upper plane of slope $t_0$ with a cutoff. A high peak gives this test by maximizing against the plane, and restriction gives the grid estimate at 509–516. For good indices the negative support and radial power at 550–591 give either a smaller peak at strength $2K$ or a true saddle and an independent central peak. The radial and absolute tangential curvatures have ratio $\lambda<\gamma/1000$, so the interval from one fifth to one third of the latter magnitude allows a finite list of quadratic majorants. The cases in Appendix O yield 539–546. When $K$ is bounded the small peak alternative may discard the central requirement. The error event used in the product still fits in the region disjoint from the central peak.

At 600–645 the four slopes from Appendix M are built on successive halved balls. Convex combinations preserve the allowance. For a short move the penalty $4\delta(|z|-D/2)_+$ confines the maximizer below $0.9D$. If it is near zero the allowance suffices. Otherwise an ordinary contact gives a small peak or a path test in an annulus disjoint from a restricted central $Z$. If all moves succeed, the four slopes force the boundary below $-5K_*D_I$. Adding $5K_*D_I$ and cutting inside that boundary gives the first term in 602. The choice of $M,D_0$ at 608–610 ensures positive retained points respect the original cutoff.

At all indices the four tilted negative supports at 654–673 give a single cut with $a/c<1/4$ or two disjoint cuts. The induction at 675–738 thus applies to $R^{-1}W(j)$, with the additional factor $(K_*/K)^k$ for $X$. Here $W$ is the cumulative exceptional-index weight in that paper. First choose $k$ for the doubling gains, then $A_0$ for the exceptional single cut, then $K_1$ for terms costing $O(K^{-2})$. At an original exception for $Z$ or bounded-strength $X$, use the restriction to $2^{j-L_0}$. Mark the preceding $L_0$ indices in the weight. Originally good indices still use the good estimates even if marked in this enlargement. The restriction cost is at most $C_{K_1,k}2^{3L_0}A_0^{-L_0}$. Choose $L_0$ large, then $\rho$ small for the remaining $O(\rho^{k-3})$ terms. All path tests form a finite list. Large strengths use Appendix B, and negative indices have empty weight product.

Thus $Z(R)\leq R^{-1+o(1)}$ up to a constant since the enlarged exceptional set still has density zero. A high temporal count at rate $u>s_0$ gives the penalized upper contact at 740–752 in a fixed enlargement. The grid cover gives $U(t_0)\leq s_0<M$, a contradiction. This verifies the exact limsup used by the target, with no appeal to the result under review.


### Q. Whole-proof check and reproducibility

#### End-to-end verdict  ·  CORRECT AFTER REPAIR

1. Fix $p$ first. The endpoint dynamics are exact. In the interior, the elementary comparisons, path estimate and moments precede the spatial tests. The true-contact test and strip comparisons give recurrent profiles. These feed the transfer lemma, the convex argument and the slope selection. There is no use of the minimum identity in constructing the recurrent profiles.
2. The peak contradiction at two distinct rates proves the limsup when there is a strict minimum gap. The path-to-disk comparison and the lower-contact estimates use no peak limsup. The logarithmic sum uses only the disk gain, persistence and small path probabilities.
3. At the same irrational gap rate, the upper-test recursion with $\rho r\geq10$ starts at a single size per inverse curvature. The variable ranks allow fixed-depth descent. Exclusion plus the curve count supplies activation. Outside the initial exceptional set, each remaining exceptional bin requires a fixed positive contribution to the active sum. This controls the number of bins in every terminal interval.
4. Only the geometric part of `tails.tex` is imported. Its logarithmic tail hypothesis at 59–73 and its conditional quadratic-test lemma at 93–104 are **not** assumed. The suffix bound accounts for the moving top of the interval. The path tail then gives a uniform peak tail, contradicting the limsup.
5. The contradiction proves equality of the minima for the given $p$. It therefore gives equality of the two rates everywhere, simultaneous almost sure convergence and the finite-probability formula. The exceptional indices are scale indices. There is no exception for a density or a slope.

#### Independent finite checks

The exact-arithmetic script `work/finite_checks.py` and its output `work/finite_checks.txt` compare parallel firing with the neighbor-floor update. For $N=1,2$ it exhausts all $2^{|B_N|}$ bit patterns and also sums on the smaller dependence set. For $N=3$ it exhausts the 13 bits of the radius-two lattice-distance ball. At $p=1/2$ the expected counts for these three times are $1/2$, $7/8$ and $1399/1024$. For example the second count has expectation $p+6p^2-14p^3+11p^4-2p^5$. This also follows by conditioning on the initial center and counting its firing neighbors. These are checks on finite counts only.

The script tests 57,122 local threshold lifts, 98 half-integer plane cases, the barrier and crossing margins, and the arithmetic in the two examples with $r=1$. It also checks the suffix comparisons on all sequences of ordinary and exceptional indices of length up to 12 for one choice of factors. All passed. The asymptotic conclusions above rest on the arguments, independently of these computations.

**Remaining gaps.** I find no unresolved mathematical gap for Theorem 1 after the explicit scope correction. This is a mathematical referee review. It provides neither a formal verification nor an effective rate for evaluating the limiting speed. The frozen files are unchanged. The target SHA-256 is

`b23f637f3306d04207dd963386fb9799e5a7d5b45a759a6c56c450de32d6ee1d`

The manifest in `results/SHA256SUMS` covers `BRIEF.md` and all 24 frozen TeX files. All 24 match the supplied hashes.
