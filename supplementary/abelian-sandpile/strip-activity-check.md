# strip-activity: check of the text

This report is by an AI model. No person has checked the proof.

[strip-activity.tex](strip-activity.tex): source that was reviewed `f4a4f7903e63a3a435211f47d6ff216bab1579d8e5e9c42d6161a980b076aebc`, file here `719aec2044213c9e3a3eb9cf400b301d2fecebf8baebd1fc042c60d4ffe5e783`. Line numbers in the report refer to the source.

The file here differs from that source as described in its section "Provenance of this text". No theorem and no step of a proof is changed.

Links in the report to files that are not in this repository are removed. Nothing else is changed in its wording, except that lines naming private folders are left out.

---

## Report of the referee (GPT-6.3 Astra), 27 December 2026

## Referee report on F11 · Total activity on periodic strips

**Overall verdict on the frozen proof — CORRECT.** For every fixed $M\ge 2$ and every sequence of integer counts $N_L$ with $N_L/(ML)\to\rho\in(\rho_*,1)$, the sector is eventually nonempty and the limiting expected activity exists, is strictly positive and depends only on $M,\rho$. All five leading equivalents are correct. I found no mathematical gap requiring repair in `width.tex`.

**Verdict on the prediction tested in F11 — WRONG as a joint claim.** Its even exponents survive. At odd widths, a positive fraction of the sites remain eligible in the specified limit. The vanishing quantity plotted in the cited paper is the probability of one particular triple.

Put $m=\lfloor M/2\rfloor$, $\nu=M-m$, $\rho_*=\nu/M$ and $\delta=\rho-\rho_*$. Take $L\to\infty$ first, then $\delta\downarrow0$ at fixed $M$.

| Width | Leading equivalent of $A_M(\rho_*+\delta)$ | $\beta_M$ | Frozen theorem, lines 55–87 | Exponent proposed in F11 |
|---|---:|---:|---|---|
| Odd $M\ge3$ | $1/(2M)$ | 0 | CORRECT | WRONG |
| 2 | $\delta$ | 1 | CORRECT | CORRECT |
| 4 | $8\delta^2$ | 2 | CORRECT | CORRECT |
| 6 | $80\delta^3$ | 3 | CORRECT | CORRECT |
| Even $M\ge8$ | $32\delta^3$ | 3 | CORRECT | CORRECT |

### Scope and the gap in the cited argument

I read the original F10 definitions and F11 question before the proof. Lines 20–25 define the exponent by a logarithmic limit. The specific rules at lines 569 and 573–584 override the general activity convention at line 457. The statistic is the fraction of **all sites** occupied by a particle with exactly one vacant neighbor. The measure is uniform on the entire labeled, fixed-$N$ sector with no adjacent vacancies. No claim about reaching that sector or a single communicating class is needed.

I checked Chatterjee and Mohanty (CM) against the supplied `CLG_chains.tex` and [arXiv:1707.09946v1](https://arxiv.org/pdf/1707.09946v1), the version cited at lines 392–399. The [bibliographic record](https://arxiv.org/abs/1707.09946v1) confirms the journal reference and DOI.

* **Odd widths.** In [CM, pp. 8–9](https://arxiv.org/pdf/1707.09946v1#page=8) (source lines 635–699), the assertion before (52) excludes active triples of three minimum-particle columns. That exclusion is false. Figure 3 tracks $\rho_a^*$ from (52), while (55) transfers its power to the total $\rho_a$. The repair is to include all $4M$ compatible minimum triples and compute their probabilities after the thermodynamic limit. Exactly $2M$ give one eligible site each. The calculation below also verifies the linear law for (52) itself.
* **Even widths.** In [CM, pp. 9–11](https://arxiv.org/pdf/1707.09946v1#page=9) (source lines 741–780 and 818–902), the order of the example (58) alone cannot exclude larger contributions or determine the total coefficient in (73). A triple's two ends can require extra particles in the surrounding strip. The repair is to include both endpoint weights, prove the absence of lower powers and count every eligible row. Interpreted as a prefactor for F11, the $1/2$ in (73) is wrong. The exponents in (74) are correct.
* **Exact counts.** The canonical and fugacity partition functions in CM do not by themselves identify the local limit for every prescribed count. Nor is a fixed-$L$ expansion at zero automatically uniform in $L$. For example, the two alternating minimum columns at even width cannot close for odd $L$. Lines 156–213 of the frozen proof supply the conditioning argument for both parities before any small-$z$ expansion.

### Whole-proof audit

Line references below are to `width.tex`. The arguments in this section are mathematical checks. The finite computations under “Independent checks” are separate tests.

#### Model and column representation, lines 42–53 and 90–111 — CORRECT

If $x$ hops into the isolated vacancy $y$, every neighbor of the new vacancy $x$ is occupied. At $y$ the only vacant neighbor is now $x$. This gives closure and a rate-one inverse, hence detailed balance. The two horizontal neighbors are distinct for $L\ge3$. The transverse neighbor set has size one at $M=2$ and size two otherwise.

A column is its set $a$ of vacant rows, independent on the transverse graph. Compatibility $a\sim b$ is disjointness. The full column is $e=\varnothing$. The maximum vacancy count is $m$, achieved by alternating rows. Thus $d(a)=m-|a|$ counts particles above $\nu$, and a labeled closed word has charge $k=N-\nu L$. Averaging $F(a,b,c)$, the number eligible in the middle column divided by $M$, over all $L$ centers counts each eligible particle once.

#### Lemma 1, lines 113–153 — CORRECT

Write $T_{ab}=\mathbf1_{a\sim b}z^{d(b)}$. Its $e$ row dominates every row, and $(T^2)_{ac}\ge z^{m+d(c)}>0$ via $e$. The constraints $Tx\ge sx$, $0\le x\le1$, $x_e=1$, $s\ge0$ admit $s=0,x=\mathbf1$ and form a closed set with $s\le\sum_b z^{d(b)}$. At a maximum of $s$, if $Tx-sx$ has any positive entry, $T^2(Tx-sx)>0$ in every coordinate. Then $y=T^2x>0$ has $y_e=\max_a y_a$, and $\min_a(Ty)_a/y_a>s$. Normalizing $y$ contradicts maximality. Thus $Tx=sx$ and $s^2x=T^2x>0$, giving $\lambda=s>0$ and $h=x>0$.

For two positive eigenvectors, comparison at the two extreme coordinate ratios forces equal eigenvalues. Strict positivity of $T^2$ forces equality of all ratios. This proves uniqueness with $h_e=1$ and hence rotation invariance. As $z$ tends to a positive value, any subsequential limit of the bounded solutions still solves the eigen-equation and is positive by the square argument, so uniqueness gives continuity. Now $P_{ab}=T_{ab}h_b/(\lambda h_a)$ sums to one over $b$, and $\pi_a=z^{d(a)}h_a^2/D$ gives symmetric flow
$$
\pi_a P_{ab}=\frac{\mathbf1_{a\sim b} z^{d(a)+d(b)} h_a h_b}{\lambda D},
\qquad D=\sum_a z^{d(a)}h_a^2.
$$

Two disjoint minimum columns give $\lambda h_a\ge h_b$ and its converse with $a,b$ exchanged, hence $\lambda\ge1$. Since $h\le1$ and $\lambda=\sum_b z^{d(b)}h_b$, the sum of $h$ on the minimum set $\mathcal G$ is at least $1-O(z)$. Consequently $D\ge(\sum_{\mathcal G}h)^2/|\mathcal G|$ stays positive and $\mu=\sum\pi_a d(a)\to0$. At infinity only $e$ has charge $m$, and its term $z^m$ dominates. Thus $\mu\to m$. Continuity gives every interior mean, with $0<\mu<m$ at finite positive $z$.

#### Lemma 2, lines 156–213 — CORRECT for every prescribed interior sequence

**Concentration (170–187).** Fix any $z>0$ with $\mu(z)=M\delta$ and any bounded triple observable $f$. From $(a,b)$, appending $e,c,d$ reaches any compatible $(c,d)$ in three steps with positive probability. The pair kernel $K$ thus has $K^3>0$ and stationary law $q(a,b)=\pi_aP_{ab}$. The maximum principle makes $\ker(I-K)$ the constants. The range of $I-K$ has codimension one and is annihilated by $q$, so it contains $w-\bar f$ for $w(a,b)=\sum_c P_{bc}f(a,b,c)$ and $\bar f=qw$. With $(I-K)u=w-\bar f$, the increment
$$
Y=f(a,b,c)-\bar f+u(b,c)-u(a,b)
$$
has conditional mean zero. For $|Y|\le B$, $|t|\le1$, Taylor's remainder bounds its conditional exponential moment by $\exp(t^2 B^2 e^B/2)$. Iteration adds at most $2|t|\|u\|_\infty$ to the log bound for the uncorrected sum. Small fixed $t$ of either sign gives the asserted exponential tails uniformly over starts.

**Closure and weights (189–193).** Sum the path measures with unit mass for each starting pair. For a labeled word $X_1,\ldots,X_L$, closure uniquely forces $(X_{-1},X_0)=(X_{L-1},X_L)$, even for a word of smaller period. The transition product telescopes to $z^{\sum_i d(X_i)}/\lambda^L$. Thus closure gives the cyclic grand canonical weights (the factor $z^{\nu L}$ cancels), and additionally fixing the charge gives the uniform canonical law. No rotation multiplicity or initial stationary weight remains.

**Cost of conditioning (195–209).** Write $k_L=N_L-\nu L$, so $k_L/L\to\mu$. Start at $(e,e)$ and set $s=\lfloor\eta L\rfloor$ for fixed $0<\eta<1$. With $S$ the first $L-s$ charges summed, the concentration result applied to $f(a,b,c)=d(c)$ gives
$$
\frac{k_L-S}{s}=\frac{k_L/L-(1-s/L)S/(L-s)}{s/L}
 \ \longrightarrow\ \mu\quad\text{in probability}.
$$
Since $0<\mu<m$, eventually $3m\le k_L-S\le sm$ with probability at least $1/2$. The first reserved $e$ separates the prefix from the fill, and the final two $e$'s close the pair. These cost $3m$ in total. In the $s-3$ other columns alternate subsets of two disjoint minimum sets. Each integer $0,\ldots,m$ is freely available at each position by choosing the subset size, so there is no congruence restriction. Each good prefix has at least one such extension, of conditional probability at least $p^s$ for the least positive entry $p$ of $P$.

If $B_L$ denotes the restricted mass, $p^s/2\le B_L\le\#\{\text{compatible pairs}\}$. This proves eventual feasibility. The lower limit of $L^{-1}\log B_L$ is at least $\eta\log p$ for **every** fixed $\eta$, hence is at least zero, and the upper limit is at most zero. This step allows arbitrarily slow convergence of $k_L/L$.

**Local law and positivity (159–167, 209–212).** Dividing the summed exponential tails by $B_L=\exp(o(L))$ still gives convergence to zero. Closure alone has mass at least $B_L$, so the same reasoning also covers the periodic grand canonical law. Boundedness gives convergence in mean. Cyclic translation turns the empirical triple average into the expectation at any specified position, including triples straddling the join. Multiplication gives, for $a\sim b\sim c$,
$$
p_z(a,b,c)=\pi_aP_{ab}P_{bc}
 =\frac{z^{d(a)+d(b)+d(c)}h_a h_c}{\lambda^2 D}.
$$
Thus the limit of the canonical activity is $\sum F p_z$ for any matching $z$. This also proves independence of the choice of parameter. Every compatible triple has positive weight. A column with one vacancy between two full columns supplies an eligible particle for every $M$. This proves strict positivity throughout the open interval.

#### Minimum columns and Lemma 3, lines 216–253 — CORRECT

At even width the only maximum vacancy sets are the two parities, each compatible only with the other among minima. At odd width the $m$ gaps after vacancies must contain $m+1$ particles, with one gap of length two and all others of length one. The unique occupied pair gives $M$ rotations. A disjoint maximum set must take the $m-1$ isolated particles and one of the two endpoints. Thus $(g,r)$, the number of minima and the number of minimum neighbors per minimum, is $(2,1)$ or $(M,2)$ respectively.

Rotation makes $h$ constant on $\mathcal G$. Its lower bound there before rescaling is $(1-O(z))/g$. Rescaling to $h|_{\mathcal G}=1$ preserves $P,\pi,p_z$ and leaves $h$ bounded. In the eigen-equation the positive-charge part is uniformly $O(z)$ for fixed $M$. Applying it first on $\mathcal G$ and then on each $a$ gives
$$
\lambda=r+O(z),\qquad h_a=n_a/r+O(z),\qquad D=g+O(z),
$$
where $n_a$ counts compatible minima. Only charge one enters the linear term of the mean, so
$$
\delta=\kappa_M z+O(z^2),\qquad
\kappa_M=\frac{1}{Mg}\sum_{d(a)=1}(n_a/r)^2.
$$
Removing one vacancy from a minimum preserves compatibility with its minimum neighbor, proving positivity. At width two only $e$ contributes, with $n_e=2$, giving $\kappa_2=1$. At even $M\ge4$ the nonzero terms come from $M$ distinct parity sets missing one row, each with $n_a=1$. Hence $\kappa_M=1/2$ there.

Any matching $z$ must tend to zero as $\delta\downarrow0$ by positivity on compact subintervals and the limit at infinity. Then $z=O(\delta)$ and substitution gives $z=\delta/\kappa_M+O(\delta^2)$. No monotonicity or uniform mixing down to $z=0$ is assumed.

#### Lemma 4 and the CM comparison, lines 82–87 and 255–273 — CORRECT

At odd width each of the $Mr^2=4M$ ordered minimum triples has probability $1/(4M)+O(z)$, and the other triples have total probability $O(z)$ since $M$ is fixed. Conditional on the center in the limiting minimum law, the two flanks make independent fair choices. Only the occupied pair in the center has one vertical vacancy per endpoint. All other particles have two. When the flanks leave the same endpoint occupied, just that endpoint is eligible. Different choices give none. Thus
$$
A_M(\rho_*+\delta)=\frac{1}{M}\frac{2M}{4M}+O(\delta)
=\frac1{2M}+O(\delta).
$$
At $M=3$ the specified vacancy rows $(1,0,1)$ leave row 2 eligible and have limiting probability $1/12$. The total is $1/6$.

The ordered triple in [CM (52)](https://arxiv.org/pdf/1707.09946v1#page=8) has two minimum ends and a middle minimum with one vacancy filled. The filling preserves compatibility on both sides. In the limiting law its probability is $z/(\lambda^2D)=z/(4M)+O(z^2)$, hence asymptotic to $\delta/(4M\kappa_M)$. This also bypasses a problem in the justification of (54). The matrix $C_\nu=\Pi_\nu T_{\mathrm{CM}}$ has zero rows outside the minimum sector. For odd $M\ge5$ the displayed $\nu_1,\nu_3$ share a vacancy in the fifth row (counting from one), so the entry claimed to be one is zero. The endpoint formula supplies the positive linear coefficient directly.

#### Ladder, lines 279–283 — CORRECT

A minimum middle column already has one vertical vacancy beside its sole particle. Both flanks must be full for that particle to move, since a compatible nonfull flank has its vacancy in the particle's row. That costs two. With a full middle and total charge one, the two minimum flanks must have different vacancy rows to give activity. Each of the two orders then gives **two** eligible particles, hence $F=1$. Each has probability $z/2+O(z^2)$. This yields $A_2=z+O(z^2)=\delta+O(\delta^2)$.

#### Even widths from four onward, lines 285–367 — CORRECT

Count a triple once per marked eligible row $i$ in the center. With $s=d(a)+d(b)+d(c)$ its contribution per mark is $z^s h_a h_c/(M\lambda^2D)$. A minimum center gives every particle two distinct vertical vacancies, so $d(b)\ge1$. An end contained in one parity is called pure in the proof. A nonempty pure end has $h=1+O(z)$, a mixed end has $h=O(z)$, and the empty vacancy set costs $m$. That last case forces $s\ge m+1$, above degree two at $M=4$ and degree three at $M\ge6$. We can therefore use unique parity labels for the pure ends retained. With two such ends the coefficient per mark is $1/(2M)$ at degree $s$.

**Lemma 5, opposite parities (309–318).** All three vacancy sets are pairwise disjoint, so $3m-s\le2m$. Only $s=m$ for $m=2,3$ is relevant. Equality partitions the rows, making each central particle see one horizontal vacancy. To mark $i$, the set $b$ must avoid $i-1,i,i+1$. The remaining path has one or three vertices, with respectively two or five independent sets including the empty set. Each choice determines both ends for each parity order. Both are nonempty because the excluded rows represent both parities. Multiplying by $2M$ for order and mark yields coefficients 2 and 5.

**Lemma 5, same parity (321–341).** Let $P$ be the common parity, $Q=P^c$, $U=P\setminus a$, $W=P\setminus c$, $S=b\cap P$, $R=Q\setminus b$. Compatibility gives $S\subseteq U\cap W$ and $s=|U|+|W|+|R|-|S|$.

* If $S=\varnothing$, an occupied $Q$ row sees no vacancy. For $i\in P$ three of the four possible neighboring vacancies must be omitted. They cost three, leaving no other omissions at the cutoff. The marked row fixes $P$, and there are four choices of the surviving vacancy. All are legal, with at least one omission in $Q$ and nonempty ends. The $4M$ marks contribute $2z^3$ at leading order for $m\ge3$.
* Otherwise $|R|\ge2$ and $s\ge |S|+|R|\ge3$. Equality forces $S=U=W=\{j\}$ and $R=\{j-1,j+1\}$. Both rows of $R$ see exactly the vertical vacancy $j$. Every other central particle sees two horizontal vacancies. There are $M$ choices of $j$ and two marks each, contributing $z^3$ for $m\ge3$.

Neither case enters degree two. The pure contributions are therefore $2z^2$, $8z^3$, $3z^3$ to leading order at widths four, six and larger even widths.

**Lemma 6, mixed ends (345–367).** At width four no independent vacancy set is mixed, so the stated $O(z^3)$ bound holds with zero contribution. For $m\ge3$ a mixed end costs at least one charge and one extra power through $h$. With $d(b)\ge1$, degree at most three requires exactly one mixed end and $s=2$. Reverse if needed so that $c=P$ is minimum. Then $b=Q\setminus\{i\}$ and $d(a)=1$. Every $P$ row sees $c$ vacant and at least one vertical vacancy. Only $i$ can move, and needs $i\in a$. Disjointness from $b$, exclusion of the two neighbors of $i$ and size $m-1$ force
$$
a=\{i\}\cup(P\setminus\{i-1,i+1\}).
$$
This set is legal and mixed. There are $2M$ marks including reversal. Since $n_a=0$, the first-order eigen-equation gives $h_a=t z+O(z^2)$ where $t$ counts compatible pure charge-one columns. In $Q$ only $Q\setminus\{i\}$ works. In $P$ there are just two available rows, which suffice for $m-1$ vacancies only at $m=3$. Thus $t=2$ at six and $1$ thereafter. The $2M$ marks give precisely $t z^3$ at leading order. Two mixed ends are beyond the cutoff.

#### Summation and logarithmic limits, lines 369–390 — CORRECT

| Contribution to the indicated coefficient of $A_M$ | $M=4$, degree 2 | $M=6$, degree 3 | Even $M\ge8$, degree 3 |
|---|---:|---:|---:|
| Opposite pure ends | 2 | 5 | 0 |
| Same pure ends | 0 | 3 | 3 |
| A mixed end | 0 | 2 | 1 |
| Total in $z$ | 2 | 10 | 4 |
| Total in $\delta$ | 8 | 80 | 32 |

The cases are disjoint and exhaustive at the retained orders. Higher terms are $O(z^{j+1})$ at leading degree $j$ by boundedness, the estimates above and finiteness at fixed width. The density conversion multiplies the displayed $z$ coefficients by $2^j$. For comparison, the **single** ordered pattern in [CM (58)](https://arxiv.org/pdf/1707.09946v1#page=10) has leading probabilities $z^2/2,z^3,z^3/2$ in those columns, by the same endpoint factors. The sum over marks is essential. Every leading coefficient is positive, so $\log A_M/\log\delta$ tends to the power shown in the verdict table, including zero for the positive constant at odd widths.

**Repairs to the submitted proof.** None required. Two optional clarifications would make the proof easier to check. After line 192 one can state that before imposing the count, the closed mass is $\operatorname{tr}(P^L)=\lambda^{-L}\operatorname{tr}(T^L)$, and is at least $B_L$. At line 350 one can dispose of $M=4$ explicitly by observing that opposite parities on a four-cycle are adjacent, then restrict the $2M$ mixed incidences to $m\ge3$.

### Independent checks

#### Widths two and three by conditioning on the center (proved)

In these two widths the only columns are $e$ and the $M$ singleton vacancy sets. With $h=1$ on singletons and $x=h_e$,
$$
\lambda=M-1+zx,\qquad \lambda x=M+zx,\qquad D=M+zx^2,\qquad \delta=\frac{zx^2}{MD}.
$$
Given the middle, the two flanks are independent with the same transition law by reversibility. With a singleton middle, each of its $M-1$ particles has one vertical vacancy and each flank is vacant at that particle with probability $1/\lambda$. With a full middle the horizontal vacancy probability per flank is $p=1/(\lambda x)$. Thus the exact limiting fraction is
$$
A_M=\frac{M-1}{D}(1-1/\lambda)^2+
     \frac{zx^2}{D}\,2p(1-p).
$$
At width two $x\to2$, giving $A_2\sim z\sim\delta$. At width three $\lambda\to2$, giving $A_3\to1/6$. This check uses a single transverse neighbor on the ladder.

#### Exact finite canonical counts (computed)

For a torus graph $G$, write $I_G(t)=\sum_H q_H t^H$ for the independence polynomial of its vacancies, $H=ML-N$. For the origin $o$ and a neighbor $v$, the number of configurations allowing the hop $o\to v$ is
$$
[t^{H-1}]I_{G-(N[o]\cup N[v])}(t),
$$
where $N[u]$ is the closed neighborhood. Fix the vacancy at $v$ and forbid all other vacancies in those two neighborhoods. The events are disjoint over $v$. Summing and dividing by $q_H$ gives the exact fraction by translation invariance.

I used $I_G=I_{G-u}+tI_{G-N[u]}$ and compared against a separate cyclic column count. The latter uses $C_{ab}=\mathbf1_{a\sim b}t^{|b|}$, $\operatorname{tr} C^L$ and the marked products $C_{ab} C_{bc}(C^{L-2})_{ca}$. Counts of configurations and separate horizontal and vertical numerators agreed in **184 feasible sectors on 22 tori**. The sizes were $2\le M\le6$, $3\le L\le6$, $ML\le30$, plus $(7,3),(8,3),(8,4)$. Here are examples from the exact count.

| $(M,L,H)$ | $q_H$ | Horizontal at $o$ | Vertical at $o$ | $A_{M,L,ML-H}$ |
|---|---:|---:|---:|---:|
| $(2,3,1)$ | 6 | 2 | 1 | $1/2$ |
| $(2,4,3)$ | 8 | 0 | 0 | 0 |
| $(3,4,4)$ | 18 | 0 | 4 | $2/9$ |
| $(4,5,7)$ | 200 | 26 | 4 | $3/20$ |
| $(6,5,10)$ | 5580 | 650 | 256 | $151/930$ |
| $(8,4,13)$ | 1152 | 4 | 4 | $1/144$ |

#### Boundary sequences and order of limits (proved as a check)

At $M=2$ with even $L\ge4$ and $k=1$, the single full column has identical flanks by alternation. Activity is zero despite $\delta_L=1/(2L)>0$. Thus the equivalent $A_2\sim\delta$ cannot be used uniformly in a simultaneous limit. The theorem correctly takes the limits in sequence.

One can still check the **unscaled** activity along any feasible sequence approaching an endpoint. At density tending to one, each vacancy accounts for at most four eligible particles, giving limit zero. At density tending to $\rho_*$, at most $k_L=o(L)$ columns are nonminimum. For even widths every eligible triple meets one, giving $A_{M,L,N_L}\le3k_L/L$.

For odd widths the two minimum neighbors of $a$ are its rotations by $\pm1$, so their graph is the odd cycle on $M$ labels. For fixed $R$ the probability of a nonminimum in a radius-$R$ window is at most $(2R+1)k_L/L$. Otherwise, given its endpoints and exterior, the window is a uniform walk between the endpoints in this cycle, since every interior column has the same charge. For simple random walk $W$ on the cycle, the probability of a compatible central minimum triple given endpoints $u,v$ is
$$
\frac{(W^{R-1})_{ua}(W^{R-1})_{cv}}{4(W^{2R})_{uv}}.
$$
The Fourier modes have eigenvalues $\cos(2\pi j/M)$, of modulus below one except at $j=0$. Hence the fraction tends uniformly to $1/(4M)$ as $R\to\infty$. Taking $L\to\infty$ first at fixed $R$ then increasing $R$ gives $1/(2M)$ for the activity. This independent check uses no conditioning at $z=0$.

#### Leading coefficients without the pure and mixed classification (computed)

I counted compatible **nine-column** words, marking row zero of the central column and requiring the two outermost columns to be minimum. The integer calculation retains total charges through three. For each center, extend four times on each side, tracking total charge and whether the first neighbor has a vacancy at row zero. Combine the two counts when the marked site is occupied and the two horizontal indicators plus the number of distinct vertical vacancies sum to one.

The test captures the leading term. In the stationary chain a nine-column word of charge $j$ has weight $z^j h_{\mathrm{left}}h_{\mathrm{right}}/(\lambda^8D)$ by telescoping. At even widths an eligible central triple costs at least one. When the whole word costs at most three, each of the two remaining groups of three columns therefore contains a minimum. If an outermost column were nonminimum, continuing from such a minimum with alternating minima would lower the charge without changing eligibility. Thus every least-charge eligible word has two minimum ends, with both $h$ factors one. All other words are higher order since $h$ is bounded. At odd widths degree zero already has minimum ends. Likewise a center of charge one at total charge one forces minimum ends.

Let $B$ count all words of charge zero, $U$ count words of total charge one with that charge at the center, and $(H_j,V_j)$ count horizontal and vertical marks at the first nonzero degree $j$. Then $B=gr^8$, $\kappa_M=U/(MB)$ and the coefficient in $z$ is $(H_j+V_j)/B$. There is no additional factor $1/M$ for a fixed site.

| $M$ | $B$ | $U$ | $j$ | $(H_j,V_j)$ | Leading coefficient in $\delta$ |
|---|---:|---:|---:|---:|---:|
| 2 | 2 | 4 | 1 | $(2,0)$ | 1 |
| 3 | 768 | 576 | 0 | $(0,128)$ | $1/6$ |
| 4 | 2 | 4 | 2 | $(4,0)$ | 8 |
| 5 | 1280 | 2880 | 0 | $(0,128)$ | $1/10$ |
| 6 | 2 | 6 | 3 | $(16,4)$ | 80 |
| 7 | 1792 | 5824 | 0 | $(0,128)$ | $1/14$ |
| 8, 10, 12 | 2 | $M$ | 3 | $(4,4)$ | 32 |
| 9, 11 | $256M$ | 9792, 14784 respectively | 0 | $(0,128)$ | $1/(2M)$ |

All lower marked counts were zero at the indicated widths. These are finite checks of the analytic counts, with no extrapolation to untested widths.

### File identity and reproducibility


```text
SHA-256                                                           File
f4a4f7903e63a3a435211f47d6ff216bab1579d8e5e9c42d6161a980b076aebc  snapshot/width.tex
ecf8232f014eab947d5df84dcc5037ca424b4cb9d9d2638764226cdd57a7802d  snapshot/physics-conjectures.md
5bec5302e92ec08a7ddd05b27238dd77f52a6a6138e4ec94cf110e1b24de5e8a  snapshot/arxiv-source.tar.gz
7292b9abc2b92f91b83a1e21db091797bcfd673cf038ab85080183db4261daf8  CLG_chains.tex (inside archive)
728ca81c57e593c11b86e5fa1b78ca9e8d136bad1bfac8d8f0c49ba377669bc4  snapshot/SHA256SUMS
79b7c0b5c47a86aa6365f9ae7021c4c49ebfe140ef76c6c238c1aaea23a221af  BRIEF.md
c2838ae381e14c7fe6093299cefce2bd5aa2b2742e22206f4cfe4d7bc821d547  work/blocks.py
277df6c767c794e2c1364c857b681e44811d5ca5a61786957ab60a8871abf8d7  work/torus.py
```

Both tests use only the Python standard library. From the task directory the commands are `nice -n 19 python3 -B work/torus.py` and `nice -n 19 python3 -B work/blocks.py`.
