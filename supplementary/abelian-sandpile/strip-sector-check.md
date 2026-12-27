# strip-sector: check of the text

This report is by an AI model. No person has checked the proof.

[strip-sector.tex](strip-sector.tex): source that was reviewed `fcb311a9ed758a21a333ab15bcbb3488cec742cf292ff07b27aec8e3b5af5c3e`, file here `6ffa9c37753477177545a964d26a3953b47087d7d6b2ffeeac0c1778a194c756`. Line numbers in the report refer to the source.

The file here differs from that source as described in its section "Provenance of this text". No theorem and no step of a proof is changed.

Links in the report to files that are not in this repository are removed. Nothing else is changed in its wording, except that lines naming private folders are left out.

---

## Report of the referee (GPT-6.3 Astra), 27 December 2026

## F10 referee verdict

**Overall verdict — CORRECT.** Both answers to the question in `ORIGINAL.md` are **yes** in the fixed-width strip limit $L\to\infty$. One and the same active class has mass at least $1-e^{-cL}$ under each specified law whenever that law applies in Theorem 1. Under the second law, at least this fraction of the **placements of full columns** have **every** compatible completion in that class. No mathematical repair is needed.

Full proof audit (PDF) · LaTeX source · Whole-proof check

### Material checked

- Frozen manuscript `snapshot/strip.tex`, SHA-256 `fcb311a9ed758a21a333ab15bcbb3488cec742cf292ff07b27aec8e3b5af5c3e`. Matches `snapshot/SHA256SUMS`.

| Manuscript lines | Finding | Verdict |
|---|---|---|
| 42–58, 98–105 | Graph, reversible rule, stationarity of $\mu$, column capacity | **CORRECT** |
| 60–67 | Two-stage law $\nu$ and the $2\times4$ example | **CORRECT** |
| 69–85, 225–235 | Theorem 1 for $\mu$, $\nu$ and the fraction of placements, with the same class | **CORRECT** |
| 88–94 | Absorbing example, possible under both laws | **CORRECT** |
| 107–164 | Lemma 2, including translation and $q=p+4$ | **CORRECT** |
| 169–223 | Lemma 3 for vacancy sets and for bits at exact weight | **CORRECT** |
| 240–271 | Proposition 4, both feasibility criteria | **CORRECT** |
| 274–279 | Integer sequences, feasible subsequences and width two | **CORRECT** |
| 36–40, 282, 287–288 | Answers to F10, sector restriction and scope | **CORRECT** |
| 283–286, 290–302 | Independent verification of the cited papers and bibliographic details beyond the supplied excerpt | **UNDECIDED** |

### Exact match to F10

F10, line 5, specifies a periodic square grid, one transverse edge per column when $M=2$, and a rate-one hop by a particle with exactly one vacant neighbor. The manuscript implements this as a Cartesian product with the two-vertex factor a single edge. Both coordinates are periodic. Sites are labelled, so rotations count separately when they give different configurations. The restriction $L\ge3$ only excludes short lengths irrelevant to the limit.

Write $k=\lfloor M/2\rfloor$, $v=ML-N$ and $\rho_*=1-k/M$, as in F10. Uniformity at fixed $N$ is over independent vacancy sets. For a vacancy $x$ and neighboring particle $y$, replacing $x$ by $y$ in the vacancy set preserves independence exactly when $x$ is the sole vacant neighbor of $y$. After the hop the only vacant neighbor of $x$ is $y$, by the original independence. Rates agree in both directions, giving detailed balance for $\mu$. A component containing an edge is active at every vertex.

F10, line 7, asks for a single class of asymptotically full mass and then asks about **that class** under the initialization. At feasible counts let $t=v/k$, $f=L-t$, and let $H(F)$ count compatible completions with full set $F$, $|F|=f$. Each of $\binom Lf$ placements gets equal mass. A particular completion $X$ has

$$
\nu(X)=\frac{1}{\binom Lf H(F)},\qquad
\mu(X)=\frac{1}{|\Omega_{M,L,v}|}.
$$

The first formula applies on the initialization support, with zero mass elsewhere. The number of configurations in that support is $\sum_F H(F)$. On the $2\times4$ ladder with $v=2$, four placements have two completions each and two have four each. The 16 states have $\mu$-mass $1/16$ each and $\nu$-mass $1/12$ or $1/24$. Thus a bound for one law cannot simply be read off from the other. The manuscript proves each separately. The maximal-column constraint applies only at initialization. Paths for both laws run in the whole independent sector.

### Proof audit in brief

**Proposition 4.** Vacancies must have distinct occupied successors on each row and column. Hence $0\le v\le\min\{Lk,M\lfloor L/2\rfloor\}$. Orient the rectangle with height $m$, length $\ell$ and $h=\lfloor m/2\rfloor$ so $\ell h\le m\lfloor\ell/2\rfloor$. Even $\ell$ permits alternation, including $\ell=2$ after swapping. For odd $\ell$, even $m$ would violate the inequality, and odd $m$ gives $\ell\ge m$. The sets $D_i=i+\{0,2,\ldots,2h-2\}$ modulo $m$ are independent. The union of $D_i,D_{i+1}$ lists $m-1$ consecutive residues once. Use $D_0,\ldots,D_{m-1}$, followed by $(\ell-m)/2$ pairs $D_0,D_1$. At equality $D_{m-1}$ closes to $D_0$. With any added pairs the first follows $D_{m-1}$ legally and the last $D_1$ closes to $D_0$. Deletion gives every smaller integer count.

Within this range $\nu$ exists exactly for $k\mid v$. One full column suffices to break the cycle into runs, each fillable by alternating the two disjoint maximum sets. This includes $f=1$ and the empty filling for $f=L$. If $f=0$, attainment of $v=kL$ forces every column to have $k$ vacancies. Divisibility alone outside the range would fail, for instance at $M=5,L=3,v=6$.

**Lemma 2.** A left sweep beginning at a full pair $0,1$ moves each column $i=2,\ldots,L-1$ into $i-1$. The receiver starts full. Its growing vacancy set remains independent, its left neighbor is empty of vacancies or carries the old set from $i-1$, and the source site is filled. The final pair is $L-1,0$. This is a path implementing a translation on labelled columns. Repeat to align the run at $0,\ldots,4$.

With $0$ kept full, vacancy $j$ in column order starts at $q$ and targets $p=\lceil(j+1)/k\rceil$, row $s=2(j\bmod k)+((p-1)\bmod 2)$. Since $j+1\le k(q-4)$, $p\le q-4$ even at equality. Previously placed vacancies are at or before $p$ and all waiting ones are at or after $q$. The first left slide fills the only potentially conflicting site in $q$. The second leaves the vacancy alone in $q-2$ between full columns $q-3,q-1$. At equality these are $p+1,p+3$. A row change is legal there at every width. The route left through $p+2$ is clear. At $p+1$ the target in $p$ is still occupied. At $p$ the earlier targets are compatible by construction. The full column $0$ separates the ends. This proves the induction even with ties and partial target columns. The endpoint depends only on $M,L,v$. For $v>0$ the route uses an edge. Reversibility connects all such starts.

**Lemma 3.** Use $(K,w)=(k,v)$ for uniform vacancy words and $(1,t)$ for the uniform placement bits. Fix $0<\eta<1$, $b=\lceil24/\eta\rceil$, $L_0=\lceil4b/\eta\rceil$. For $L\ge L_0$ condition on the weights of consecutive disjoint length-$b$ blocks and the entire remainder. From deficit $KL-w\ge\eta KL$, blocks above weight $K(b-6)$ take at most $6KL/b\le\eta KL/4$ and the remainder takes at most $Kb\le\eta KL/4$. Since each block accounts for at most $Kb$, at least $\eta L/(2b)$ blocks are eligible.

For each eligible block and each feasible fixed exterior, leave five full columns first and one last. Fill the middle $b-6$ columns by alternation and delete surplus vacancies, or place exactly the required ones for bits. Equality at capacity works. There are at most $2^{Mb}$ equiprobable fillings, including this success. Earlier failures depend only on the exterior once eligibility is fixed. Averaging over such exteriors leaves conditional success at least $2^{-Mb}$ whenever the history has positive probability. The chain rule bounds failure of every test by $e^{-cL}$ for $c=\eta/(2b\,2^{Mb})$. Lack of a cyclic five-run entails failure of every test. The estimate is uniform in the conditioning.

**Theorem 1.** For $1\le v\le(1-\eta)kL$ and $L\ge L_0$, $\eta L\ge5$ lets us pack $v$ vacancies outside five fixed columns by alternation and deletion. Lemma 2 therefore selects a nonempty active class $\mathcal C_{M,L,v}$. Lemma 3 puts $\mu$-mass at least $1-e^{-cL}$ there. When $k\mid v$, $f\ge\eta L$ and every placement is feasible. The bit estimate puts the same lower bound on the fraction of placements with a run. Every completion of each such placement is in $\mathcal C_{M,L,v}$, so the $\nu$ bound follows without weighting placements by $H(F)$.

**Quantifiers.** For each fixed $M$ and any integer sequence in F10, $v/(kL)\to\lambda=M(1-\rho)/k\in(0,1)$. Choose $0<\eta<1-\lambda$. Eventually all counts meet Theorem 1, with $\nu$ used along every feasible subsequence. No convergence rate or parity restriction is needed. The choice $v=k\lfloor\lambda L\rfloor$ realizes every such density. Once $\mu(\mathcal C)>1/2$ the class is uniquely largest by cardinality. The conclusion concerns access, with no assertion about mixing.

### Scope, repairs and remaining gap

- **No mathematical gap or required change.** F10 leaves the growing length implicit. The manuscript specifies $L\to\infty$. If bounded lengths were allowed to repeat, density convergence alone would be insufficient. At $M=2,L=6,N=8$ the example on lines 89–94 has positive mass under both laws and is absorbing. Each particle in a nonfull column has one vertical and one horizontal vacant neighbor. In a full column it has two horizontal vacant neighbors or none. The pattern repeats for every $6\mid L$ at density $2/3$.
- **Optional precision.** On lines 37–38 say “route the vacancies to the common configuration in Lemma 2.” An arbitrary prescribed independent endpoint would be too strong. At $M=2,L=18,v=12$, alternating twelve nonfull columns followed by six full columns cannot reach the repeated absorbing pattern. On line 76, “In fact, when $k\mid v$” makes the inherited condition explicit.
- **Source boundary.** The supplied F10 confirms the restriction, motivation and pointers to Chatterjee–Mohanty. No other frozen TeX or physics papers were present. The paper-specific descriptions, page references, Guha Ray–Banerjee–Mohanty attribution and bibliographic metadata beyond the excerpt remain independently unverified. No proof uses them. To confine the context to verified text, attribute the pointers to F10 and omit the separate historical claims pending a source check.

**Computed checks.** Direct enumeration over 22 small sizes gave 83,525 states in 161 sectors. All 567,364 directed hops matched the slide rule. On the $2\times6$ example the largest class has $\mu$-mass $7/8$, $\nu$-mass $9/10$ and all completions of $12/15$ placements. Independent path tests included 590 individual routings at $q=p+4$ and 264 instances of exact prefix capacity. The whole-proof check gives ranges and reproducible evidence. The proofs above do not rely on extrapolation from these computations.
