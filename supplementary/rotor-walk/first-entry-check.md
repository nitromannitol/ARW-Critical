# first-entry: checks of the three parts and referee report

These checks were written by AI models. No person has checked the proofs. The text [first-entry.tex](first-entry.tex) puts together three texts which stood in this folder, each with its own check. It was put together by script on 23 December 2026. The merged text was compared with its sources and was not checked again.

| In this text | SHA-256 of the checked source | SHA-256 of the same source as published before |
|---|---|---|
| Sections 1–4 | `dead750fde77d2965f744994287aac5df0a3bd3d45ac4b258af723390f26bed9` | `4b70436b1ed49fd9aa991ccf86463e3ac32a22c97ad9ad4191ce882be236d12e` |
| Sections 5–10 | `e85e5d22474f2216da0c223f7f6fe2fce92cfb4c22c54e1b3af9ba918dc2c711` | `b14bd744c0b3f51f009d8c53fd72be6eb1e5b58543a9c139617bea592599a74e` |
| Sections 11–15 | `fd556e8cd78adf4efa8fa08ca14dd3211ba0c2e1ee10d3c3c846d8aa767ff7e3` | `4db7aa552c26b94b838179696b5ddd6633e2c9b14f24886a5a2c8008b46ed0ae` |

The file here has SHA-256 `fd6e41074538ff1191816b2de0008fe0451f14f5087dc793e579d2659c1557c7`.

Each file published before differed from its checked source only by three comment lines at the top, the label on every page, the notice on page 1, the section "Provenance of this text" and the document data. The merged text differs from the three published files in these points.

- The title has the added words "with a rate", the abstract is written from the three summaries, and the section "Provenance of this text" is new.
- Two headings open the second and third part: "Elementary derivation of the two inputs" (Section 5) and "A quantitative bound on first-entry errors" (Section 11).
- References from one part to another are now numbers of this text, with new labels; "the main paper" and "this supplement" are reworded accordingly. The last paragraph of the first part, on the two supplements, now names sections, and its sentence on their own checks is removed.
- The theorem and the lemma of the third part are now numbered (Theorem 5 and Lemma 6), and its displays (A)–(G) are (Q1)–(Q7).
- The closing sections of the second and third part, with the writing agent's own checks, are not repeated in the text. They are Reports 2 and 3 below.
- Page breaks of the second and third part are removed, and one macro used there is added to the preamble.

The reports below are the earlier ones, with their words and objections unchanged, except that names of the three old files are replaced by section numbers. They read the three parts as separate texts. In them, the equation numbers, Theorem 1, Proposition 2 and Lemmas 3 and 4 of the first part are those of this text, and so are the letters of the displays of Sections 5–10. Where they speak of Sections 11–15, (A)–(G) are (Q1)–(Q7) here. Line numbers and page numbers are those of the earlier files. "The main paper" means Sections 1–4.

Report 1 is the own check of the agent that wrote the first part, followed by a referee report by a separate AI agent on all three parts. It was converted from LaTeX to Markdown in its first half; in the referee report, quotations of the working instructions are omitted, the rows of the source table for working files are removed, paths are cut down to file names and links to files that are not in this repository are plain words. Files named below are not in this repository. Reports 2 and 3 were converted from LaTeX to Markdown; the files under `work/` that they name are not in this repository. No objection or limit was removed.

---

# Report 1: Sections 1–4, and the referee report on all three parts

**Part 1: check of the whole proof**

**Whole-proof check**\
First-entry sectors in aligned rotor-router aggregation

I checked the six-page text of Sections 1–4 against the model and the uniform quantifiers in `BRIEF.md`. I find that the proof establishes all four sectors. The equation numbers below refer to that proof. I checked the argument on paper and separately checked several finite steps in Lean. The paper proof stands independently of the computations.

# Model and analytical estimates

**Which visits count.** I checked the convention against Levine and Peres (2009), Section 1. The first unit at each site stays, so the first *departure* occurs on the second visit. Its direction is $\mathsf E$. After $4q+s$ departures, $0\le s\le3$, the counts are $q+\mathbf 1_{\{i(d)\le s\}}$, verifying the floor formula and (2). The term $n\mathbf 1_{\{x=0\}}$ counts starts, including particle 1. An infinite walk in the finite set of occupied sites would have a nonempty finite set of infinitely visited sites closed under all four moves, an impossibility. If the last step from $x$ arrives at $y$ and $y$ has positive departure count, either the same walk next leaves $y$ or all its departures occur later. Hence following last arrows strictly increases the departure times wherever the arrows continue.

**Published inputs.** I checked the two results used in the proof against the local copies. In Levine and Peres, *Laplacian growth, sandpiles, and scaling limits*, arXiv:1611.00411v1, Section 4, p. 11, Theorem 4.1, display (15), both errors are $C\log r$ for a simple mechanism in $\mathbb Z^d$ and arbitrary initial rotors. Here $d=2$, $n=\pi r^2=\lfloor\pi r^2\rfloor$, all starts are at $0$, and every period uses all four neighbors once. For the kernel, Levine and Peres, *Strong spherical asymptotics for rotor-router aggregation and the divisible sandpile*, arXiv:0704.0688v5, Section 2, pp. 7--8, (1), its following Laplacian identity, and (4), use $\Delta/4$ and $g\sim-(2/\pi)\log |x|$. Thus $K=-g/4$ has $\Delta K=\delta_0$, log coefficient $1/(2\pi)$ and an additive constant plus $O(|x|^{-2})$ as the remainder.

**Gradient estimate.** I independently obtained the sign of the error by subtracting departures from incoming steps. The result is $\mathbf 1_A-n\delta_0=\Delta U+\sum_d b_d(x-d)$. Since $\sum_d b_d(x)=0$, subtracting $\Delta Q$ gives exactly the formula in Lemma 3. The quadratic part of $Q$ has Laplacian one before truncation. At distance at most two from the circle the kernel error after multiplication by $n$ is $O(1)$ and both constant and linear radial terms cancel. Thus truncation gives a bounded error at the edge. The source singularity cancels exactly at zero. Both $U$ and $Q$ have finite support, so moving differences to the kernel in the convolution introduces no harmonic remainder.

On a dyadic distance range $R$ to $2R$, a mixed second difference of $K$ costs $O(R^{-2})$ at $O(R^2)$ possible sites. A first difference costs $O(R^{-1})$ on at most $O(R\log r)$ sites of the annulus. For the latter count the derivative of the radius with respect to the larger absolute coordinate has magnitude at least $1/\sqrt2$ on each fixed-sign part. Bounded distances have bounded cost. Summing proves the claimed $O(\log^2 r)$ unit estimate. A coordinate path between the endpoints in (3) has length at most $\sqrt2|x-y|$ and fits in $B_{3r}$ since $2\sqrt2<3$. The exterior endpoint in (4) has zero $U$ and $P$, so the same bound gives (4).

# The boundary comparison

**Where radial control applies.** For $r/3\le s\le r$ the ratio $-P'(s)/(r-s)=(r+s)/(2s)$ lies between one and two, with its limiting value at $r$. Thus (4) gives the two estimates in (5) because $F-4U\in\{0,1\}$ and $\log^2r\le L^{1/2}$. For $|x|\ge r/2$, $|w|\le L^{10}$, $\widehat{x}\cdot w\ge c$, I used $$|x|-|x-w|=\frac{2|x|\widehat{x}\cdot w-|w|^2}{|x|+|x-w|}.$$ The error from the projection is $O(L^{20}/r)=o(1)$. When $h(x)>0$ the shifted radius is still at least $r/3$ and the gain in $P$ is at least $ch(x)/2$. The error in (6) is $O(L^{1/2})$ for fixed $w$ and $O(L^{10+1/2})$ for the whole family. These are $o(L)$ and $o(L^{12})$, respectively. Strict increase of $U$ implies strict increase of $F$, even when the smaller $U$ is zero.

**Checking the cut in (7).** I redid the count with only the positive excesses $c_d(x)=(m_d(u(x))-m_d(u(x-w)))_+$. They vanish off $D_w$. For $x\in B$, their incoming sum is at least $F(x)-F(x-w)$ since the source difference there is $-n\mathbf 1_{\{x=w\}}\le0$. Their outgoing sum is $F(x)-F(x-w)-\mathbf 1_{\{F(x-w)=0\}}$. At a site lacking a last arrow the latter indicator is one. If an arrow leaves $B$, its last exit uses an index strictly above $u(x-w)$, so the external outgoing sum includes at least one. Canceling internal edges pays for all such sites from outside $B$. A neighboring vertex $y$ pays at most $\sum_d c_d(y)\le F(y)$ even with several edges into $B$. A component missing the origin would have no external payment, forcing last arrows everywhere inside it and a cycle. This proves connectivity for the entire positive set when nonempty.

**Geometry of the first path.** Only $v,\eta$ are fixed in the contradiction for Proposition 2. By (1), (6) a path in $D_v$ cannot go from near radius $r$ to radius $r/2$ within the positive arc. The first exit end can be fixed on a subsequence. Choose the interior direction $\nu$ after this choice. Its constant $b$ in (8) is then fixed throughout that subsequence. Indeed the product of the unnormalized form with its conjugate is $(qd_1+pd_2)^2-2d_2^2$, nonzero for a nonzero integer pair. The normalized directions are dense by choosing $q$ large and rounding a desired slope times $q$ minus $\sqrt2$.

Backtracking along the first path causes no problem. Take its first crossing of the farther endpoint of a smaller interval about $\nu$, and the last crossing of the nearer endpoint before that. Within a step of these endpoints the signed $t$ values have opposite signs and size at least a fixed positive multiple of $r$. They change by at most one. While $|t|\le\sqrt r$ on this passage, $\nu\cdot x>0$ and $s-h=t^2/(|x|+\nu\cdot x)=O(1)$. Thus the needed crossing points are in $R$. This uses no monotonicity of the path's angle.

# One directed path and the changing translation

**Uniformity over translations.** In $R$ and its one-step enlargement, $H=o(\sqrt r)$ and $|t|\le\sqrt r+1$. The unit normal differs from $\nu$ by $O(r^{-1/2})$, so uniformly over $\mathcal W$ the scalar product error is $O(L^{10}/\sqrt r)=o(1)$. Equation (6) excludes positive differences next to the inner long side, and (1) excludes all visits next to the outer one. Each short side has $O(H)$ neighboring sites. By (4) each contributes at most $O(H^2)$ to (7), so for each shift the exceptional count is $O(H^3)$. This treats arrows that would stop the path as well as arrows that would leave the comparison set. I obtained the following bounds independently. $$\begin{array}{lr}
 \text{Number of shifts} & O(L^{20})\\
 \text{Size of the union }J & O(L^{20+36})\\
 \text{Total length excluded in the }t\text{ coordinate} &
 O(L^{20+36+10})=o(\sqrt r).
 \end{array}$$ The covering argument therefore leaves a real $t$ value, and the first path provides a site within one of that value. This site can start a different, directed path. The last arrows are those of the very same aggregate for all shifts. The gap $2L^{10}-1-L^9>0$ ensures that all $L^9$ steps stay away from $J$. At any current site in $B_v\setminus J$ the next step exists and stays in $B_v$. At a site also in $D_w$ the same step stays in $B_w$. This proves (9) without assuming that any two different aggregates have matching arrows.

**Induction across blocks.** The original comparison $v$ holds from start to end of this directed path, so the count bound uses $L$ rather than $H$. There are $L^9+1$ distinct vertices, by acyclicity. Put $M=L^3$ and $K_*=L^6$. For $0\le k\le K_*$ the induction statement is that at vertex $kM$, indexed from zero, there is a shift $w_k$ such that $$|w_k|\le |v|+kM,\qquad
 \nu\cdot w_k\ge\nu\cdot v+kb/M,\qquad
 F(x_{kM})>F(x_{kM}-w_k).$$ At zero take $v$. By (9) the strict inequality holds with $w_k$ through the next $M$ vertices including the block start. Since $F=O(L^2)$ is integer valued, two distinct sites in the block have the same count. Either order along the path is allowed. Call the one with larger projection $y$, the other $x$. The new shift is $w_k+y-x$, and $y-(w_k+y-x)=x-w_k$. Its additional length is at most $M$, and its projection gain is at least $b/M$. Hence it is in $\mathcal W$ and the strict inequality at $y$ persists to vertex $(k+1)M$. This uses only shifts covered before the starting site was chosen.

At the extra vertex $K_* M$ the shift has projection at least $bL^3$. The direction replacement and curvature errors in the depth are $O(L^{10}/\sqrt r+L^{20}/r)=o(1)$. The shifted site stays in the annulus of (5), since the whole shift is $o(r)$, and has depth at least $bL^3/2$ for large $r$. The comparison would require a count of order at most $L^2$ to exceed a count of order at least $L^6$. This contradiction proves Proposition 2 with its stated uniformity.

# Recovering the first entries

**Quantifiers.** Ahmed's README uses strict angular cutoffs. A site satisfying the earlier prompt's weak inequalities at any positive margin satisfies the strict ones at half the margin. This gives one radial threshold for either form. A fixed positive angular margin gives a strict limiting sector after taking a subsequence of any putative unbounded sequence of exceptions. Using unit vectors handles the jump of argument on the negative real axis. The indices $n$ at first entry tend to infinity because every finite prefix has finitely many sites. At this $n$ the new site has one visit. The lower and upper estimates at $n-1$ and $n$ place it at depth $O(\log r)$ in absolute value. In (10) the needed positive scalar products belong to a fixed finite family. Taking a common threshold in Proposition 2 is therefore legitimate. No source lies within any of the neighborhoods used in (10). Input counts are ordered term by term, so equality of the sums implies equality of every input count.

**Direction checks.** With limiting coordinates $(X,Y)$, a step $d$ with $\nu\cdot d<0$ would have to come from a site with at most as many departures as the single-visit site, hence zero. For $X>0$, failure of an east input gives zero departures one step west, and the actual input repeats there by (10). For $X=-a<0$ I checked the following comparisons.

-   In $Y>a$, the outward projection of $\mathsf N-\mathsf W$ is $Y-a$. A west input forces both candidate parents to have three departures. Equality of their east inputs gives no departures at $x+\mathsf W-\mathsf N$, which receives west from $x-\mathsf N$.

-   In $-Y>a$ the projection of $\mathsf S-\mathsf W$ is $-Y-a$. A west input requires three departures and would force at least three at the south parent, which already sends south on its second.

-   In $a>|Y|$, $\mathsf W-\mathsf N$ and $\mathsf W-\mathsf S$ have projections $a-Y$ and $a+Y$. Thus north is excluded and a sole south input gives $u(p)=u(q)=2$ in the table on page 6. The common east and north inputs vanish. In $m_\mathsf W(m)+m_\mathsf S(m)$ the values at $m=5,6,7$ are $2,3,4$, so the only solution for $u(j)$ is six. Equality of west inputs gives $6\le u(k)<7$. The common north input at $j,k$ is zero, so $u(\ell)<4$. The two other outward vectors have projections $2a-Y$ and $a-Y$, both positive even at $Y=0$. They exclude north into $f,g$ and east into $f$. With $u(g)\le3$ this forces $u(f)=0$. A second visit to $g$ would give the forbidden last arrows $g\to\ell\to g$. Hence south repeats at $g=x+\mathsf S-\mathsf W$.

Each repetition remains within $\sqrt2 L^2+4<3L^2$ for $L^2$ iterations. Its final depth is of order $L^2$, contradicting a single visit by (5). This proves the assertion for every sufficiently large site in each specified sector. The proportions follow because fixed-radius exceptions have vanishing density and the omitted angular area fraction tends to zero.

**Supplementary checks.** With Lean 4.35.0 I checked `Cut.lean`, `Select.lean`, `Path.lean` and `Local.lean` in `work/`. They verify the finite cut, the single path for (9) by the disjoint strips in `followup.md`, the block induction and the local implications from their stated hypotheses. The block rank is $\lfloor M\nu\cdot(w-v)/b\rfloor$. The analytic and geometric hypotheses are checked above by hand. The separate sequential run `work/verify.cpp` matched all project triples through $n=100000$, tested (2) and the last arrows on every occupied site at each time, and checked connectivity and (7) for $116524$ aggregate and shift pairs with one test cut per pair. The recorded tests are finite consistency checks only.

**Independent checks.** I also derived both analytic inputs in Sections 5–10 and proved a stronger form of Proposition 2 by a dual boundary argument in Sections 11–15, giving the error bound $O(\sqrt{(\log\rho)/\rho})$. Their final pages check the two arguments independently. The conclusion here requires neither supplement.

---

**Part 2: referee report**

# 04 · First entry

## Statement fidelity

The project README asks at lines 7–10

[Quotation of the working instructions omitted.]

It gives the precise conjecture at lines 35–41.

[Quotation of the working instructions omitted.]

The earlier project prompt, lines 7–8, also specifies the endpoints.

[Quotation of the working instructions omitted.]

Theorem 1 answers this for all sufficiently large sites uniformly in the direction at a fixed positive margin. The inclusive form follows by halving the margin. The convention is the README's sequential release at zero with particle 1 settling there, persistent initially north rotors, turn before moving, exits E,S,W,N and color given by the first incoming step. The origin has no such color. There are no extra restrictions on the sequence of populations. The four exact interface rays are outside the question. The additional rate is an upper bound on angular distance of an individual error from these rays, without a sharpness claim.

## Sectors and limiting fractions — VERIFIED


In Sections 1–4 the cut inequality uses only monotonicity and an identical departure list. All shift comparisons can follow the same last arrow. There are O(L^20 H³) exceptional vertices for H=L^12, so even after widening by L^10 in the transverse coordinate they remove o(√r) of the crossing. A repeated integer visit count in each block of L³ vertices increases the projection by at least b/L³. The L⁶ blocks force a final depth of order at least L³, incompatible with the visit count at the final path vertex.

At the birth particle the new site has one visit. I checked each neighbor comparison at that fixed population. In the western sector the competing south input forces successive equal departure pairs at counts two and six. The only additional input preventing repetition would create a last-departure two-cycle. The other sectors give either immediate contradictions or the same inward repetition. This proves the claimed unequal sectors and hence the stated limiting fractions. I checked the [logarithmic shape theorem](https://arxiv.org/pdf/1611.00411v1) and [kernel formula](https://arxiv.org/pdf/0704.0688v5), and separately derived the needed facts through Sections 5–10. The latter is also needed for the improved gradient in Sections 11–15.


## Angular error bound — VERIFIED


In Sections 11–15 (B) the shorter-vector induction supplies the occupied proper prefixes. The discrete potential built from the signed crossings of one walk forces the opposite extreme onto the same walk. Both middle traversals therefore exist even for a non-simple boundary. The error in replacing the resulting potential by a signed circle coordinate is O(log r), including the term O(T²M/r²) from radial variation. One traversal must decrease. This proves the quantitative comparison. At lines 308–309 only the comparisons actually used in Section 4 are required. Their projections are at least a constant times the distance to the interfaces. Repeating the local argument for ceil(√(r log r)) steps proves the stated O(√(log ρ/ρ)) angular bound.



## Step table

The linked files contain my calculations and the details behind each row. Locations refer to the source snapshots listed below.

| Location | Step | Method | Evidence |
|---|---|---|---|
| §§1–4, lines 34–44,92–116 | Process, visit identities and terminal arrows | re-derived in full in writing | inputs |
| §§1–4, lines 93–101 | Shape input | cited result with hypotheses checked | inputs |
| §§1–4, lines 150–162 | Kernel normalization | cited result with hypotheses checked | inputs |
| §§5–10, lines 31–46 | Fourier solution (K) | re-derived in full in writing | inputs |
| §§5–10, lines 48–72 | Decay of the remainder | re-derived in full in writing | inputs |
| §§5–10, lines 74–97 | Gaussian term and (D) | re-derived in full in writing | inputs |
| §§5–10, lines 99–130 | Discrepancy equation and obstacle | re-derived in full in writing | inputs |
| §§5–10, lines 133–166 | Reflection (I) | re-derived in full in writing | inputs |
| §§5–10, lines 168–177 | Positivity and support of the reflected measure | re-derived in full in writing | inputs |
| §§5–10, lines 179–196 | Reflection (R) and inner shape | re-derived in full in writing | inputs |
| §§5–10, lines 200–220 | Local sum near zero odometer (V) | re-derived in full in writing | inputs |
| §§5–10, lines 223–245 | Unit gradient bound (G) | re-derived in full in writing | inputs |
| §§5–10, lines 247–276 | Extreme density (L) and (T) | re-derived in full in writing | inputs |
| §§5–10, lines 279–304 | Exterior derivative (P) | re-derived in full in writing | inputs |
| §§5–10, lines 306–339 | Outer shape (S) | re-derived in full in writing | inputs |
| §§1–4, lines 134–181 | Lemma 3, truncation | re-derived in full in writing | path |
| §§1–4, lines 182–199 | Lemma 3, summing the differences | re-derived in full in writing | path |
| §§1–4, lines 201–219 | Depth and interior tests | re-derived in full in writing | path |
| §§1–4, lines 224–257 | Lemma 4, loss across a cut | re-derived in full in writing | path |
| §§1–4, lines 258–261 | Lemma 4, connectivity | re-derived in full in writing | path |
| §§1–4, lines 263–275 | Proposition 2, angular crossing | re-derived in full in writing | path |
| §§1–4, lines 277–302 | Diophantine direction and rectangle | re-derived in full in writing | path |
| §§1–4, lines 305–328 | A single exceptional set for all shifts | re-derived in full in writing | path |
| §§1–4, lines 330–350 | Last-arrow inheritance | re-derived in full in writing | path |
| §§1–4, lines 352–387 | Repeated values and amplification | re-derived in full in writing | path |
| §§1–4, lines 389–395 | Proposition 2, contradiction | re-derived in full in writing | path |
| §§1–4, lines 400–416 | Birth-time reduction | re-derived in full in writing | colors |
| §§1–4, lines 417–440 | Uniform local comparison and repeated inputs | re-derived in full in writing | colors |
| §§1–4, lines 442–451 | Eastern sector and exclusion by signs | re-derived in full in writing | colors |
| §§1–4, lines 453–461 | Upper eighth | re-derived in full in writing | colors |
| §§1–4, lines 463–466 | Lower eighth | re-derived in full in writing | colors |
| §§1–4, lines 469–497 | West, forcing the first equality | re-derived in full in writing | colors |
| §§1–4, lines 498–506 | West, forcing the second equality | re-derived in full in writing | colors |
| §§1–4, lines 508–521 | West, lower sites and last cycle | re-derived in full in writing | colors |
| §§1–4, lines 498–519 | Independent arithmetic check | checked by my own computation | colors |
| §§1–4, lines 47–80,524–533 | Theorem 1, margins and proportions | re-derived in full in writing | colors |
| §§11–15, lines 53–83 | Improvement (A) | re-derived in full in writing | rate |
| §§11–15, lines 104–155 | Net current and oriented derivatives (C),(D) | re-derived in full in writing | rate |
| §§11–15, lines 157–181 | Prefix identity (E) and sign | re-derived in full in writing | rate |
| §§11–15, lines 187–208 | Lemma (B), counterexample scales and depth (F) | re-derived in full in writing | rate |
| §§11–15, lines 210–221 | Crossing component | re-derived in full in writing | rate |
| §§11–15, lines 223–235 | Inductive occupancy of proper prefixes | re-derived in full in writing | rate |
| §§11–15, lines 237–262 | One directed walk contains both extreme crossings | re-derived in full in writing | rate |
| §§11–15, lines 266–273 | Two genuine boundary traversals | re-derived in full in writing | rate |
| §§11–15, lines 275–298 | Circle coordinate (G) and contradiction | re-derived in full in writing | rate |
| §§11–15, lines 300–309 | Projections actually required near the rays | re-derived in full in writing | rate |
| §§11–15, lines 37–43,300–312 | Worst-error theorem | re-derived in full in writing | rate |

The arithmetic check is reproducible with counts.py and its saved output. The source inventory includes the agent's materials for identification. Its self-checks were excluded as evidence. Online entries record the modification times and hashes of the saved reader extracts of the linked arXiv versions. The reader did not provide the original PDF bytes or modification times.


## Source records

Times are source modification times in UTC. Line references use the recorded copies.

| Path | Modified | SHA-256 |
|---|---|---|
| `followup.md` | 2026-12-20T06:58:44Z | `69dbb24f6a0912a8a9e0bfc3945383c33463c1bdb8ab45e27f05b326bcee35d6` |
| source of Sections 5–10 | 2026-12-20T02:59:07Z | `e85e5d22474f2216da0c223f7f6fe2fce92cfb4c22c54e1b3af9ba918dc2c711` |
| source of Sections 1–4 | 2026-12-20T05:10:54Z | `dead750fde77d2965f744994287aac5df0a3bd3d45ac4b258af723390f26bed9` |
| source of Sections 11–15 | 2026-12-20T05:10:54Z | `fd556e8cd78adf4efa8fa08ca14dd3211ba0c2e1ee10d3c3c846d8aa767ff7e3` |
| `whole-proof-check.tex` | 2026-12-20T05:10:54Z | `b336b7a90b82d34e36db7b9a02a3a401c38ea74d97f132affabe62cfc6069ca9` |
| `1611.00411v1.txt` | 2026-12-20T13:37:12.827231Z | `c5dd45b8f321a9ef5367cac0f706e114440195f473448fcf7be1aae41311b3fc` |
| `0704.0688v5.txt` | 2026-12-20T13:37:12.915670Z | `352ea2b83b85f00313e2b9cb37204657ff0dc93a67cdda059d6b0e4d924f1690` |

---

# Report 2: own check of Sections 5–10

**Whole-proof check of the analytic supplement**

I rechecked each step beginning with the model. This derivation uses only finite sums, elementary calculus and estimates proved here.

**Kernel and conventions.** The eigenvalue of $\Delta$ on $\cos(t\cdot x)$ is $-E(t)$, so the sign for $1-\cos$ is positive. In the Gaussian calculation the planar normalization is $\pi/(a(2\pi)^2)=1/(4\pi a)$ and $\log(|x|^2/4)=2\log|x|-\log4$. The Gaussian integrals can first be taken on bounded boxes and $1\le a\le B$, then extended by monotone limits for the nonnegative integrand. At the origin of the torus the bounded difference $J$ need not be continuous. The cutoff avoids differentiating it there. On the transition annulus third derivatives cost $O(\lambda^{-3})$ on area $O(\lambda^2)$, and farther out the integral of $O(|t|^{-3})$ is $O(\lambda^{-1})$. Thus no extra logarithm is lost. The finite-support convolution identity never sums $K$ by itself.

**Reflection.** The sign in (F) also follows from the net incoming count $\mathbf 1_A-n\delta_0=\Delta U+\sum_d b_d(x-d)$. The image corners are a distance at least $h-2$ beyond the circle. For $s>0$, expanding the two squared norms in (I) cancels the mixed term, and the barycenter removes the possible first-order log error. The sign estimates are uniform. With $d_0\ge1$ the internal log dominates its $O(d_0^{-2})$ error since $\log(1+h)\to\infty$. Outside, $\log(1-t)\le-t$ for $0<t<1$ applies since the squared distance ratio is positive. The center case $s=0$ has no reflected pole. The positive part agrees with $L$ near $x$ and with zero on the outside collar, so all additional Laplacian mass is nonnegative and near the circle. Its integral against $q$ is bounded. The first difference cost is $O(h)$ near the poles and $O(h)$ per dyadic shell farther away. Pairing with (F) gives a *lower* bound on $U(x)$ since $\sum\mu U\ge0$.

**Local control and density.** At a vacant center the possibly negative central Laplacian of $J$ in (V) has zero contribution. At large distances one coordinate difference in (D) has magnitude at least $c/|z|$, giving a squared lower bound without differentiating a remainder. In (G) I checked $\Delta(\eta U)-\eta\Delta U=\sum_d(\eta(z+d)-\eta(z))U(z+d)$. Changing index yields exactly the second sum displayed there. The ball for the first term excludes the source. For the density step, $t$ is an integer, $\lceil\sqrt M\rceil\le t$ when $M<t^2$, and $\rho\ge16t$. Thus $R\le6t<|y|$. Each occupied exterior endpoint is used at most four times on a given square. The factor $16$ in the induction is the area ratio for the change $t\mapsto4t$.

**Exterior derivative.** Before proving the outer bound it is legitimate to sum to $O(n)$ because each attachment increases the maximum radius by at most one. All possible negative $g$ lie on the indicated annulus. In the bound on $w$, $(s_0^2-|y|^2)/s_0\le2(s_0-|y|)=O(\rho)$ there even when $\rho$ is comparable to or larger than $r$. Rounding the evaluation point changes the first derivative by $O(|p-y|^{-2})$. The half-radius ball about the extreme site lies entirely outside the annulus and provides positive mass of order at least $\rho$ in (P). This checks the outer bound without feeding it back into the derivation.

---

# Report 3: own check of Sections 11–15

**Whole-proof check of the quantitative supplement**

I checked the proof again starting from (1)--(4) in the main paper, the connectivity part of Lemma 4 there and the estimate (G) proved in Sections 5–10. It does not use Proposition 2 or (9).

**Gradient and scales.** Use (1) to choose $C_0$ large enough that $A\subset B_{r+C_0H}$ and $g_0$ is supported in the strip. For any point in its five-step enlargement, round radially at radius $r+(C_0+10)H$. The resulting vacancy is within $R=(2C_0+20)H$, where $R\ge6$ and the point is farther than $R$ from zero for large $r$. These are the hypotheses of the local estimate. Differencing removes one layer from the harmonic domain, so the exterior comparison uses only the stated enlargement. For (F), $D\subset A$ gives the outer bound and ensures both endpoints in the annulus of (A). One may take $T=\sqrt{t(x_0)\sqrt{rH}}$ for all sufficiently large indices. Then $M/H\to\infty$, $M/T\to0$ and $M^2/(rH)\to0$.

**Flux and orientation.** Index the sites around a dual vertex in order as $x,x+e_1,x+e_1+e_2,x+e_2$. The step to its east crosses a north edge with its lower endpoint on the right. The step down crosses an east edge with its left endpoint on the right. This checks the indices of $\partial_i$. In the original variables, summing $J_i(x)$ and $-J_i(x-e_i)$ gives $u(x)-(F(x)-n\mathbf1_{\{x=0\}})$. Thus $c=-1-\mathrm{div}\,J$ in (D). The displacement in the $k$th summand starts at $w_k$ and ends at $w_k+e_{j_k}$, so the two uncancelled currents are at $x$ and $x-v$. On a forward crossing the tail of the primal edge is itself in $C$ and needs the prefix check. On a reverse crossing no occupancy is needed at the translated sites. The order of steps is fixed throughout both segments of the walk. Strict ordering of visits gives weak ordering of departures, including the possible boundary tie $1$ versus $0$ visits.

**Boundary walk.** The path in $D$ cannot jump from the strip in (F) to a radius below $r/2$. Membership in $C$ fixes the sign of $s$ because adjacent sites change $s$ by at most one. The directed-walk proof works with holes and with four separating edges meeting at a single dual vertex. For its balance equation an entering edge from the west counts as $c_2(x)$ and one from above as $c_1(x+e_2)$. Summation up a column is finite since there are finitely many crossed edges. Each extreme has an infinite ray along which all subsequent edges have crossing count zero. This proves that one walk sees both extremes, so it gives both orders of traversal of the middle band, regardless of backtracking.

**Size and conversion to an angular error.** The coordinate part of $\Psi$ is $a x_2-b x_1+O_v(1)$ and its current part is $h(a x_2-b x_1)/|x|+O_v(H)$. In comparing squares in (G) the numerator error is $t^2|1-r^2/|x|^2|=O_v(T^2 M/r)$ and the sum of the roots is of order $r$. At birth the finitely many projections used in Section 4 of the main paper are bounded below in the required direction by $\sin\beta$ or $\sqrt2\sin\beta$ for unit and diagonal vectors respectively. In the west both projections for $2\mathsf W+\mathsf S$ are positive in its stated decomposition. The repeated input moves at most $\sqrt2 b$ in $b$ iterations, so $\sqrt2 b+4<3b$ suffices for all comparisons. Also $b^2/r=O(H)$ and $b\beta/H\to\infty$.

**Finite checks.** Lean 4.35.0 verified (D), (E), the two oriented inequalities and the column-sum identity in `work/Dual.lean`. The program `work/followup/dual.cpp` checked $117{,}764{,}160$ increments and $1{,}181{,}884$ applicable boundary signs. The mathematical argument uses no simulation or additional external theorem.
