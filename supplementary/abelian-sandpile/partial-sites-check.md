# partial-sites: check of the whole proof and referee report

This check was written by an AI model. No person has checked the proof. Part 1 is the own check of the agent that wrote the text. Part 2 is a referee report by a separate AI agent, with its calculations.

[partial-sites.tex](partial-sites.tex): checked source `4b36d7f1ea12a8b09211e42b56273fcc2da5e18c7d9bdef15bb501dadaf214df`, file here `6e671b486e6954190f1fdc4079b994fd2a10fd1eb2de08ccd8150bfc730a7f1e`. The source of Part 1 has SHA-256 `63751742dbac241900ab60b7845c61d0380e6a941193c51714c8112b6351bd28`. The referee report records both checksums of the source files.

The file here differs from the checked source only in these points: three comment lines at the top; the label on every page; the notice on page 1; the section "Provenance of this text"; the document data; the first sentence, which named a draft of an unpublished book and the title of a problem in it; and the footnote on stabilization, which cited that book and now cites L. Levine and Y. Peres, Potential Analysis 30 (2009), Proposition 1.2 and Lemma 3.1, and adds the one line why a site which has sent mass ends with mass one. No statement was changed.

A later version of the source exists, with SHA-256 `7deafe6d123465a1f4b6f2bbff897d0159b8f7b1227f870fab606e102c29e68b`. It changes citations only, and the wording that goes with them: the update rule is cited to Levine and Peres, and the step in the case of mass exactly one to their Lemma 3.4 in place of the averaging sentence. The theorem is unchanged. It is not posted.

In the text below, point-sources.tex is the checked source of the file here. Line numbers refer to it: add 13 to find the statement of the theorem in the file here, and 13 for the part of the proof from the sentence "A site outside T keeps all it receives" on. References to the unpublished book by draft date, section, page, line or file name, the quotation from it, the name of a script and the file records are left out or replaced by plain words. No objection and no limit was removed.

The theorem also has Lean proofs in the repository [laplacian-growth-lean](https://github.com/nitromannitol/laplacian-growth-lean); they do not check the text.

---

**Part 1: check of the whole proof**

**Conclusion.**
I checked the proof for every $d\ge2$ and real $m>0$.
The two masses $1$ and $2d+1$ are the only exceptions to the existence
of a partially filled site. I also verified the sharp minimum of $2d$ partially
filled sites for $m>2d+1$.

## 1. Model and endpoints

Problem 8.9 of an unpublished book of Bou-Rabee, Levine and Peres asks about integer $m>2d+1$. The proof also
covers all positive real masses. I checked the nearest-neighbor rule and
per-neighbor normalization against that book and verified the two results of it which the checked source cites.
The graph is infinite, locally finite,
connected and simple, and $m\delta_0$ has finite support.

For $0<m\le1$ the sole occupied site has mass $m$. For
$1<m\le2d+1$ the neighbors each end with $(m-1)/(2d)\in(0,1]$.
This gives exactly the two stated exceptions. The corner argument
requires $d\ge2$. In $d=1$, $m=5$ has odometer $u(0)=3$,
$u(\pm1)=1$, zero elsewhere, giving mass one throughout $[-2,2]$.

## 2. Rechecking stabilization from the rule

Fix any sequence that visits every site infinitely often. Each visit
redistributes the positive part of the excess over one equally to all
neighbors. Let $\sigma_n$ be the mass after $n$ visits and $u_n(v)$
the cumulative amount sent from $v$ to each neighbor by then. Directly
counting incoming and outgoing mass gives
$$
\sigma_n(v)=m\mathbf 1_{\{v=0\}}+\sum_{z\sim v}u_n(z)-2d\,u_n(v).
$$
Mass stays nonnegative and totals $m$ at every finite step. An emitter
keeps at least one unit forever after its first positive emission. Hence
the increasing sets $\{u_n>0\}$ have size at most $\lfloor m\rfloor$.
Their union $T$ is finite. At every step mass is supported on the
origin, $T$, and the neighbors of $T$, all within some fixed radius $R$.

Whenever a site $v$ emits a total of $a$, the moment
$\sum_y |y|^2\sigma_n(y)$ increases by $a$, because the average of
$|y|^2$ over $y\sim v$ is $|v|^2+1$. Thus
$$
2d\sum_v u_n(v)=\sum_y |y|^2\sigma_n(y)\le mR^2 .
$$
The nondecreasing $u_n(v)$ have finite limits $u(v)$. Passing to the
limit in the finite neighbor sum gives the mass balance in the proof.
After each visit the visited site's mass is at most one, so its limiting
mass is at most one. Every site in $T=\{u>0\}$ consequently ends at one.
A site outside $T$ can also end at one, a possibility the proof allows.

## 3. Uniqueness

Let $u,\tilde u$ be any two finitely supported nonnegative functions
satisfying that mass balance with respective final masses at most one and
equal to one wherever their own function is positive. If $h=u-\tilde u$
attains a positive maximum at $v$, then $u(v)>0$, so
$\sum_{z\sim v}(h(z)-h(v))=1-\tilde\sigma_\infty(v)\ge0$.
Every summand is nonpositive. Thus every neighbor also attains this
maximum, impossible by connectedness and finite support. Interchanging
the functions gives equality. This also justifies checking exact candidate
odometers by their equations alone.

The averaging step below agrees with Levine and Peres, *Potential
Analysis* **30** (2009), Lemma 3.4, pp. 10–11. Their total emission
$U=2d\,u$ increases by at least one along a suitable edge from any full
site other than the source. Here we derive the required inequality directly.

## 4. The two extreme coordinates

For $m>2d+1$, the first nontrivial toppling is at the origin and sends
$(m-1)/(2d)>1$ to each neighbor. Thus $e_1$ must emit. Choose any
$x\in T$ maximizing $x_1$, then $x_2$. No uniqueness is needed.
We have $x_1\ge1$, so $x$, $a=x+e_1$, and $b=x+e_2$ all start
empty. All neighbors of $a$ other than $x$ have first coordinate
at least $x_1+1$, so none emits. Also $a\notin T$ and $b\notin T$
by the successive maxima. Therefore $\sigma_\infty(a)=u(x)>0$.

If $u(x)=1$, then $x$ has sent out $2d$ units and retained one.
It must have received $2d+1$ in total. Some neighbor $z$ has sent
more than one to $x$ and hence to each of its neighbors. All of them
must emit, including $z+e_1$. The inequality $z_1+1\le x_1$ leaves
only $z=x-e_1$ among neighbors of $x$. Then $w=x-e_1+e_2$
emits because it neighbors $z$. Since $b-w=e_1$ and $b-x=e_2$,
the distinct sites $w,x$ together send more than one unit to the
nonemitter $b$, which is impossible. This uses only cumulative transfers,
so the order and timing of the two contributions cannot affect the argument.

## 5. Direct bound from the same geometry

I also checked strictness without assuming equality. Put $t=u(x)$,
$v=x-e_1$ and $w=v+e_2$. Of the $2d$ neighbors of $x$, two
($a,b$) send zero. Apart from $v$, the other $2d-3$ send at most
one each because their translates by $e_1$ are outside $T$.
At $w$ the incoming mass includes $u(v)$, and at $b$ it includes
$t+u(w)$. Nonnegative initial mass and stability therefore give
$$
1+2dt\le u(v)+2d-3,\qquad
  u(v)\le1+2d\,u(w),\qquad t+u(w)\le1.
$$
Combining gives $1+2dt\le4d-2-2dt$, so
$$
0<\sigma_\infty(a)=t\le 1-\frac{3}{4d}<1 .
$$
Each of the $2d$ signed coordinate directions can be used first,
with any perpendicular coordinate direction second. The resulting sites
are distinct since each exceeds the coordinate range of $T$ in just
its chosen direction.

## 6. Attainment of the lower bound

Let $m=2d^2+d+1$. The proposed rounds begin with the origin sending
$(m-1)/(2d)=d+1/2$ per edge. If each neighbor sends $r$ back, then
the origin's excess is $2dr$, so it sends $r$ per edge next time and
each neighbor then sends $r/(2d)$. The ratio is strictly less than one.
The geometric sum per neighbor per edge is
$(d-1/2)/(2d-1)=1/2$. All other sites stay stable since the cumulative
receipts are nondecreasing and at most one. They may be visited, for
example, in expanding finite boxes between rounds.

Independently, take $u(0)=d+1$, $u(\pm e_i)=1/2$, zero elsewhere.
Mass balance gives $m+d-2d(d+1)=1$ at the origin and $d+1-d=1$
at its neighbors. Sites $\pm e_i\pm e_j$ with $i\ne j$ get two halves,
sites $\pm2e_i$ one half, and all farther sites zero. By Section 3 this
is the actual odometer, verifying the count without the chosen sequence.

## 7. Exact checks

I ran a script that is not in this repository on 303 cases in dimensions 1 through 6,
including the one-dimensional controls. The script checks the rational
mass equations on every affected site and, when applicable, all ordered
pairs of perpendicular signed coordinate directions and all ties. For $d=2,m=6$, it gives mass
$1/12$ at $2e_1$. For $d=3,m=100$, it gives $117/3646$ at
$(3,1,1)$. The computations serve only as checks.

---

**Part 2: referee report**

## Statement fidelity

[The location and the quotation of Problem 8.9 in the unpublished book are omitted.]

The theorem of point-sources.tex, lines 23–29, answers **no in every d ≥ 2**. It strengthens the quantifier to positive real masses, with capacity one, nearest-neighbor equal splitting, a single source at zero and empty exterior. These are the book model. Translation moves any source to zero. The restriction to positive mass matters for the classification since zero is also trivial.

## Classification — VERIFIED

I checked the two results of the book which the text cites. This is an infinite, locally finite, connected simple undirected graph. The input is finitely supported. Thus it stabilizes with finite odometer support, full on that support, and every thorough order attains the pointwise least nonnegative stabilizing odometer. One may sweep expanding boxes. The proof's u is per edge, so the debit is 2d u.

For an independent check, every site that ever emits remains at least full, hence at most floor(m) sites ever do so. All positive mass therefore stays within a fixed finite ball, by connectivity. Its second moment increases by exactly the total emitted mass per update, hence cumulative emission is finite. Thoroughness gives stability, and a first crossing of any nonnegative stabilizing function is impossible by the update rule. This also proves the needed inputs directly.

Lines 32–70. Below one the origin itself is partial. From one to 2d+1 the single split gives the two endpoints only. Above that interval every neighbor of zero emits. Choose an emitter x maximal first in the chosen signed direction and then in a perpendicular direction. It is a nonsource. Its outward neighbor can receive only u(x), so this value lies in (0,1]. If it is one, the incoming sum at x is 2d+1. At least one input is strictly greater than one by averaging (no reliance on the historical citation). Only the inward neighbor can give it, since any other donor would also send that much outside the maximal layer. This inward neighbor forces the perpendicular translate of itself to emit. That translate adds positive mass to the perpendicular translate of x, which already receives one and was excluded by the tie break. This is a contradiction. The second direction exists also for d=2.

## Sharp count — VERIFIED

Each outer witness violates exactly one of the coordinate bounds of the emitting set. Thus the 2d signed choices give 2d distinct sites. In the sharpness paragraph, multiplying q=(d−1/2)/(2d) by (1−1/(2d))⁻¹ gives exactly 1/2. Induct on finite rounds of the origin followed by its neighbors. Every finite partial sum is strictly below this limit, so even the distance-two sites with two parents never need to fire. This justifies the recursion without assuming its conclusion. Interleave visits to all other sites in expanding boxes. In the limit the mixed sites receive one and only the axial sites receive a half. The total is 1+2d+2d(d−1)+d=2d²+d+1, as required.

## Step table

My calculations and the details behind each row follow the table. Locations refer to the checked source.

| Location | Step | Method | Evidence |
|---|---|---|---|
| Book, finite-support lemma, part (ii) | Stabilization for this input | re-derived in full in writing | below |
| Book, finite-support lemma, part (i) | Saturation | re-derived in full in writing | below |
| Book, least-action theorem, part (ii) | Independence of order | re-derived in full in writing | below |
| point-sources.tex 31–36 | Small masses | re-derived in full in writing | below |
| point-sources.tex 37–57 | Extreme point and sole incoming edge | re-derived in full in writing | below |
| point-sources.tex 58–69 | Strictness of the partial mass | re-derived in full in writing | below |
| point-sources.tex 70–73 | Multiplicity of witnesses | re-derived in full in writing | below |
| point-sources.tex 95–103 | Exact schedule | re-derived in full in writing | below |
| point-sources.tex 104–107 | Attainment and total mass | re-derived in full in writing | below |
| point-sources.tex 23–29 | Theorem | re-derived in full in writing | below |

[The file records are omitted.]

# Calculations of the referee

## Book, finite-support lemma, part (ii) / Stabilization for this input

After the first emission a site always has at least one unit. Nonnegativity and conservation therefore bound the cumulative set of emitters by floor(m) sites. Each new one other than the origin has a previous neighboring emitter. All mass stays within graph distance floor(m)+1 of the origin. The second spatial moment is at most m(floor(m)+1)². Sending a units equally from x to its neighbors increases that moment by a since the average of |x+e|² is |x|²+1. The sum of all emissions is finite even over an infinite schedule.

## Book, finite-support lemma, part (i) / Saturation

Each per-edge total has a limit by the preceding bound. The finite balance at a site therefore has a limit. Visit every site infinitely often, for instance by successive box sweeps. Immediately after each visit the mass is ≤1, so the limit is ≤1. Together with the permanent lower bound this forces exactly one at each emitter.

## Book, least-action theorem, part (ii) / Independence of order

If f≥0 satisfies mδ₀+Δf≤1 for the sum Laplacian, suppose the current per-edge totals u are ≤f. An emitting update sets u(x) to (mδ₀(x)+Σ_{y~x}u(y)−1)/(2d), at most f(x). All other entries are unchanged. From zero this gives u∞≤f, and any thorough limit is itself feasible by saturation and stability. Taking f to be another schedule's limit in both directions proves equality.

## point-sources.tex 31–36 / Small masses

When m≤1 the source stays unchanged, giving a partial mass exactly for 0<m<1. For 1<m≤2d+1 every neighbor receives (m−1)/(2d)∈(0,1] and nothing else moves. Only the right endpoint avoids partial mass.

## point-sources.tex 37–57 / Extreme point and sole incoming edge

Let e be an arbitrary signed coordinate vector, and f a perpendicular coordinate vector. Maximize the pair (x·e,x·f) lexicographically among emitters. The first split sends more than one to e, hence x·e≥1. Neither x+e nor x+f can emit. Other than x, all neighbors of x+e have projection ≥x·e+1. Thus x+e receives precisely u(x)>0.

## point-sources.tex 58–69 / Strictness of the partial mass

If u(x)=1 the nonsource balance is Σu(y)=2d+1 over neighbors. At least one y sends more than one, forcing all its neighbors to emit. Except at y=x−e, the point y+e would have projection larger than the maximum, impossible. Hence x−e+f emits, and x+f receives at least 1+u(x−e+f)>1. This contradicts its exclusion. No path lemma from the literature enters the averaging inequality.

## point-sources.tex 70–73 / Multiplicity of witnesses

The witness x+e is outside the projection interval only in direction e. Its other coordinates are those of an emitter. Reversing e produces a witness beyond the opposite end of the interval. Thus all 2d witnesses differ.

## point-sources.tex 95–103 / Exact schedule

Write q_j for the per-edge amount sent by each neighbor in round j. The first split sends d+1/2 per neighbor, so q₁=(2d−1)/(4d). For j≥1, the center gets 2d q_j, sends q_j per edge and each neighbor already holding one sends q_{j+1}=q_j/(2d). No two nearest neighbors of the center are adjacent. Through round k each neighbor has sent (1−(2d)⁻ᵏ)/2 per edge, and every distance-two site has at most two such donors. Induction therefore justifies ignoring the exterior even during intermediate rounds. Insert visits to growing boxes outside the center and its neighbors to make the order thorough.

## point-sources.tex 104–107 / Attainment and total mass

The axial distance-two sites have one donor and end at 1/2. The mixed ones have two and end full. There are 4 times d choose 2 mixed sites. Together the center, the first shell, the mixed sites and half the axial count contribute 1+2d+2d(d−1)+d=2d²+d+1. There is no other positive mass.

## point-sources.tex 23–29 / Theorem

The small cases and strictness exclude every other positive real mass. The signed witnesses give the claimed bound and the schedule attains it in each dimension.
