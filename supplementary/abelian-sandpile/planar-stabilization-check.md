# planar-stabilization: checks of the text

These reports are by AI models. No person has checked the proof.

The file here is [planar-stabilization.tex](planar-stabilization.tex), SHA-256 `f0443f2d26bab1bd872a64a0cb1d9f6d4a9775bcc7d5f10cfcb6f2ba6d2de418`. It joins three papers, in this order: `power.tex` with the eleven files it inputs (Part I), `signed.tex` (Part II) and `plane.tex` (Part III). The SHA-256 of the sources are:

- `power.tex`: `e42c232e75e08791ce72e075a7f76fe1fdb72d4af8604c2d611dcb80dbcf821e`
- `introduction.tex`: `251875488c9f4242e19a071c38909260168af52c5e8c018953fe38517b7f057c`
- `bounds.tex`: `b5d5c8c0fcf4df8b432467889c08ebbf292f372e0f28a302670b798b628107b2`
- `strips.tex`: `63902f665829b95ac9e3a4a30560f1a270f7d5d18f1365f9472246c06aecb731`
- `profiles.tex`: `7c1aad060283f600d7d4791af4972bf5f7cf51437cf174d9838d8d1b60d33cb2`
- `cylinder.tex`: `7c1757d8642e4985384420545be074d579fce724065d223c9c5e359024c1057e`
- `hull.tex`: `c8dda5aba3596671bd92ba542fa3f01d77b699042f35d1d4dc74a03798f8cb2b`
- `shape.tex`: `2e7599b24401ebdcc9254a5a1ce4bdf7883f0818083d2e0bbf701d41fd5dfd26`
- `decision.tex`: `d8b5e5359b1bfb64de64311c65502a26f53b702dc32f1a71fd8a99cf8ad8f808`
- `extensions.tex`: `dca48488ea83c1ec9d28cbdd2a5c587865ebd4cf634fee6bd554d2fb84f1c5e6`
- `threshold.tex`: `e3ac5c20094f72452be8dd3723984f655498cad1dd593cdf7245a0f7710fd0f6`
- `ceiling.tex`: `2bc12eeed8f8a876c34d01c1041f089e03b1602a1941b2dad3ed34cd81367d4e`
- `signed.tex`: `3cf7772770c8b57b5583be3f960b56152b06594c0777b15d8fc2e6391de7f8b9`
- `plane.tex`: `63d24f701110b6ef5f83a0c68f33969460e0be481276ac8d30e43c5a3705baa2`

A program compared the joined text with the sources word by word. The proofs agree. The differences are those described in the section "Provenance of this text".

**The two repaired files.** The two referees read earlier versions of `threshold.tex` (SHA-256 `07fd1332039d18f55ae1d7b7aee7c361cfef72339c2a3a2352429987b4ed9cc9`) and `plane.tex` (SHA-256 `be923d2be597caa5cdff053a12d340813696376b30e66aa6a26935fbb07837cb`). All other files are the ones they read. The versions used here are later ones, made by AI agents on the same day.

- `plane.tex`, case (iii) in Section 5 of Part III. The normalization of a common value of two profiles now subtracts an integer and tries the finitely many remaining fractional values. Both referees suggest this change in their reports. The review of the repaired paper, below, is of exactly the file used here.
- `threshold.tex`, Section 10 of Part I. The proof of Theorem 10.6 now uses the minimum of the odometer over the changed sites in place of the maximum. Both referees ask for this change in their reports. A ball is now centered at the origin, with a sentence on translation. The review of the repaired section, below, found it correct and asked for one corrected citation, which has been made. The review does not state the SHA-256 of the file it read. Its line numbers agree with the file used here.

**Dependence on a preprint.** All three parts use lemmas of García-Argüelles, [Zenodo 25506133, v1.0](https://zenodo.org/records/25506133), by number. It is dated 21 December 2026, and we know of no journal version. Both referees read it and found its Theorems A, B and C correct.

**Not changed here.** The review of the repaired Part III suggests three clarifications of wording. They are listed in that review and are not made in this text.

In the reports `[G]` is the preprint of García-Argüelles, `[L]` is Lupercio, [arXiv:2612.09288v1](https://arxiv.org/abs/2612.09288v1), `[P]` is Part I and `[S]` is Part II. The planar paper is Part III. Line numbers refer to the separate files. What follows are the verdicts and the sections on these parts and on `[G]`. Passages on other papers, on computations and on formal verification are left out, and a cut inside a section is marked [...]. Links to files that are not in this repository are removed. Nothing else is changed in the wording.

---

## Report of the first referee (GPT-6.3 Astra), 26 December 2026

**Overall verdict on the frozen 31-page manuscript — CORRECT.** Theorem I of `snapshot/plane.tex` proves all the stated decisions and computes the two promised Presburger descriptions. The proof works with arbitrary integer heights, both before and after edits. I found no counterexample or material gap in that manuscript. The main mathematical theorems in the separate [Zenodo paper, v1.0](https://zenodo.org/records/25506133) are also **CORRECT** within their stated scope. One auxiliary claim in a different companion paper needs a small repair, given below.

[...]

Write $u(x)$ for the total number of firings at $x$ in a complete legal history. In [Cairns §1.6, p. 6](https://arxiv.org/pdf/1508.00161v2#page=6), the three yes answers in order mean $u(o)>0$, $\sum_x u(x)=\infty$ and $u(o)=\infty$. The middle one can hold even if every count is at most one. The first [conjecture in §2.5, p. 11](https://arxiv.org/pdf/1508.00161v2#page=11) allows removals as well as additions. Theorem I answers it affirmatively for **undirected** planar graphs presented by a finite list of types and reversible incidences lifted over $\mathbb Z^2$. The graph need only be planar as an abstract graph. This scope includes the usual doubly periodic plane graphs. Arbitrary directed graphs and the further conjecture about unary networks are outside the theorem.

Cairns proves undecidability on $\mathbb Z^3$ already for additions. The vertex construction detects a simulated machine event ([Theorem 2](https://arxiv.org/pdf/1508.00161v2#page=18)), the lazy automaton controls total activity ([Theorem 3](https://arxiv.org/pdf/1508.00161v2#page=25)), and the last construction converts a signal into infinite local activity ([Theorem 4](https://arxiv.org/pdf/1508.00161v2#page=27)). The planar algorithm also settles the weaker nonreduction question. A computable reduction preserving the promise and the answer would decide an undecidable predicate.

### Verdicts on the planar proof

[...]

$E$ denotes existence of an explosive finite addition on a connected stable background.

| Item | Verdict | Decisive point |
|---|---|---|
| Theorem I, 67–88, proof through 2483 | **CORRECT** | Every component has a terminating decision and effective count description. The union needs only finitely many cases. |
| Lemma 2.1, 194–304 | **CORRECT** | Finite grid obstructions force a basis. Separating vertex cuts and disjoint paths allow the orders of parallel bundles to be matched in one cell. This supplies an effective geometric bound without an input drawing. |
| Lemma 3.1, 487–533 | **CORRECT** | Under $E$ a normalized cylindrical maximum exists. Splicing with an integer harmonic increment would improve it if the doubled lower bound held. |
| Proposition 4.1, 674–747 | **CORRECT** | Both ends have finite continuation tests. Their weights have the correct signs in the direction of travel. A running background can require unbounded finite counts. |
| Reduction, geometry, fields and cylinders, §§1–4 | **CORRECT** | Use the actual subgroup of displacements and the edited finite prefix. Finite windows suffice for the cylinder and strip tests. |
| Stable rank two, §§5–7, 749–1909 | **CORRECT** | The finite slope tests and effective estimates bound the trial data. The test at infinity is needed in addition to checking the inequalities on each star. |
| Bounded least counts, §8, 1911–2037 | **CORRECT** | The successive integer levels and shrinking cones give finite sector and strip data whenever a bound is supplied. Increasing the bound finds one on the guaranteed finite branch. |
| Running rank two, §9, 2039–2483 | **CORRECT** | Under existence the least field occurs in an effectively bounded list. Check all candidates and take the pointwise minimum of survivors. An empty list decides nonexistence. |

Three termination issues merit emphasis.

1. Changing representatives along a tree reduces connectivity to **cosets**, including torsion and nontrivial finite indices. Process only the edited copies and a representative for the unedited copies of each kind. Rank zero uses conservation and the lower bound $\min(0,\eta_0(x))$ at each vertex. Loops return both incidences. Deleting them requires debiting both from the height. A site of degree zero with height zero fires forever.
2. In §6 a qualitative onset of sector agreement is used in a comparison. The algorithm computes the outer cut independently of that onset. In §7 the annular and strip checks justify realization, even for trial fields growing towards infinity. In §9 terminality is needed to prove that a good choice exists. The search never waits for an oracle to recognize it.
3. Add back any finite initial clock, undo the integer coordinate changes and combine the coset formulas. A threshold test accepts an infinite count or compares the unique finite count with $k$. Quantify the infinite set for activity anywhere. If it is empty, infinite work is equivalent to positive sites outside every box. For the stable connected question test $E$ **before** trying masses at the specified site. Transport proves site independence of existence. The first masses may differ.

**Clarifications for publication.** At 864–868 normalization of the touching entries is existential. Simply subtracting a fractional touch can change ceiling differences, as $1/4,3/4$ show. The shortest implementation subtracts only an integer and tries all $k$ mesh residues in $0,1)$. For the stated zero normalization, write the reduced stop as $a/d$, $d\mid k$. Round both rows up to the $1/d$ mesh. Integral labels and ties persist and the rounded ceiling field is unchanged. At a touch $h/d$, translate transversely by $j$ with $h+aj\equiv0\bmod d$ and subtract the resulting integer. See [§5.2 of the audit for perturbations and band realizability. At 1147–1151 take $V$ to be an integer bound, as in all uses. At 1316–1318 the scores become integral **after** clearing their common denominator. These details require no change of hypothesis or conclusion.

### The original square-lattice question

[Levine's original problem](https://slmath-production-assets.sfo3.digitaloceanspaces.com/ckeditor_assets/attachments/278/msri-open-problem.pdf) asks whether **some positive mass** at zero explodes on a stable periodic square-lattice background. [...]

| Zenodo 25506133 v1.0 | Verdict | Scope |
|---|---|---|
| A, §§1–13 | **CORRECT** | Primitive recursive existence decision for a stable table. |
| B, §§14–24 | **CORRECT** | A nonnegative periodic table, possibly unstable, and finitely many nonnegative additions at actual sites. Either all counts are uniformly bounded or all are infinite. The decision is computable. |
| C, §24 | **CORRECT** | Return zero for nonexistence, otherwise the first explosive mass. |
| Corollaries 25.1 and 25.3 | **CORRECT** | Decidable total work and a primitive recursive test for finite work under every finite addition. |

In B the search at fixed pins recognizes positive witnesses and both kinds of negative witnesses. The negative verifier asks for a finite tuple of inner certificates. Their completeness follows from the true data, without requiring the verifier to identify those data. Only after the fixed-pin decision is obtained does the proof search for a failed mass to bound general pins. On p. 34 “to the cut” allows the bounded jump collar. These points are important to the termination argument.

The word **additions** matters. On the square grid put four on even parity and zero on odd parity. Remove one grain at zero. Then
$$
 u(x,y)=\left\lfloor (|x|+|y|)/2\right\rfloor .
$$
The upper bound follows by substitution on each star. At distance $r$, the first $r$ rounds still see the alternating unedited clock. This proves the matching lower bound. Thus finite counts can be unbounded even with nonnegative final heights. The planar theorem covers this case.

### Complexity and one independent repair

The complexity review checks the stronger square-lattice proofs in the snapshot. Let $N$ be the explicit rectangular period size and $L$ the side of a box containing the changes. Allow binary heights. The polynomial statements below count $L$ itself in the input size.

- **CORRECT** for `power.tex` [P] I–V and `signed.tex` [S] in their stated models. Existence and the least explosive mass on a stable table are in polynomial time. For nonnegative raw and edited heights, pointwise stabilization and finite total work are in P, including removals from a running table. The site threshold is in P with $k$ unary and the site in the box.
- The specified decisions are hard for nonuniform $\mathsf{NC}^1$ by projections even with unit additions. For sparse binary coordinates the general upper bound from the spatial calculation is EXPTIME. The review records polynomial special cases. **UNDECIDED here** are a tight general sparse classification and P-completeness of these eventual decisions.
[...]

**CORRECT AFTER REPAIR — [P] Theorem 10.6, `threshold.tex` 415–476.** The implication at 444–448 is false. Put $b=0$, $S=\{(0,0),(1,0),(5,0)\}$ and add seven per pin. Fire each once and the adjacent pair once more. The final pin heights are $(1,1,3)$ and all others are at most two. Thus even the least counts on $S$ are $(2,2,1)$. With $n=\max_S u=2$, the deficit $D_n=n-C_b(n\mathbf1_S)$ vanishes at the isolated pin while $n-u=1$ there.

The **shortest repair** is to use $n=\min_S u$ and a minimizing pin $s$. Now $u$ majorizes the prescription so $C_b(n\mathbf1_S)\le u$. It follows that $\sum_{y\sim s}D_n(y)\ge4n-\sum_{y\sim s}u(y)\ge A+b(s)-3$ for addition $A$ at each pin. A fixed neighbour therefore has unbounded deficit, and the original sublinear bound contradicts Presburger definability. This joint-parameter assertion has no role in the planar or square-lattice decisions. No frozen file was changed.

---

## Report of the second referee (GPT-6.3 Astra), 26 December 2026

The referee's index gives a verdict on each numbered result. For Part I, 38 of 39 are CORRECT, and Theorem 10.6 is CORRECT AFTER REPAIR. For Part II all 15 are CORRECT. For Part III, 3 of 4 are CORRECT, and Theorem I is CORRECT AFTER REPAIR. All 67 results of `[G]` are CORRECT.

**CORRECT AFTER REPAIR.** Theorem I of Halting on periodic planar sandpiles holds with its full stated input and outputs. The 31-page proof needs a short argument at plane.tex, lines 854–869, p. 11. The issue is normalizing a rational contact when the test depends on a ceiling. The printed zero test is valid. The repair below proves it without changing the theorem, the algorithm or the search radius. All three numbered intermediate results are **CORRECT**.

### Precisely what follows

Use finitely many vertex types with integer two-dimensional displacements paired by reversal. The lift is locally finite and promised planar as an abstract undirected graph. A free action by two periods with finite quotient gives this format. Multiplicity, components of lower rank, arbitrary finite integer heights, unstable periodic backgrounds and changes of either sign at finitely many actual vertices are allowed. The input need not provide a drawing. Stabilizing pointwise means that every vertex fires finitely often in a complete legal history.

- Lines 77–83 decide any given finite firing threshold, infinite count at a vertex, existence of an infinite count anywhere and infinite total work. They give effective Presburger descriptions of the infinite-count set and the graph of the finite counts. An infinite set of locations each firing only once already gives infinite total work.
- Lines 85–87 additionally decide, on a connected stable periodic background, whether **some** positive mass at a specified site causes infinite local activity and compute the first such mass if one exists. Read “any” at 56–57 existentially. A specified-mass decision by itself does not certify that no mass works.
- [Cairns, §§1.6 and 2.5, pp. 6, 11–13](https://arxiv.org/pdf/1508.00161v2) distinguishes the three prediction problems with additions from the planar conjecture allowing removals. The proof answers the first planar conjecture for precisely the ordinary undirected model above. The second conjecture on unary networks, general directed dynamics and questions about the exact round of a firing are outside Theorem I. [Cairns, Theorems 2–4, pp. 18–19, 25–27](https://arxiv.org/abs/1508.00161v2) prove the three specified-input problems undecidable on the cubic lattice. Their reduction uses the origin alarm, finite versus infinite total work in the lazy simulation, and an all-site trigger, respectively. A computable reduction from any of those undecidable problems to the corresponding decidable planar one is impossible.
- The planar paper asserts computability. Its lines 119–121 expressly disclaim a polynomial bound in the graph description. Square-lattice complexity requires separate arguments, summarized below.

### The required repair

At zero longitudinal cost in case (iii), \(c\) is a stop endpoint. The row profiles \(G\le F\) touch, have mesh \(1/k\) and must pass a test involving band realizability of \(\lceil G_i+cy\rceil\). Moving the touch to zero by an arbitrary common **fractional** shift would preserve real differences but could change the rounded field nonuniformly. Subtract \(1/2\) from \((1/2,0)\). The ceiling changes from \((1,0)\) to \((0,0)\). Thus mere invariance under additive constants after rounding is insufficient.

**Shortest textual replacement at 864–865.** Subtract an integer from both profiles to put one touching value in \(0,1)\). Enumerate the \(k\) possible values there. This retains a finite mesh and commutes with the ceiling. Compare [G, test.tex 121–140 and P, profiles.tex 117–139.

**Proof preserving the printed zero test.** Reduce \(c=p/d\), so \(d\mid k\). Round all rows of both profiles upward to the \(1/d\) mesh. A difference inequality with bound in \(d^{-1}\mathbb Z\) survives because this rounding is monotone and commutes with translations on that mesh. This covers all primary template inequalities, including cell displacements. Leave the auxiliary perturbed profiles unchanged. Order and a touch persist. The rows requiring partial inward validity can only decrease in number. Since
\[
             \lceil\lceil dx\rceil/d\rceil=\lceil x\rceil ,
\]
the rounded field on every slice is unchanged. If the new touching entry is \(r/d\), solve \(r+pj\equiv0\bmod d\), translate both profiles by \(jl\) in the transverse period direction and subtract the integer \((r+pj)/d\). The common value is zero. For each requested band, realize a band wider by \(|j|\) before translating. This proves preservation of the whole-band condition. The normalized witnesses form a subset of the original allowed witnesses, giving the converse. The profiles actually produced by freezing the maxima at 1261–1315 already have this smaller mesh.

### Per-result verdicts

[...]

The planar paper has Theorem I and the following two lemmas and one proposition. I also give the verdict on each independent block of unnumbered reasoning. The section numbers after each entry refer to the forward audit, which gives the individual calculations and source lines.

- **Theorem I (67–88, p. 1) — CORRECT AFTER REPAIR.** The branch algorithms terminate and recover the actual least count, so every requested predicate follows. The only mandatory addition to the reasoning is the normalization above.
- **Lemma 2.1 (194–304, p. 3) — CORRECT.** Contract trees only in finite patches. Four forced grid faces imply a unimodular pair of steps and at most one diagonal. Parallel groups have reverse orders across a link. Within a disk, separating vertices partition a port group into intervals. Two disjoint paths to different terminal groups fix the cross-interval order, and a subdrawing attached at one separating vertex can be replaced without disturbing any other group. Thus the choices for opposite directions coexist in one periodic cell. [Iwano–Steiglitz, Theorems 5.1 and 6.1](https://www.cs.princeton.edu/~ken/Planarity88.pdf) concern vertex-accumulation-point-free drawings. The direct argument supplies the needed drawing from the weaker promise. See §§2.1–2.2.
- **Lemma 3.1 (487–533, p. 6) — CORRECT.** A cylinder maximum and a harmonic tilt bound the positive end. Along a tangent use unbounded translates or a physical limsup, separately at each end. The error is uniform in the chosen finite window. A finite improvement then contradicts the normalized maximum. The quotient harmonic correction and its denominator \(M\) are essential. See §§3.3–3.4.
- **Proposition 4.1 (674–747, p. 9) — CORRECT.** Two stopped searches or overflow at \(2M\) decide existence in stable rank one. Relative windows with bounded-above tails use nonpositive cycle weights. When the raw table explodes, finite speed confines possible zeroes. Choose the repeat and offset bounds before the tail cut, so both shifted substitutions preserve nonnegativity. See §§4.1–4.4.

#### Unnumbered steps

- **123–182, 306–357 — CORRECT.** Tree shifts give displacement cosets. Conservation deals with finite components. Delete actual loop incidences with the matching height change. Finite causal cones, first excess and persistent enabledness identify the counts. The cylinder argument uses a simple essential curve even for a nonprimitive translation. See §§1.2–1.3, 2.3.
- **359–485, 535–575 — CORRECT.** Transport and normalized neighbour maxima identify the explosive-mass criterion \(E\). Regularization first chooses a trial gradient. Independent winding forces integral cell vertices, and harmonic translation and the exclusion lemma forbid nonzero \(2M\)-lattice points in the linked hull. The determinant gap, signed rational approximation and final triangle give the stated radius. See §§3.1–3.5.
- **577–672, 749–828 — CORRECT.** The two passage tests share a primary profile. Stopping, finite extension and the abstract game use their actual assumptions. Parallelism of windings of disjoint cycles follows from planar intersection. At 822 all computational uses take an integral direction. Section 5.2 gives the two-direction argument as well if the assertion is read for irrational directions. See §§4.1–4.2, 5.1–5.2.
- **830–901 — CORRECT AFTER REPAIR.** Supply the normalization proof above. The partial template includes every outgoing incidence at a required row. See §5.3.
- **903–1080 — CORRECT.** Every stored vertex has a local witness. Conditional on \(E\), every insertion is linked. In an increasing rate search the **old** attained rate anchors the cell. The new larger rate permits transfer at the old one, making every integral member accessible. Integrality then places the entire cell, including the new rational rate, in the linked hull. Polygon exits use the old edge contact and companions use the old vertex. Flat and segment insertions are covered separately. Last arrivals rule out endless phase rises. Redirection gives one phase serving both sides. See §§5.4–5.5.
- **1082–1327 — CORRECT.** Contact marking leaves room for the jump collars even at the truncation boundary. For 1148 take the floor of an upper bound. At 1317 the frozen scores are integral after clearing the common denominator. The trial estimate comes before the actual gradient estimate. Only at 1324–1325 can the constructed hull be identified with the whole linked hull. See §§5.6–5.7.
- **1329–1706 — CORRECT.** The normalized edited envelope admits simultaneous finite realizations. Binary penetration, periodic strips and segment barriers use leastness. At 1417 use an integral ceiling and error as in the applications, or floor them after observing integral drift on the side collars. Qualitative polygon equality supplies the wall witness before the effective cut. See §§6.1–6.7.
- **1708–1909 — CORRECT.** The path test excludes a winding obstruction at a wall, and the last-contact labels order the remaining lanes. Annular realization turns accepted local data into a physical solution. See §§7.1–7.4.
- **1911–2037 — CORRECT.** The bounded-count decision works independently of the prior feasibility result. Nested polars, bounded components and uniform strip widths cover the least solution when it exists. This resolves the apparent recursion at point support. See §§8.1–8.4.
- **2039–2484 — CORRECT.** For exploding raw data use the count sign. Growth and tight-edge choices give compatible profiles, including real slopes. Exterior comparison and corner cutting give rationality. A terminal phase exists. Uniform obstacle and path-shortening bounds avoid a terminality oracle. Searching the resulting formulas includes the actual least solution on every positive input. Reassembly uses fixed coefficients throughout. See §§9.1–9.7 and the reverse check.

### The Zenodo paper and the original question

**CORRECT within its stated scope.** I read the mathematical argument in [García-Argüelles, Zenodo 25506133, version 1.0](https://zenodo.org/records/25506133) separately. The full audit covers every numbered mathematical result and §26, including the proof by positive and negative certificates, with a second dependence check in §D. It does not rely on the later planar theorem.

- **Theorem A — CORRECT.** For an explicit stable square table with values zero through three, existence of an explosive mass at the origin is primitive recursively decidable. The bounded geometry gives finite tests even on the negative side. This answers [Levine's earlier question](https://slmath-production-assets.sfo3.digitaloceanspaces.com/ckeditor_assets/attachments/278/msri-open-problem.pdf).
- **Theorem B — CORRECT.** A nonnegative periodic square table may be unstable. For a specified finite list of **nonnegative additions**, pointwise stabilization is decidable. The affirmative bound is spatially uniform for that instance. After the positive prefix, pin feasibility has two complete certificate searches and the ensuing first-infeasible-pin search is used only when termination has been proved.
- **Theorem C — CORRECT.** First decide existence by A. On success search in order using B, otherwise return zero. This computes the least explosive mass with the stated convention.
- **Corollaries 25.1 and 25.3 — CORRECT.** Total work for a specified list and robustness under every finite addition have separate tests. The latter requires both failure of explosiveness and zero full-front polar.

In particular the phrase “any periodic + finite” in the quoted question needs its sign convention. For an exploding alternating table on the square lattice, give evens four chips, odds zero and remove one chip at the origin. Then \(u(x)=\lfloor\|x\|_1/2\rfloor\). Substitution gives an upper stabilizer. Through twice that many rounds the edit cannot affect the firing decisions there, proving equality. The counts are all finite and unbounded in space. This is outside Theorem B and is covered by the planar paper.

### Complexity on the ordinary square lattice

These bounds use separate supplied proofs, checked in COMPLEXITY and SPARSE. They are independent of the runtime of any implementation distributed with the Zenodo paper. Use an explicit period table of index \(N\), a square of side \(L\) containing all edits, and input bit length \(b_{\rm in}\).

- **[P, Theorems I–II, Corollary 9.1] and [S, Theorems 1.1–1.2] — CORRECT.** On a nonnegative periodic input with either sign of finite change leaving nonnegative heights, pointwise stabilization is in deterministic time polynomial in \(N,L,b_{\rm in}\). This is **P** for spatially explicit input, with binary heights. Arbitrary sparse binary positions give a deterministic **EXPTIME upper bound** by padding. The existence of an explosive mass, the least such mass and robustness on explicit stable tables are in P. The least mass when finite is polynomial in \(N\). See introduction.tex 26–52 and signed.tex 47–81.
- **[P, Theorems 9.2, 9.3 and III] — CORRECT.** Finite total work has a polynomial decision in the same spatial parameters. Include the queried site in the box for the polynomial threshold test with a unary threshold. For the signed case on an exploding raw input one may use the polynomial count description from [S] if the edit stabilizes. Specified stabilization, total work and ever firing are already \(\mathsf{NC}^1\)-hard under nonuniform projections, even using only unit deposits on a stable table fixed per input length. This encodes formula evaluation and leaves the tight parallel complexity unresolved.
[...]
- **[P, Theorems IV–V] — CORRECT.** Constructing the whole count graph is a stronger output. The upper bounds in ceiling.tex are singly exponential in a polynomial of the table size when an explosive mass exists, with a polynomial spatial factor. In the other case the exponent can depend polynomially on the numerical positive mass as well. This gives a doubly exponential upper bound in general binary input length for that construction. There is no matching lower bound here.

#### Separate error in a companion paper

**[P, Theorem 10.6] — CORRECT AFTER REPAIR.** The comparison at threshold.tex 444–449 is **false**. This theorem concerns varying pin height and is outside the dependencies of the planar paper and the preceding time bounds. Put four chips on each site of a five-site plus sign \(S\) on an empty square. Firing all five once and the centre again stabilizes, so \(u=2\) at the centre and \(u=1\) on the arms. With \(n=\max_S u\), \(D_n=n-C_b(n1_S)\) vanishes on all five pins. It cannot dominate \(n-u\) on the arms, and the claimed neighbour sum at the centre is \(0<1\).

Replace the maximum by the **minimum** and take a minimizing site. Now \(n-u\) is good, at most \(n\) and nonpositive on the pins. The greatest such field \(D_n\) dominates it, with equality at the chosen pin. This gives the required neighbour sum by the edited inequality. The rest of the proof and the independence check are in COMPLEXITY §5.3. The bounded-count input used by plane.tex ends earlier in threshold.tex.

---

## Review of the repaired Section 10 of Part I, 26 December 2026

**Verdict. Theorem III and all six numbered results in Section 10 are proved in the supplied version.** I found one citation error, affecting two passages. The origin conditions and the choice of the minimum pin do the mathematical work required of them. I found no false or vacuous item.

[...]

| Item in `threshold.tex` | Verdict | Exact reach |
|---|---|---|
| Theorem III, 1–18, 234–305 | **Pass** | Polynomial in the numerical parameters $N,L,k$ and input bit length. Nonuniform $\mathsf{NC}^1$ hardness under projections already at $k=1$. |
| Lemma 10.1, 20–94 | **Pass** | All three assertions under interior of the full-front polar, including every start on the induced graph. |
| Lemma 10.2, 96–157 | **Pass** | Confined low paths up to the first edit or the requested cut, with additive cost through $i\le NK$. |
| Proposition 10.3, 159–232 | **Pass** | A polynomial radius for finite excess or a uniform deep lower bound for infinite excess, with $S_0$ measured from zero as at 106–108. |
| Theorem 10.4, 307–355 | **Pass** | Polynomial construction for numerical pin height and box side. Computable graph on the stabilizing domain of Theorem II. |
| Corollary 10.5, 357–407 | **Pass** | All finite seeds in an origin ball with infinite closure under the stated cone hypotheses. $M=0$ and a polynomial sufficient disk radius both follow. |
| Theorem 10.6, 409–478 | **Pass** | Failure of $E(b)$ implies failure of joint Presburger definability for every fixed nonempty finite $S$. No converse is claimed. |

**Citation correction.** At 308–311 and 358, replace the attribution to [L, Remark 9.2] with **[L, §9, p. 53, between Remark 9.2 and Proposition 9.3]**. In `Sandpile.tex` the timetable remark ends at line 1983. The two questions begin at 1987 and 1991. Page 5 also distinguishes existence from construction, and [p. 54](https://arxiv.org/pdf/2612.09288v1#page=54) returns to the collar and asks the joint question. The locator at 410 is correct. This is bibliographic only.

[...]

---

## Review of the repaired Part III, 26 December 2026

**Verdict — Theorem I is proved for the stated undirected planar input model.** I found no blocking gap in the revised proof or its termination argument. I recommend clarifying three conventions below. The proof gives effective Presburger descriptions for each instance, including finite counts on edits of an exploding periodic table. The separate mass question is existential.

**Case (iii) passes in both directions.** The integer normalization at a touching row preserves the fractional part. The two cylinder stops already give the bound needed for a finite search. The partial inward constraints include edges *to* omitted rows. In the converse argument the trace produces the ceiling on an entire sufficient band, and the reduced denominator divides the prescribed product. See the checks below for manuscript lines 646–672, 854–873, 957–973 and 1253–1321.

| Part of the manuscript | PDF pages | Verdict |
|---|---|---|
| Theorem I and the component reduction | 1–2, 31 | Pass, including signed edits and disconnected lifts |
| Lemma 2.1 and separation | 3–5 | Pass under abstract planarity |
| Fields, Lemma 3.1 and linked radius | 5–7 | Pass, with no gradient oracle |
| Cylinders and Proposition 4.1 | 8–10 | Pass, including unbounded finite counts |
| Stable rank-two search and support estimate | 10–17 | Pass, including the three perturbation tests |
| Edited envelope, binary growth and exact sectors | 17–22 | Pass with integer ceilings as used |
| Trial, wall and lane tests | 22–24 | Pass for necessity and sufficiency |
| Bounded least counts | 24–26 | Pass using the stage cap in line 2019 |
| Exploding periodic input and recovery | 26–31 | Pass, including the conditional radius proof |

The three places I would tighten are as follows.

- **Lines 822–828.** Specify integral polar directions for the displayed choice of integral forms. I give an extension if a real direction was intended.
- **Lines 1417–1443.** Write “integer ceiling” and allow increases up to and including it. A one-column example below shows why the intermediate binary inequality cannot simply be used with a fractional ceiling. Flooring repairs that reading.
- **Lines 1954–1956 and 2018–2027.** State the $NK$ cap at the first description of the iteration. A polar of empty interior may never occur.

These are local clarifications. The proof uses integral directions, integer ceilings and a finite prefix of the iteration. The final section of this report checks the complete decision procedure and the dependency order for all outputs.

[...]

**Final assessment.** All four outputs of Theorem I and its connected stable-background mass assertion follow. I find no remaining mathematical obstruction to the verdict in this revision.
