# resistance: check of the whole proof and referee report

This check was written by an AI model. No person has checked the proof. Part 1 is the own check of the agent that wrote the text. Part 2 is a referee report by a separate AI agent; it covers the two texts interface and resistance, so their check files have the same Part 2.

[resistance.tex](resistance.tex): checked source `439356af4fbe93d828e9765def75bba501b7dda0a98c3eaab1ab3dfab1452e9b`, file here `f0642a29bf88640716b43ef41655cef23c04a6a8d32a01b1d9cf4f3a8097cbd5`. The referee report lists this checksum for the source that it read. The file here differs from the checked source only by three comment lines at the top, the label on every page, the notice on page 1, the section "Provenance of this text" and the document data.

For reverse.tex, logarithmic.tex and overlap.tex the referee of Part 2 read later versions than the files in this repository (their checksums are in its last table); its line numbers for them (R, L and O) refer to those versions.

Part 2 asks for two repairs of citations in texts that this one uses. The first is in Lemma 2 of reverse.tex: the file [reverse.tex](reverse.tex) here cites Járai, Theorem 2.11 and Corollary 4.4 together at that place, so the remark applies to the second of these. The second is in Lemma 4 of the later overlap.tex; the file [overlap.tex](overlap.tex) here does not contain that citation.

Line numbers below for the texts interface and resistance refer to the checked sources; between the title and the bibliography add 13 to find the line in the file here.

In the text below, names of files that are not in this repository are plain words, and quotations of sources that are not posted and sentences about the logs of the run are omitted and marked or dropped. No objection and no limit was removed.

**Part 1: check of the whole proof**

Checked December 21, 2026. The proof gives exponent one on the logarithm for the full avalanche. Its power estimate concerns a prescribed terminal segment of the waves, and does not give a power upper tail for the full avalanche.

1. I checked the input comparison in Lemma 2 of reverse.tex. Burning in the final recurrent field while holding the source recovers the last wave if present. Undoing any number of waves contained in one set changes heights only on that set and its neighbors. The adaptive burning construction realizes the upper sets by successive pasts of one tree, and gives the exterior tree with free boundary at the hole conditional on the observed sets. This uses the uniform law of the final field, not a law conditioned on the avalanche being nonempty. The small-box path and height check in a program that is not in this repository covers this input.
2. The Dirichlet matrix on the square uses the positive Laplacian. Its inverse is one quarter of the walk Green matrix, so the logarithmic coefficient is \(1/(2\pi)\). Ground the exterior for the inverse and subtract the resulting voltage from the resistance. The equilibrium charges sum to one and are nonnegative. The minimum formula follows by expanding the positive quadratic form about these charges. The trial probability has mass at most \(2/s\) per projection index. Summing \(\log(s/(1+j))\) over indices with displacement \(j\) costs \(O(s)\), including the diagonal. The bound for the complementary voltage holds uniformly on the enlarged square.
3. I checked Lawler and Limic, arXiv:math/0403309v1, §2 and Theorem 1, in the supplied text. With the nearest-neighbor walk based at the tested vertex the connected set gives every required unit shell from \(2d+2\) through \(n-1\) for large \(s\) and \(d\le2\sqrt s\). Hitting this shell subset implies hitting the connected set. An exit to \(2n\) stays in the range of the bounded voltage. Truncation costs at most \(t\) in energy because the original boundary current is one. In the Hardy proof of logarithmic.tex the lower bound on diameter is needed to have zeros on all test circuits centered at a nearest zero, which holds with radius ratio \(1/512\) here. The cutoff energy costs \(O(t^2)\) extra. The two truncation choices then give exactly (2).
4. In the trial voltage for an enlarged hole the cross term vanishes since the correction vanishes at both old terminals. Making the voltage constant on the enlarged set cannot raise energy because its interior boundary already has that value. Dirichlet's principle and monotonicity imply (3), with the sign of the resistance change as stated.
5. The faces about the original hole are connected by the removed dual identifications, so the dual of the induced exterior graph is wired at precisely these faces in the bulk. Edges entirely within the split root set never occur in a rooted forest. If a newly covered corner is farther than one edge from the old set, its path passes through a neighbor of that set using two edges. Both cannot be parallel to the given edge into the old set since that edge is missing. The chosen perpendicular edge has dual incident to the merged vertex. A path starting outside the new past avoids that edge. Therefore an edge between the adjacent corners in the proof belongs to its cut. A face touching an old neighbor is itself within distance one of a face of the old set. This verifies the condition on the whole interior boundary of the new dual set. For a large excursion a radial path from the far site stays beyond the old hole and must cross the cut before the sink.
6. The corollary of interface.tex is used for the unconditioned dual exterior in the specified-ball estimate. Its circuit estimate is also used conditional on the far primal edges. Conditioning a uniform tree contracts included edges and removes excluded ones. All further identifications stay beyond the testing circuit and cannot wire any site of its interior to the old set. Adding roots along the circuit leaves the contact law inside independent of the exterior graph by Wilson. A large radial jump also requires the two disjoint crossings in the exterior region. These are measured by the conditioned data, so the inverse logarithm multiplies the crossing bound. The latter and the initial two-crossing estimate use the free-annulus comparison detailed in overlap.tex, Lemma 4. No independence between the two events was assumed.
7. On small jumps all required boundary sites have radius at most \(8s\) and are within two of the truncated path set. The cutoff equals one there. The rational function of distances has gradients \(O((1+d)^{-1})\) after clipping, since both distances are Lipschitz and the numerator is at most the distance to \(P\). Nonzero at an endpoint requires the path set to be within \((32+d)/8\) of that endpoint. For the other endpoint this is at most \(d/4\) for sufficiently large \(d\), including the one-step shift. Hence the square probability estimate applies. In the energy identity the Laplacian term vanishes at both terminals as well as in the interior. The gradient-square expectation uses the bound at both endpoints. Splitting the sum at \(\sqrt s\) gives a constant divided by \(\log s\). The integrand and cutoff are only used for a bounded jump when comparing the two resistances.
8. The capped potential is nondecreasing. If a step of ratio at most eight crosses the stopping threshold, the capped value is at most the new uncapped potential by the lower bound from (1). If the ratio is larger, the overshoot is immaterial and the crossing probability times the integrated tail gives the exponential moment whenever \(\theta\kappa<\alpha\). For \(8s>R\) only the probability at \(8s\) is needed. The initial event with \(s_1\le R^{2/3}\) has a fixed positive multiple of \(\log R\) of potential left. Iterating the exponential moment through \(\lfloor c\log^2 R\rfloor\) steps pays at most \(Cc\log R\) in the exponent. Choosing \(c\) small preserves a negative power.
9. The wired box of radius \(\lceil R^2\rceil\) eventually satisfies all size conditions. Its expected wave count is \(O(\log R)\), and the event of first reaching the rim is local. The coupling error from overlap.tex is a power. Markov's inequality gives the full radius tail, and the deterministic fourth power bound on total topplings preserves the reciprocal logarithm. Finiteness allows the limit for the last waves by first imposing fixed confinement. Rounding the radius down and decreasing \(c\) preserves the finite-volume hypothesis for real radii.
10. I ran a program that is not in this repository on 118 randomly sampled exterior trees with irregular holes and box radii 6, 16 and 32. It checked all 7,888 boundary sites of the enlarged dual holes and the dual forest structure. It also solved the two voltage problems and checked the trial-energy inequality and cutoff identity for 24 samples. The first version of the check identified parallel corner edges in the test for presence of a tree edge. It now stores the original lattice edges before wiring and verifies the full dual forest. The numerical checks use small auxiliary voltage boxes to test the identities, independently of asymptotic scale requirements.

---

**Part 2: referee report**

# 20 · First contact and avalanche tails

## Statement fidelity and selection

The question set for the run:

[Quotation of the source omitted. It asks for a power bound on the tail of the radius and of the number of toppled sites.]

The second target of the run:

[Quotation of the source omitted. It asks for a better proof of the logarithmic bound in Bou-Rabee's manuscript.]

The baseline is Theorem 1.1 of that manuscript, main.tex 65–74:

[Quotation of the source omitted. It is the bound μ(ρ>R)+μ(Q>R) ≤ C(log(R+2))^{-a}.]

I chose **interface** and **resistance**. [One sentence on the logs of the run is omitted.] They supply a new unconditional rate for the complete avalanche. The line law (07:24) restricts possible slow scales and the later tests and reductions still require further estimates to get the desired full power. The agent keeps the main problem open. I agree.

### 20a · First boundary contact, Theorem 1, (2), Corollary 2 and the annular application — VERIFIED

Use a finite connected unit-weight plane graph with edge copies distinguished. Roots A and P are disjoint, nonempty and individually connected. Choose a uniform spanning forest with exactly one root per component, coloring components from A zero and those from P one. $Y(S)$ counts all edge copies from $S\subseteq A$ to color one in the graph. A lattice square $B_l(w)$ is closed in maximum norm and intact if all lattice edges and unit faces are present with no extra edges at strictly interior sites. Radii are integral here, constants absolute.

* If an edge joins A to P, $l\ge4$ and every $B_l(w)$ for $w\in S$ is intact and misses P, then $\Pr(Y(S)>0)\le (C/\log l)\,\mathbb E Y(A\cap\bigcup_{w\in S} B_l(w))$.
* Without a joining edge, for $w\in A$ with intact $B_{10l}(w)$ missing P and A reaching outside $B_{8l}(w)$, $\Pr(Y(A\cap B_l(w))>0)\le C/\log l$ for $l\ge4$.
* With only A as roots, $A\subset B_r$ connected of diameter at least $r/2$, take all paths from its neighbors back to A including endpoints, with union U. In intact $B_{64r}$, $\Pr(U\not\subset B_{4r-1})\le C/\log(2+r)$ and for every $v\in B_{16r}\setminus A$, $d=\operatorname{dist}_\infty(v,A)$, $\Pr(U\cap B_{\lfloor d/4\rfloor}(v)\ne\varnothing)\le C/\log(2+d)$. Only the exit bound allows arbitrary surrounding graph and just intact $B_{4r}$.
* In the annulus of reverse.tex 57–61, connected inner roots in $B_{r+2}$ of diameter at least $s$, outer roots starting at radius $r+s$, $20\le s\le r$, the chance of any inner contact is at most $C(r/s)/\log s$.

The 11:16 summary is accurate with these restrictions. **Read the abstract with the intactness conditions.** In interface.tex 18 “a planar lattice patch of comparable diameter” alone would admit two vertical root sides at distance r joined by r disjoint horizontal rows of length r at even heights, with missing odd-row interiors. The resulting induced planar lattice graph has diameter at most $4r$. Each row independently omits one uniformly chosen edge. Hence the probability of a left contact is $1-(1-1/r)^r$, contradicting the unrestricted reading. A precise replacement is “For separated connected roots with the intact neighborhoods and reach of (2), each tested patch has contact probability at most $C/\log l$. Corollary 2 bounds the union over neighbors for the stated distant targets.” See I5 for a sufficient uniform-margin version of the abstract as well. This caveat concerns the summary. The stated theorem and corollary use the necessary local geometry. They provide the conditional and fixed-target estimates needed below.

### 20b · An inverse logarithm, Theorem 1 — VERIFIED AFTER MINOR FIXES

Use stable heights 0–3, add one grain at zero to the infinite-volume uniform recurrent law on $\mathbb Z^2$, and use maximum norm. A wave fires zero once and stabilizes the rest with zero held. For an empty avalanche the radius $\rho$ and total topplings Q are zero. Treat failure of finite legal stabilization as infinite until it is excluded. There are absolute $a,c,C>0$ such that for **each real $R\ge2$**
$$
\Pr(\rho\ge R)+\Pr(Q\ge R)\le C/\log(2+R).
$$
The same upper bound holds with the number of distinct toppled vertices in place of Q. The probability that the **union** of the last $\lfloor c\log^2R\rfloor$ waves reaches maximum norm at least R is at most $CR^{-a}$, both in infinite volume and under the uniform recurrent law in any centered wired $B_N$ with $N\ge1000R$. Missing waves are empty and this estimate is unconditional. The finite-box clause modifies the last-wave statement. The theorem does not supply a power bound on the number of waves.

[One sentence on the logs of the run is omitted.] The explicit logarithmic exponent one meets the second target. The main target remains unresolved even for radius alone. The polynomial estimate is for a growing terminal list. Passing to the complete avalanche uses Markov at that list length and costs order $1/\log R$. The expected time at most $C(1+\log R)^2$ in reverse Theorem 3 explains the limit of this particular domination. It concerns growth of the larger comparison sets, with no corresponding lower estimate for actual waves. The conditioning in resistance.tex 73 is on the comparison sets alone, constructed from a uniform final field.

**Two citation repairs in current imported proofs.** Both references are used in proving the theorem. Neither changes any quantitative or qualitative statement.

1. In reverse.tex 52, Lemma 2, replace “Corollary 4.4” by “Járai, Theorem 2.11(i) and §2.3, first paragraph.” In the cited v3, Corollary 4.4 is the recurrent-to-tree bijection. It does not assert invariance under addition. Addition stays in the recurrent class, translates reduced-Laplacian classes and is bijective by uniqueness in Theorem 2.11. See B1.
2. In overlap.tex 119, Lemma 4, change “proof of Lemma 5, (12)” to “proof of Lemma 3, (9), uniform-recurrent.tex 282–299.” I checked the current PDF's numbering as well. The required harmonic edge estimate holds on an interior square with no assumptions on the exterior beyond those in Lemma 4. See B6 for the deduction from lower-endpoint Lemma 2 and the book.

I checked the current proofs through their dependencies, including the adaptive construction used by reverse, the independent proof of its required product law, and the harmonic estimate from the subquadratic agent. The agent's own check files were used only to identify claims. In particular the resistance bound uses the Hardy part of logarithmic Lemma 2 and its final quadratic barrier. Its sharpness comment additionally uses the reversed-color variance argument. The older independent-annulus reciprocal bound and the separate avalanche reduction in logarithmic are unnecessary. I checked the free-annulus estimate used here directly in ABNW. Overlap's role is its local law and the optional torus estimate, without its sink-switching reduction. The references to the local comparison method and the original logarithmic proof are contextual.

## Step tables

Line numbers refer to the captured TeX sources. I, D, R, L, O, A, U and F denote interface, resistance, reverse, logarithmic, overlap, adaptive_frozen_hull_markov, uniform-recurrent and lower-endpoint, respectively. The evidence labels below refer to I1–I7, B1–B7, E1–E6 and S1–S7. The two computation rows refer to my prefix enumeration and cut checks with counts and cut output. They supplement the arguments. No proof step relies on an empirical rate.

### Interface and its applications

| Source and lines | Step | Dependencies | Method and evidence |
|---|---|---|---|
| I 22–24, L 38 | Wilson sampling after root identification | Lyons–Peres 4.1, finite connected quotient with unit edge copies | cited result with hypotheses checked · I1 |
| I 24, L 40–50 | One-color marginal and current | First Wilson query, absorbing roots, summation by parts | re-derived in full in writing · I1 |
| I 24, 79, O 117 | Projection law for forests and identifications | Reduced incidence minors, gradient spaces | re-derived in full in writing · I1 |
| I 79, O 117 | Domination and ordered coupling | Lyons 6.2 and Lyons–Peres 10.4, nested finite spaces and edge inclusion order | cited result with hypotheses checked · I1 |
| I 24, 67, 81 | Bou-Rabee Lemma 5.2 and reversed moves | main.pdf p.18, disjoint nonempty roots, component splitting | re-derived in full in writing · I1 |
| I 25–28 | Ramp bound including S smaller than A | Delete other zeros, harmonic energy minimum | re-derived in full in writing · I1 |
| I 39, R 72 | Complementary tree and fundamental cut cycle | Face parity, Euler, tree plus one edge, bridge and loop cases | re-derived in full in writing · I1 |
| I 39 | Uniformity under gluing and deleting fixed trees | One root per component, labeled fixed joining subtree | re-derived in full in writing · I2 |
| I 41 | Stopping iff a hit occurs | b remote, complementary path lists all other cross edges | re-derived in full in writing · I2 |
| I 41–43 | Exact stopped event in both directions | Avoidance in original dual and color of z force the oriented prefix | re-derived in full in writing · I2 |
| I 43 | Uniform conditional law on the deleted graph | Constant weights, extending tree witnesses connectivity | re-derived in full in writing · I2 |
| I 45 | Exposing the erased path after deletion | Wilson first at z, fresh walks after conditioning | re-derived in full in writing · I2 |
| I 45 | Simple closing cycle and untouched side | First root hit, planar dual crossing order | re-derived in full in writing · I3 |
| I 47 | Even boundary and alternate path | Unit faces, mod-two boundary includes e once | re-derived in full in writing · I3 |
| I 47 | Surviving root-to-root rim segment | Cancellation off rim, last zero before first one | re-derived in full in writing · I3 |
| I 49–52 | Lower energy on disjoint rims | Cauchy with lengths at most 8j | re-derived in full in writing · I4 |
| I 53–58 | Exact cutoff identity | Expand edge squares and sum at vertices | re-derived in full in writing · I4 |
| I 59 | Localized expected surviving contacts | Harmonicity, weighted flux, restored contacts can only help | re-derived in full in writing · I4 |
| I 49, 59 | Cutoff error and bounded scales | Linear ramp in intact square, first hit itself | re-derived in full in writing · I4 |
| I 31–36, 59 | Theorem 1 | Average conditional lower bounds over path and all successful prefixes | re-derived in full in writing · I4 |
| I 39–47 | Independent stopped-law and rim test | 40,545 forests, two orientations, 67,960 successful cases | checked by my own computation · I7 |
| I 63–67 | Construct joining edge and preserve comparison | Detour on radius 6l, first A, add one roots | re-derived in full in writing · I5 |
| I 63–67 | Separated estimate (2) | Theorem 1 on inner patch, bounded ramp out to 4l | re-derived in full in writing · I5 |
| I 18, 63–67 | Abstract scope and perforated example | Cover when A large, logarithmic ramp when small, count row cuts | re-derived in full in writing · I5 |
| I 79 | Simultaneous target domination | Nested forest coupling and unique old paths | re-derived in full in writing · I6 |
| I 69–79 | Corollary 2 exit (3), including exterior variant | Stop at rim in free square, bounded packing and (2) | re-derived in full in writing · I6 |
| I 81 | Specified square, nearby centers | d at most 17r, packing in 3d and reach from each center | re-derived in full in writing · I6 |
| I 81 | Specified square, remaining centers | Joining path inside d, ramp to 2d, all within 64r | re-derived in full in writing · I6 |
| I 69–75, 81 | Corollary 2 hit (4) | Union, simultaneous domination, bounded scales | re-derived in full in writing · I6 |
| I 84, R 57–61 | Dyadic distance cover | Distance at least s−2, minimum of diameter and distance | re-derived in full in writing · I6 |
| I 84 | Annular exponent one | Strip or diameter packing, geometric sum | re-derived in full in writing · I6 |

### Current imports for the comparison and local law

| Source and lines | Step | Dependencies | Method and evidence |
|---|---|---|---|
| R 21, 38–52, D 25 | Finite termination and uniqueness | Expected hitting time and first excess firing | re-derived in full in writing · B1 |
| R 52, O 25 | One representative per class | Járai 2.11(i), finite connected undirected wired multigraph | cited result with hypotheses checked · B1 |
| R 52, D 73, 139 | Uniform output for a fixed addition | Recurrent closure and class translation, corrected Járai locator | re-derived in full in writing · B1 |
| A 26–31, R 38 | Passing criterion and tree count | Forbidden sets, invariant passing, threshold bijection, reduced determinant | re-derived in full in writing · B1 |
| R 48 | Recurrent punctured input before each wave | Delete source, then apply recurrent packets | re-derived in full in writing · B2 |
| R 48, main.pdf p.9 | Lemma 3.2, wave recovered after firing | One firing per site and subtraction on forbidden-set difference | re-derived in full in writing · B2 |
| R 50 | Last wave in first unburnt set | Holding a larger set can only block burning | re-derived in full in writing · B2 |
| R 50 | Undoing several waves, including short lists | Nesting and unchanged exterior burn order | re-derived in full in writing · B2 |
| A 33–54, O 127 | Shifted exterior and interior fields | Burn threshold and degree reductions, no forbidden subset | re-derived in full in writing · B3 |
| A 48–54 | Gluing and conditional independence | Inverse map, product counts on admissible factors | re-derived in full in writing · B3 |
| O 127, main.pdf p.11 | Bou-Rabee Lemma 3.4 | Tree restriction, exits at held vertices and inverse lift | re-derived in full in writing · B3 |
| A 56–73 | Lemma 1, closure under additional sources | Same exterior thresholds, closed old hull | re-derived in full in writing · B4 |
| A 75–113 | Adaptive freshness theorem | Induction with chosen source measurable from revealed information | re-derived in full in writing · B4 |
| A 122–139 | One-source factor and uniform exit copy | Internal forbidden set test and positive exterior degree | re-derived in full in writing · B4 |
| A 141–160 | One-tree theorem, forward construction | Threshold tree in each layer, later exits, deterministic continuation | re-derived in full in writing · B4 |
| A 162–172 | Decoding and cumulative past identity | Peel past, recover heights and next query, condition on seed | re-derived in full in writing · B4 |
| A 184–211 | Localization observation for changed sites | Closure, support changes on neighbors, admissible queries | re-derived in full in writing · B4 |
| R 52 | Whole sets and history of sets alone | Skip frozen sites, condition then average on fixed induced graph | re-derived in full in writing · B4 |
| R 40–53 | Lemma 2, joint comparison in one tree | Post-wave inclusion and grouped exposure, connectivity | re-derived in full in writing · B2–B4 |
| R 80, O 117, 121 | Conditional free domination on many patches | Exterior contractions, direct-sum gradient spaces and single-square lower comparison | re-derived in full in writing · B5 |
| R 80, O 123 | Two disjoint free traversals | ABNW v3 (5.3), Corollary 6.3 (6.2), k=2, planar UST, fixed ratio and small mesh | cited result with hypotheses checked · B5 |
| R 80, O 123 | Power across a long annulus | Independent upper comparison on separated round shells with gaps | re-derived in full in writing · B5 |
| R 80, D 133 | Initial past tail | Path through H, two subcrossings away from H | re-derived in full in writing · B5 |
| F 159–164 | First-difference bound | Book Lemma 3.24, d=2, balls of radius r/8 with closure inside harmonic square | cited result with hypotheses checked · B6 |
| F 150–166 | Lemma 2 at order zero | Maximize margin squared times magnitude, retain half on a smaller square | re-derived in full in writing · B6 |
| U 274–290 | Harmonic complement and norm of edge evaluation | One-site tests, orthogonal projection, both translates interior | re-derived in full in writing · B6 |
| U 291–299, O 119 | Lemma 3 proof (9), corrected locator | Order-zero bound applied to a forward difference, energy at most one | re-derived in full in writing · B6 |
| O 117–119 | Extreme inclusion gap | Projection diagonal by minor expansion and harmonic complement norm | re-derived in full in writing · B6 |
| O 121, 127 | Limits and finite individual pasts | Járai 6.1, 6.3(i), 6.4, wired exhaustion of locally finite square lattice | cited result with hypotheses checked · B7 |
| O 121 | Local edges in disjoint copies | Couple to independent free trees and sum marginal gaps | re-derived in full in writing · B5–B7 |
| O 123 | Localization with no volume loss | Any escaping past implies two crossings, one-ended limit | re-derived in full in writing · B5, B7 |
| O 125 | Recover pasts from local agreement | Finite internal trees and unique exits lie inside matched edge list | re-derived in full in writing · B7 |
| O 127 | Conditional height sampling and factorization | Held-set product, distinct components share only the sink | re-derived in full in writing · B3, B7 |
| O 113–128 | Lemma 4 total variation | Balance at floor of geometric mean, limit of finite lists | re-derived in full in writing · B7 |
| O 130, R 93 | Optional resistance and torus comparison | Cofactors, unit injection, Fourier modes and wiring | re-derived in full in writing · S6 |

### Resistance inputs and the comparison-time assertion

| Source and lines | Step | Dependencies | Method and evidence |
|---|---|---|---|
| D 51–55 | Killed walk Green identity | Lawler–Limic (2010) Prop. 4.6.2(b), finite dimension-two square, symmetric nearest-neighbor walk | cited result with hypotheses checked · E1 |
| D 55 | Potential kernel asymptotics | Lawler–Limic Theorem 4.4.4, simple walk including periodic case | cited result with hypotheses checked · E1 |
| D 51–55 | Coefficient and uniform error | Visits divided by four, distances to rim, diagonal regularization | re-derived in full in writing · E1 |
| D 55 | Equilibrium charges and minimum over probabilities | Constant potential, total current one, positive inverse | re-derived in full in writing · E1 |
| D 55 | Resistance lower bound | Pair distances on P | re-derived in full in writing · E1 |
| D 55 | Projection trial and local bounded voltage | Connected coordinate span, logarithmic sum and Green lower bound | re-derived in full in writing · E1 |
| D 57 | Dense radial set | Near point, diameter, unit shells and completion | re-derived in full in writing · E2 |
| D 57 | Escape estimate | Lawler–Limic 2004 Theorem 1, generating centered walk, finite moments, shell parameter one | cited result with hypotheses checked · E2 |
| D 57 | Small-distance voltage | Stop bounded voltage in disk or on P, large and small s | re-derived in full in writing · E2 |
| L 85–92 | Hardy inequality, nearest zero | Paths to all needed rims, sum via centered maximal function | re-derived in full in writing · E3 |
| L 93 | Mean deviation and change of centers | Count coordinate path congestion, bounded area ratio | re-derived in full in writing · E3 |
| L 93 | Pointwise maximal bound | Telescope dyadic averages including last site | re-derived in full in writing · E3 |
| L 94 | Maximal inequality and energy control | Direct covering and integration of truncated level sets | re-derived in full in writing · E3 |
| D 59–63, L 89 | Changed zero sets and diameter ratio | Reach s/4, maximal distance 32s, K=512 | re-derived in full in writing · E3 |
| D 59 | Truncated energy | Edge contraction and boundary flux one | re-derived in full in writing · E4 |
| D 59–63 | Localized weighted estimates | Cutoff energy, Hardy, two allowed truncations | re-derived in full in writing · E4 |
| D 42–49 | Lemma 2 | Green asymptotics and two distance regimes | re-derived in full in writing · E1–E4 |
| D 66–70 | Trial change of voltage | Orthogonality and constant inner boundary permit flattening | re-derived in full in writing · E4 |
| D 68–70 | Resistance change (3) | Dirichlet minimum at old voltage, monotone resistance | re-derived in full in writing · E4 |
| L 45–50, R 118–120 | Mean contact count with colors reversed | Rim stopping and bounded ramp | re-derived in full in writing · E5 |
| L 63 | Covariance via first successful query | Wilson and raw trace domination | re-derived in full in writing · E5 |
| L 65–71, R 120 | Single-square cost in either ordering | Remove outer killing when needed, reflecting comparison and conductance | re-derived in full in writing · E5 |
| L 73 | Within-square Harnack | Lawler–Limic 2010 Theorem 6.3.9, nonnegative harmonic p on half-square, compact quarter-square | cited result with hypotheses checked · E5 |
| L 73–78 | Weighted number of trace pieces | Squared displacement, comparability and conditional success | re-derived in full in writing · E5 |
| L 79–83 | Killed Green sum and variance bound | Symmetry, degree four, last step to zero roots | re-derived in full in writing · E5 |
| L 96–104 | Energy of smoothed square root | Cauchy along voltage intervals, constant current across levels | re-derived in full in writing · E5 |
| L 52–57, 104, R 120 | Lemma 2 and reversed variant | Hardy with both zero sets, bounded regularization cost and flux | re-derived in full in writing · E3, E5 |
| R 114–118 | Long dual edge implies more than doubling | Primal cut at adjacent tree edge, detached side in enlarged past | re-derived in full in writing · E6, S1–S2 |
| R 118–120 | Second moment of Z | Simultaneous addition of outer roots, reversed variance | re-derived in full in writing · I6, E5–E6 |
| R 122–127 | Choice of extreme squares and forced circle | Width r, outboard margins and transversal path intersection | re-derived in full in writing · E6 |
| R 129 | Maximal displacement estimate | Lawler–Limic 2010 Prop. 2.1.2 (2.7), symmetric bounded increments | cited result with hypotheses checked · E6 |
| R 127–129 | Uniform probability in tubes | Fixed covariance CLT on compact displacement set, small fixed step scale | re-derived in full in writing · E6 |
| R 131–136 | Reversal and first entrance lower bound | Exit probabilities, Green symmetry, conditional lifetime | re-derived in full in writing · E6 |
| R 138 | Excursion survives erasure | Separated strips, only high crossing of intermediate strip, Wilson | re-derived in full in writing · E6 |
| R 108–112, 138 | Uniform doubling probability | First and second moments, conditional Cauchy | re-derived in full in writing · E5–E6 |
| R 101–112, D 34 | Theorem 3 and sharpness for comparison sets | Geometric residence in each dyadic class, Markov at a large multiple | re-derived in full in writing · E6 |

### From a single step to the full avalanche

| Source and lines | Step | Dependencies | Method and evidence |
|---|---|---|---|
| D 73–77 | Law at a comparison step | R Lemma 2 for deterministic connected H and set history only | re-derived in full in writing · B2–B4 |
| D 79, R 70 | Translated faces and size | Overlapping incident squares, corresponding extreme faces | re-derived in full in writing · S1 |
| D 90, R 70 | Merged face precisely P | Delete incident edges, no other interior faces affected | re-derived in full in writing · S1 |
| D 90 | Uniform split dual forest | Complementary tree, unmerging and unused root edges, intact through 64s | re-derived in full in writing · I1, S1 |
| D 92, R 72 | A perpendicular path edge touches P | Two incident path edges and a missing edge | re-derived in full in writing · S2 |
| D 92 | Entire dual cut lies on tested branches | Unique complementary cycle including loop case | re-derived in full in writing · S2 |
| D 94 | Every relevant inner boundary site is close | Adjacent corner switch or old neighbor, witness inside truncation | re-derived in full in writing · S2 |
| D 94, R 72–74 | Large jump forces dual excursion | Outward primal path to q crosses the cut remotely | re-derived in full in writing · S2 |
| D 92–94 | Independent finite cut and boundary test | 118 trees on connected exteriors, 6,426 faces and 22 large jumps | checked by my own computation · S7 |
| D 96 | Conditional exterior edge law | Contract present and delete absent dual edges beyond tested circuit | re-derived in full in writing · S3 |
| D 96 | Conditional inverse-log bound | I Corollary 2 exit version uses only intact radius 4s | re-derived in full in writing · I6, S3 |
| D 96 | Large-ratio primal event | Two disjoint visible crossings well outside radius 6s | re-derived in full in writing · S3 |
| D 83–84, 96 | Product estimate (4) | B5 before extra conditioning, tower property and bounded ratios | re-derived in full in writing · S3 |
| D 98–103 | Admissibility of random correction | Truncated witness and boundary values on small jumps | re-derived in full in writing · S2, S4 |
| D 103–106 | Rational cutoff difference | Two Lipschitz distances, smaller numerator, radial cutoff and clipping | re-derived in full in writing · S4 |
| D 107 | Support forces a target hit | Distance bound including one edge of slack, exclude P | re-derived in full in writing · S4 |
| D 107–111 | Expected squared difference | I Corollary 2 specified-square version, bounded distances by constants | re-derived in full in writing · I6, S4 |
| D 112–115 | Cutoff identity with no flux term | I4, harmonic g and zero product at the terminals | re-derived in full in writing · S4 |
| D 116 | Expected energy sum | Average endpoint squares, degree four, split at square root of s | re-derived in full in writing · E4, S4 |
| D 85–87, 116 | Resistance drop (5) | Admissibility only needed on small jumps, nonnegative energy | re-derived in full in writing · E4, S4 |
| D 80–88 | Lemma 3 | Conditional large and small estimates, uniform constants | re-derived in full in writing · S1–S4 |
| D 121–125 | Monotone clipped process and logarithmic upper increment | E1 and terminal value at stop | re-derived in full in writing · S5 |
| D 125 | Control by actual resistance drop even across stop | M at least 100 times new scale on small jumps | re-derived in full in writing · S5 |
| D 127–131 | Small-step exponential increment | Bounded increment and (5) | re-derived in full in writing · S5 |
| D 131 | Large-step exponential increment | Integrate (4) for κθ below α and retain excursion if threshold exceeds R | re-derived in full in writing · S5 |
| D 127–131 | One-step moment bound | Initial scale at least square root of R, absorption | re-derived in full in writing · S5 |
| D 133 | First-step exception | R 80 with H and threshold R to power 2/3 minus one | re-derived in full in writing · B5, S5 |
| D 133–137 | Iterated exponential estimate | Initial gap, tower property and choice of small c | re-derived in full in writing · S5 |
| D 137 | Finite-volume last-wave power bound | Inclusion in nested sets, cap reached by a stop | re-derived in full in writing · B2–B4, S5 |
| D 139, R 93 | Mean waves in comparison box | Uniform addition, Poisson problem, grounded-rim Green estimate | re-derived in full in writing · B1, E1, S6 |
| D 139 | Finite probability for full radius | Markov for excess waves and terminal-list bound | re-derived in full in writing · S6 |
| D 139, R 93 | Local test before finiteness | Stabilize strict interior and test received chips on rim | re-derived in full in writing · B1, S6 |
| D 139 | Infinite radius tail and finiteness | O Lemma 4 with m=N and k=R, vanishing tails | re-derived in full in writing · B7, S6 |
| D 139, L 150 | Full topplings and distinct sites | Quadratic barrier and strict threshold below R for confinement | re-derived in full in writing · S6 |
| D 139, R 95 | Last list in infinite volume | Fixed confinement cylinder, wired limit then increasing radius | re-derived in full in writing · S6 |
| D 139 | Real R and bounded scales | Floor R and decrease c, finite-box condition preserved | re-derived in full in writing · S6 |
| D 25–32 | Theorem 1 | Combine estimates with common smaller exponent and larger constant | re-derived in full in writing · S5–S6 |

All 139 steps are accounted for. The named proofs have the same hashes at closing.


## Source records

Times are source modification times in UTC. Line references use the recorded copies.

| Path | Modified | SHA-256 |
|---|---|---|
| `interface.tex` | 2026-12-21T11:15:47Z | `26fcbfb0a57a39d88a6ba34c8d4af345225809d6ec956f184a4090359e32c209` |
| `resistance.tex` | 2026-12-21T11:19:43Z | `439356af4fbe93d828e9765def75bba501b7dda0a98c3eaab1ab3dfab1452e9b` |
| `reverse.tex` | 2026-12-20T15:32:50Z | `a35066d7062d954e0437c8ef84d327ad90badc21a125b7681548be03f1b8b8cd` |
| `logarithmic.tex` | 2026-12-20T15:30:00Z | `b20133c5a8a681593b85cffb1a46ffd755099d0122f712f7b912451dcfeff7d3` |
| `overlap.tex` | 2026-12-20T15:31:16Z | `eb590bf59faddbcdee9efa49262e7aeccf551ca36f99bfc7f4c6077bcfa0c2c0` |

[The other rows, for files that are not in this repository, are omitted.]
