# planar-avalanches: check of the whole proof and referee report

This check was written by an AI model. No person has checked the proof. The text [planar-avalanches.tex](planar-avalanches.tex), SHA-256 `cad01aadb69b03c652305d1e78c951ed090fb8cfde31daf8cc3def8716ee2094`, was put together by script from five texts. The merged text as a whole was compared with its sources and was not checked again.

| In this text | Checked source, SHA-256 | The same source as published before, SHA-256 | Add to a line number of the checked source |
|---|---|---|---|
| Part I | `0d05138c50735aa787f2e4a3497402987cc60ced846343df45e98f0104a5835f` | `9c680b6cb7af1172cab2425d6d8621736c668c0b6952ac0091db4c6ce4913dd2` | 32 |
| Part II | `e27d7d6785aed1f5ba0fbe5c037e06ac880735b8c3f2d6cab80b9bc70eaab11b` | `c0a8887f530060885783c7405c42761378e1e82e89c106b1cd0b5b123f525e93` | 179 |
| Part III | `e266691c1175b729417eb31cfdd2bebac084b7a8076bd1ea807e70ebe00750b0` | `d4054f042fe0a67fe5e3a1d23e984e92f8fbcbbba9b4ac2a7f08d009d111a44a` | 315 |
| Part IV | `26fcbfb0a57a39d88a6ba34c8d4af345225809d6ec956f184a4090359e32c209` | `18ad04b8e06fa6a9ac85707ca3342f7e8114fc5d03b209be6850707f45e705b8` | 439 |
| Part V | `439356af4fbe93d828e9765def75bba501b7dda0a98c3eaab1ab3dfab1452e9b` | `f0642a29bf88640716b43ef41655cef23c04a6a8d32a01b1d9cf4f3a8097cbd5` | 503 |

For each of the five, the referee report lists the checksum in the second column for the source that it read.

The published sources differed from the checked ones only by three comment lines at the top, the label on every page, the notice on page 1, the section "Provenance of this text" and the document data.

What differs from the sources in this text: the five are one text with one preamble, title page, notice, bibliography and section on provenance; each stands under a part heading; references between them point to sections and statements of this text, with section labels added for this; the manuscript of Bou-Rabee of 8 October 2026 is cited in its posted version, arXiv:2610.13940v2, with statement numbers matched by content (in Part I the reduction is given "in the following form", and in Part IV the color comparison on finite plane graphs is referred to the argument recalled in Part I). No statement was changed. Each part uses only parts before it, so there is no circle.

Below are the checks of the five sources as they were published, words and objections unchanged, except that names of the five source files are part numbers. As already in those files, names of files that are not in this repository are plain words, and quotations of sources that are not posted and sentences about the logs of the run are omitted and marked or dropped. No objection and no limit was removed. Parts I to V, in Roman numerals, are parts of the text; Part 1 and Part 2 are, as before, the own check and the referee report. The reports also mention early.tex, which is a separate text in this folder. Line numbers refer to the checked sources.

## Notes that stood at the head of the five check files

About Part I of this text. A later version of Part I exists (SHA-256 beginning `b20133c5a8a6`) and is not included: the file here is the version that the referee read. Part 1 is the check of the writing agent as it stands after that later revision; where it speaks of a revision, of indicated citations or of a rebuild, it means the later version.

About Part II of this text. A later version of Part II exists (SHA-256 beginning `eb590bf59fad`) and is not included: the file here is the version that the referee read. Part 1 is the check of the writing agent as it stands after that later revision; where it speaks of a revision, of indicated citations or of a rebuild, it means the later version.

About Part III of this text. A later version of Part III exists (SHA-256 beginning `a35066d7062d`) and is not included: the file here is the version that the referee read. Part 1 is the check of the writing agent as it stands after that later revision; where it speaks of a revision, of indicated citations or of a rebuild, it means the later version.

About Part III of this text. The later referee report on Parts IV and V, below, says that in Lemma 2 of the later version the citation of Járai, Corollary 4.4, does not state what is used, and should be replaced by Theorem 2.11(i) and §2.3. The file here cites Theorem 2.11 and Corollary 4.4 together at that place.

About Part IV of this text. Part 2 says that the abstract is to be read with the intactness conditions of the theorem, and gives an example for which the unrestricted reading is false. The text is left as it was checked.

About Part IV of this text. For Part III, Part I and Part II the referee of Part 2 read later versions than the files in this repository (their checksums are in its last table); its line numbers for them (R, L and O) refer to those versions.

About Part V of this text. For Part III, Part I and Part II the referee of Part 2 read later versions than the files in this repository (their checksums are in its last table); its line numbers for them (R, L and O) refer to those versions.

About Part V of this text. Part 2 asks for two repairs of citations in texts that this one uses. The first is in Lemma 2 of Part III: Part III here cites Járai, Theorem 2.11 and Corollary 4.4 together at that place, so the remark applies to the second of these. The second is in Lemma 4 of the later Part II; Part II here does not contain that citation.

## Part 1 of each check: the check of the writing agent

### Part I of this text

I checked the revised four-page build on 2026-12-20 UTC. Theorem 1 treats radius and total topplings. The improvement is a shorter proof. I have no estimate comparing the two positive logarithmic exponents.

## 1. From a single walk to the variance

* The roots are identified only to sample edges. Restoring labeled endpoints produces a forest with one root per tree. Direct root-to-root edges still contribute deterministically to the contact total and the current. They drop out of the covariance sum.
* Multiply the conditional bound for z by the success indicator at y before subtracting p(y)p(z). The term p(z) cancels. The excess is at most the expectation of the success indicator times the chance the second walk hits the trace before either root. This includes the time-zero hit when z is on the loop erasure, in particular z=y. Enlarging the loop erasure to the whole trace is valid for this upper bound.
* Each piece starts at a stopping time before the first root. Its square contains no root. The exit point is excluded and is either a new start or a root. The constant trial energy bound holds even at d=1, for a singleton square. Dropping P in the second-walk stopping rule increases the hit probability. The weights b(z) count every edge required by the current identity after enlarging the start set.
* At a start x the conditional probability of eventual success is p(x). The expected unconditioned duration is at least (floor(d/4)+1)² by optional stopping for Euclidean squared distance minus elapsed time. Exit times have finite mean by the geometric bound obtained from blocks of sufficiently many rightward steps. Harnack applies to the open unit square rescaled by d with the compact square of radius 1/4. For bounded d the four-neighbor equation suffices. The expected integral of p divided by distance squared in this piece is thus at least a constant times p(x). This argument does not require a geometric tail for the number of pieces or Harnack on a conditioned walk.
* The transition matrix killed on the roots is symmetric and the Green function counts time zero. The b-weighted sum after reversing is four times the probability of exiting into A by counting the final step. This includes any component seeing only one root color. This checks (2).

## 2. Hardy and energy bounds

* An infinite connected root set meets every square shell about any point of that set. From any point of P, some other point of P is at distance at least L/8. This covers the needed shells since d ≤ 2L+1 and L ≥ 8. On shell j the sum of |f| is bounded by 8j times the sum of g there. Summing to k=floor(d/32) and dividing by (2k+1)² bounds the average by C d times the centered maximal function at x. At k=0 the average is zero.
* The small square is inside the dyadic square and the area ratio is bounded even for k=0. At most (2t+1)³ ordered pairs use a given edge of the coordinate paths in a square of radius t. Divide by the fourth power of its side for the deviation bound. Changes between successive averages cost O(radius) times the maximal function. These radii sum to O(d). The maximal estimate follows by the disjoint covering on the truncated function, since discarding the small values loses at most half the level. The supports are finite at each positive level. Integrating gives the sum of squares. Bounded degree bounds the sum of g² by a constant times the edge energy.
* The regularized function vanishes at both root values and is absolutely continuous in voltage, including across 1/2. Its squared derivative is 1/(4(min(t,1-t)+epsilon)) almost everywhere. Integrating the Cauchy--Schwarz bound on each edge counts one voltage drop for each level traversed. Every nonexceptional level sees total current M by summing divergence. The integral is logarithmic and the additive error in (2) is at most 2|D|epsilon since d ≥ 1. This checks Lemma 2.

## 3. Independent trials

* In the monotone coupling the larger root set has fewer edges. A component originally colored zero can only split into zero components when zero roots are added. Removing one roots has the required sign by reversing the analogous statement. The comparison works after jointly retaining the proposed one segments and adding all zero walls.
* Diameter at least 2L and 0 in K force K to reach radius L. The path portion stays in the buffer by the last-visit convention even if the original path backtracks. The lower current bound uses disjoint circuits. The inner loss is bounded by the current between radii h and 2h and the outer by that between floor(L/2) and L. These comparisons require only the maximum principle and linear ramp test energies.
* M ≥ c log h absorbs the variance into O(M²). The retained count has mean at least M/2, so Cauchy--Schwarz gives positive probability of at least M/4. The open annuli have at least one separating root circuit and distinct one endpoints across trials. Thus even contacts from K on the common circuit are counted only once. The comparison fields in different annuli are independent by separate Wilson walks. No independence of the original field is used. The last half of the trials and L_* ≥ 1 on failure give a strictly positive inverse-log exponent.

## 4. Application to the avalanche and audit of the quoted reduction

* After a wave all fired nonsource vertices have height strictly below their internal degree. The others can burn while these are held since the original restriction is allowed and each such height has gained precisely the number of wave neighbors. Thus the time convention W(Uh) is correct.
* A maximal source height three gives a recurrent extension precisely at the omission states. The fired source receives one grain from each fired neighbor, so the first subsequent omission ends the avalanche. Invertibility of U gives disjoint segments just after a start through the next start. Only this injection is needed. If there is any wave containing all marks, take the last such wave for the event split.
* For a given residual set the two restricted heights are stable at their induced degrees. The first burn subtracts the neighbors held, the second has no such neighbors. Conversely the two fields reconstruct the punctured state. In the subsequent held burn on C only vertices of full degree are used. The inclusion implies that a missing mark was unburnt. The tree law for a held burn follows by the same factorization with sink edges retained at held vertices. The boundary test uses that 0 is a mark. This argument is conditional only on C, before selecting any losing transition.
* Joining at a span vertex makes that vertex the ancestor and its entire inside component the past. Joining elsewhere gives a smaller past. Thus the eligible edge count in each completed tree is the same for all joins of the pair. One outgoing edge recovers the pair, including edge labels. A sink ancestor contributes zero.
* Fix marks before taking the wired limit. Finite sides of cuts eventually agree in a local coupling by one-endedness. Their internal trees and cut edges are finite data. Apply this also to the countably many single added marks to get local convergence of the ray. Finite completions of the span and ray are exactly forests with one root per prescribed vertex. For a fixed limiting span its neighbors need only finitely many Wilson queries, each stopped at latest upon hitting the origin. Testing the conditional formula against cylinder functions and using bounded convergence gives the conditional law, avoiding a positive-probability assumption for a given infinite ray.
* For an omitted mark the injected edge lies on the source-to-sink path. The union over both endpoints and four outgoing directions is taken before applying the unconditional dual path bound. The cut dual surrounds the finite side. There are r+3 candidate edges, giving O(m^{-1/6}) at the chosen r. The wired confinement test uses only the adjacent layer and is valid before almost sure stabilization is known. The sign of the maximum principle is Δ(u−w) ≥ 0, and w is nonnegative on the outer neighbors. The deterministic fourth power transfers the rate to total topplings.

## 5. Sources and finite checks

I checked the statement numbers in the supplied versions of Bou-Rabee, Járai, Lyons and Peres, Lawler and Limic, Lyons (2003), and Barlow and Masson. The Harnack theorem is 6.3.9 of Lawler and Limic and the adjacent-path bound is Lemma 2.6 of arXiv:0912.4765v1. The avalanche reduction and conditional forest statement are Proposition 2.1 and Lemma 2.3 of the October 8 manuscript. Its electrical second moment and repeated exploration are not inputs.

A script that is not in this repository checks the post-wave identity, state partition, tree pair counts, held burn inclusion, and weighted join on a wired 3 by 3 square. It found 100352 ordinary states, 37632 punctured states and 744 weighted joins for the six marks tested. Four enumerated forest laws check current normalization and the killed Green identity. These are checks of conventions only. In the revision I cite the counting reduction, conditional law and monotone coupling directly. I checked the quoted statements in the source of that manuscript at labels sp:reciprocal-reduction, rd:conditional-law and fo:color-monotonicity. The audit above still covers their use. For the cited Hardy–Littlewood inequality, each lattice value of the one-dimensional centered maximal function is at most three times its continuous analogue on the entire corresponding unit cell. Iterating the L² estimate along rows and columns gives the square estimate. The direct covering verification in Section 2 is an independent check. The two-pass build produced four pages without unresolved references or overflow warnings. I inspected the extracted text.

### Part II of this text

Checked from the definitions on December 20, 2026. The finite identities, coupling estimate and equivalence are proved. The inequality M(r) ≤ C r^(−a) remains unproved. This is a reduction, not a completed proof of the power tail.

## 1. Divisors, both choices of sign, and normalizations

* The toppling matrix including the sink is L with positive diagonal. Changing by L times an integer vector preserves total degree. For nonnegative representatives off q the test on every A is exactly the burning criterion in the complementary heights. It forces ξ(v) ≤ d(v)−1 by the singleton test. The Dirichlet solution exists by positive definiteness of the reduced matrix, is rational by elimination and nonnegative by the maximum principle. Clearing denominators gives a legal change of representative, including at q where there is no constraint. Subtracting L times the indicator of a violating set leaves all sites off q nonnegative, with the torsion pairing decreasing by at least one. These operations prove existence.
* If ξ−Lu is also nonnegative off q, normalize u(q)=0. On the set attaining any positive maximum the inequality ξ ≥ Lu ≥ outgoing degree contradicts reducedness of ξ. Thus u≤0, giving Lu(q)≥0, the asserted maximal coordinate and uniqueness by applying the same argument backwards between two reduced representatives. In particular there are exactly τ choices for each value of j, by the sandpile tree count. The sums are not uniform probabilities over an infinite group. They are counting sums with factor 1/τ, supported on finitely many levels.
* For x≠q the output deficits are ξ−δ_x+Lu where u is the avalanche odometer. The q-coordinate is j minus the loss. For x=q the prescribed unit loss gives exactly the same identity. Inverting the permutation reverses the sign and evaluates the loss at the predecessor of the given field. Thus the intervals for j have respectively Q and I elements including the correct endpoint, with empty intervals for zero. Any pair of these intervals of like sign intersects in the smaller length. With one label equal to q their lengths give exactly the event of a positive loss. This proves Theorem 1 including the diagonal. Simultaneous losses here are evaluated by starting afresh at each source.
* In Proposition 2 use the edge H to D with D−q=H noneffective. Every root q has τ such edges. For F=D+jq the loss of β after adding q counts sources with Q=j+1. Squaring and adding the telescoping term leaves 2β(F)(β(F)−β(F+q)). The weighted drop is exactly the sum over v in B(F) of ν(v)γ(F−v), since the same q makes F−v+q effective. Reversing gives the corresponding calculation with γ and the inverse losses. The last assertion is obtained by expansion. All averages over q use precisely the same law as the source weights. Nonuniform weights were tested in a program that is not in this repository, including non-simple graphs. A preliminary asymmetric guess in the scratch notes was false. The existence of that counterexample motivated a separate check of the factors in Proposition 2.

## 2. Coupling for multiple squares

* Conditional on all edges except the specified lattice edges, contract the present exterior forest. Its vertices meet the squares if the conditioning has positive probability. For multiple squares the remaining graph may have identifications across squares. Potentials on it give a subspace of the direct sum of free potential-gradient spaces, with no needed independence assumption about the actual trees. For a single square use the wired subspace also. Each projection law follows from the incidence matrix and Cauchy–Binet. The extreme diagonals are the one-edge probabilities. For ordered coupling the failure of equality on selected edges is bounded by the sum of the inclusion probability differences. Use the single-square order to bound each difference in the multi-square comparison. Strassen's theorem and projection domination are as in Lyons–Peres Theorem 10.4 and Lyons Theorem 6.2.
* The difference of the nested projections is the projection onto gradients of harmonic functions. The diagonal is a squared norm of edge evaluation there. For a harmonic function of energy at most one, g is the first coordinate difference in any of the two orientations, with its square sum at most one. Interior harmonicity holds two layers in. At a maximum of distance times absolute g, on the half-distance ball the supremum of absolute g is at most twice its central value. Lawler–Limic Theorem 6.3.8(a), checked in a text copy that is not in this repository, bounds each step on a smaller ball by this supremum times a constant divided by the distance. Summing along a coordinate route of a small constant times the distance costs at most half the central value. Summing g² over this smaller ball bounds the maximum of distance times absolute g by an absolute constant. Thus each central edge costs O(m^(−2)). Degenerate small sizes can use total variation at most one.
* The two large finite trees being compared can both be coupled to the same infinite-tree restrictions using the probability bound for equality of the inner edges. The comparison to independent infinite trees costs O(n l²/m²) by triangle inequality through the independent free trees. For each held square, a long past gives disjoint arms in annuli outside the held vertices since the path from the past to the held vertex meets its outgoing ray only there. ABNW (5.3) and Corollary 6.3 give a fixed large ratio at which the free round annulus has two disjoint crossings with probability at most one half for sufficiently fine meshes. We can rescale one fixed annulus by each large inner radius. Round subannuli sit in square windows with bounded factor losses. The comparison to independent free trees on separated annuli is the same projection argument, valid first in a finite volume. Union over n squares costs a factor n. For l of order √(km) both resulting errors are of the claimed form. If the scale ratio is bounded, a larger constant suffices.
* For the infinite tree the finite past is attached by a single outgoing edge. Agreement on the inner window containing the past and its one-edge collar identifies this same component towards the sink in the finite trees. The held-burn factorization is exact. The burnt complement loses the heights contributed by the unburnt vertices, and the interior retains its heights while deleting exterior edges at unheld sites only. Stability at such sites follows from failure of the first burn. The count from gluing the two trees preserves all exterior edge labels and exactly characterizes the union of pasts. Conversely that union is forced in any glued tree because every outgoing edge from the interior leads out through a held vertex. The remaining exterior edges in the graph need not be in the tree. Conditional on a small union, each of its well-separated pieces samples from the same law in either experiment, since only a shared sink connects the pieces. This permits coupling heights even though we did not assume any pointwise equality under the standard burning bijection. The weak limits and one end are covered by Járai Theorems 6.1, 6.3 and 6.4. The joint statement concerns disjoint copies of the large windows.

## 3. Transfer to the infinite problem

* The torus ratio is the determinant with two vertices deleted divided by the determinant with one deleted, by identifying the sinks. It is the diagonal of the inverse reduced Laplacian and the effective resistance. The sum of the squared differences of mode values divided by eigenvalues is bounded by a constant times the sum of 1/|j|² over nonzero frequencies up to N, hence by O(log N). The bound is uniform in the two vertices.
* In the pulse permutation no vertex fires twice by the first-repeat argument. Given the post-pulse field, unburnt heights below their internal degrees prevent the first entry into the wave, and outside the wave the extra heights exactly compensate for holding it. The two-root law gives precisely one tree on each side in the count. The full avalanche determines a segment between the successive fields where a neighbor is missed. Each ordinary input with a nonempty avalanche has height d(x)−1 and corresponds to one such start by the extra-root burning test. Even if there were unused cycles this proves the upper bound. The determinant ratio accounts for changing the normalization from all ordinary inputs to punctured states. The argument is the finite wave count of Bou-Rabee, Section 3.
* With side N=2r^4 the event of reaching beyond radius r² from x is inside a lattice window of radius ⌊N/8⌋, requiring only one extra layer. The finite stabilization there and the outside stability test decide it without finiteness assumptions. The coupling has power error. A wave reaching that far but missing zero has two disjoint crossings by components from within distance r to beyond r²/2 of x. The two-root tree after identification has untouched annular lattice geometry there. Projection domination on disjoint annuli gives power decay, and O(log N) from the tree count is absorbed by reducing the exponent. This treats all waves without assuming that any two are independent.
* On a toppled zero the prefix of legal firings before its first toppling sent a chip to zero. That prefix is still legal if zero is an extra sink. Restriction of a recurrent field is recurrent with the extra sink by the forbidden set criterion, and there are at most four preimages. Thus we pay at most four times a second O(log N) factor. Averaging the K bound over A_r uses Cauchy–Schwarz on the indicators for s and their average over A_r. Their squared norms are 1 and M(r) in the normalized counting measure. This yields (2).
* Conversely M(r) averages K(v,w). Sites v in the prescribed annulus are at least r/2 from the identification in the original torus, hence the local window of radius ⌊√r⌋ is intact for large r. The exceptional pairs have fraction O(1/r). Otherwise any avalanche reaching the sink w exits the radius r^(1/4) window at v, so (3) follows from the same coupling. Bounded r can be covered by constants. Monotonicity handles non-square radii. Connectivity gives the distinct site equivalence, with an empty avalanche treated separately.
* The initial five-page PDF compiled without overflow warnings. Equivalence does not supply a power estimate on either side. Computations supplement the checks and do not enter the argument.

## Reference audit, 20 December 2026

I checked Baker–Norine Proposition 3.1 in graphs_long2.tex, the stationary flux corollary in charged_overlap_sink_flux.tex, the single-edge energy estimate in uniform-recurrent.tex (source label eq:bessel), and the conditioning note uniform-recurrent-height-tail.md. Their paths are in a file that is not in this repository. Baker–Norine supply the standard representative theorem. The third-sink minimum, the moment identity and the rates need their additional arguments. Bou-Rabee's Lemmas 3.2–3.4 use only the pulse, a neighbor omission and burning here, with the source degree substituted as stated. The independent verifications above cover these steps. The argument and result above remain valid with the indicated citations. I reran the two-pass PDF build.

### Part III of this text

Checked 2026-12-20 06:18 UTC, including the four-page compiled text. The theorem is for the union of the existing final waves. It does not control earlier waves of a very long avalanche.

1. In a finite avalanche the post-wave height at a fired vertex other than zero is at most its number of fired neighbors minus one. Each vertex outside the wave has gained the incident wave edges. On the untoppled vertices prior recurrence with two roots supplies a burn from the complementary set. The new heights therefore let this burn run while all wave vertices are held. This checks the post-wave recovery rule, including a possible unstable height at zero. Undoing waves confined to a set only changes heights in its one-step enlargement. Holding that enlargement when burning the final field is an upper bound on the next recovered wave.
2. Final fields have the unconditional uniform law. The conditional outer graph after holding D has exactly the original thresholds, since the reduction in height equals the reduction in degree. No dependence on inner heights is required for the next hold. A tree whose paths through D give the specified unburnt set has exactly the allowed exits at D, and the outer tree remains uniform. Conversely gluing the two trees forces these pasts. Thus conditioning through all enlargements works, even though the held sets increase. The construction uses the outer conditional graph at every step. Connected initial sets give connected enlargements. With a program that is not in this repository I enumerated all 192 and 100352 ordinary recurrent fields on the wired two- and three-sided small squares, respectively, starting with just the source held. The complete trajectory frequencies agreed with distances computed independently on all oriented trees, and the successive inverse pulse sets satisfied containment. The computations are checks only.
3. The reciprocal estimate uses the proof of Lemma 3 in Part I and no avalanche theorem from that note. Each Wilson query starts at the endpoint outside P. Its conditioning on the specified root color supplies a simple wire. All the comparison annuli lie short of the outer roots, with P reaching their outer walls. Removing unused wire pieces, adding walls and keeping the other outer roots beyond the walls can only decrease the relevant color by the comparison in that lemma. The expected contact upper bound is the energy of a ramp, at most a constant times r/s. Summing the reciprocal over the contacts counts the event once, including the case of a single contact.
4. The induced exterior is connected, as is the removed set. The planar dual in the bulk merges precisely the faces incident to removed vertices. They form one connected set and include translated copies of zero and a point of radius r with a common translation. A primal path visiting a neighbor of the hole has two distinct edges there, at least one perpendicular to the missing edge. Removing that tree edge separates the far vertex and the sink. The cut is contained in the complementary dual tree plus one edge and is even, hence equals its cycle. An outward path to the sink crosses the cut far from the hole, excluding a dual loop and ensuring a long dual connection. Rooted inclusion after adding all exterior dual roots forces the relevant neighbor to attach to the outer roots. The integer collar and N at least ten times R keep the dual annulus intact. For much larger overshoots the original primal path has two disjoint crossings in the untouched exterior. The same two-arm argument applies at the initial held square, with no hole.
5. The cap makes all estimates unnecessary after reaching R. In the integration range the floor in s is absorbed in an absolute factor and log s is at least a third of log R. Below that range bound the probability by one. The integrated bounded part costs at most C times L to power minus b times 1+log L. The unbounded part has a uniform moment by (3) integrated only up to the cap. Hölder gives the stated power minus eta, with eta strictly bigger than delta. Multiplying conditional moment bounds for at most L to power 1+delta steps costs exp of a quantity sublinear in L. This preserves a power bound from the starting square of radius of order square root of R.
6. For the logarithmic conclusion use the mean number of waves only in a polynomial-size box. The local comparison, Lemma 4 of Part II, applies to the one-extra-layer test even before infinite-volume finiteness. The quadratic bound on confined topplings is in Section 3 of Part I. Finally restrict to a fixed finite avalanche radius before passing the terminal-wave event to the infinite measure. Thus there is no use of weak convergence for a nonlocal event without truncation.

The comparison with Bhupatiraju, Hanson and Járai is to the supplied arXiv:1602.06475v2 Theorems 1.7 and 1.8. Our claim does not require a conditional estimate given that a specified wave exists. No claim of improvement of the logarithmic exponent over Bou-Rabee is made.

## Additional review of Theorem 3 at 06:22 UTC

The paper now includes a fifth page and an obstruction for the increasing sets. I checked the changed text through the references. For any edge of the merged face counted in Z, the corresponding primal tree edge has a neighbor of the hole as one endpoint and has a cut extending past radius 3r. Whether the neighbor is child or parent, the entire detached subtree lies in its past. Adding exterior dual roots bounds all the indicators at once. I checked the change in which root set contributes edge weights to the variance proof. All Green visits are still in a bounded domain, the cost of each piece can be estimated in a large reflecting box, and the zero set for Hardy contains both root sets, each having sufficient diameter. For the lower bound on the first moment, the Green identity uses ordinary walks and edge multiplicities. The two parts close to the hole are disjoint in first coordinate, including the last site up to one step. The part crossing the gap is forced above 4r and cannot be erased entirely. The tube estimate has fixed relative widths, uniformly bounded length in rescaled units and hence positive probability. This gives a uniform lower bound on the sum of single connection probabilities. Conditional Cauchy--Schwarz and the geometric bound on the waiting time in each dyadic range use no independence. The result concerns the comparison process alone. This does not contradict the upper estimate for a superlogarithmic number of comparison steps or imply an avalanche lower bound.

## Reference audit, 20 December 2026

I checked the single-source closure, conditional freshness and adaptive uniform-tree bijection in adaptive_frozen_hull_markov.tex, lines 33–171, and its inverse prefix application in Section 4. Earlier layers may meet a later past, but the exterior is induced and all of its parents stay in it. This permits skipping previously unburnt sites. A whole batch of additional sites is decided before it is queried. The earlier result provides the coupling for this particular growing strategy, which is sufficient. No joint identification for all possible strategies is used. The rate of growth estimate still requires the contact analysis. The argument and result above remain valid with the indicated citations. I reran the two-pass PDF build.

### Part IV of this text

Checked December 21, 2026. The estimate bounds a probability in a uniform forest with two sets of roots. No claim of power decay is made.

* Inspected Bou-Rabee's color comparison. With every root a separate component, removal of zero roots or addition of one roots increases the one color. Retaining only the tested zero roots therefore upper bounds the expected contact count. Wilson gives the voltage, and summing over incident edges gives the current. In uses of a ramp, its gradient has size at most a constant divided by its radius on order radius squared edges.
* The trees on the two root sets plus the fixed edge form a single fixed tree. A spanning tree extending it cannot have an extra path joining any roots. Deleting just the fixed tree edges gives the required uniform forest by bijectivity. The dual of the cut at the joining edge is the corresponding simple fundamental cycle, including the possibility of an empty complementary path. Every primal edge contacted at the target appears on the complementary path and every edge there touching the target is a contact.
* Verified the stopped event in both directions. The prefix is a simple path starting at the prescribed face. Deleting the crossed primal edges forces inclusion in the dual tree. Requiring the far end of its last crossed edge to have color one then forces that last edge onto the actual complementary path. Uniqueness from the starting face forces the order and the entire prefix. This conditioning uses no extra information on the other contacts. In particular a forest in the deleted graph satisfying this one color test has exactly the desired conditional weight. The fixed tree survives. A prefix of positive probability leaves a connected graph by the existence of an extending tree.
* The path conditioned to reach the second roots can be run first by Wilson. After exposing it the other vertices have the usual root law. The cycle through the contact and fixed edge is simple since only its endpoints join the path to the old root trees. The dual prefix before its last step cannot cross this cycle. On the other side the mod-two sum of unit face boundaries within the square has even degrees and contains the contact, which lies strictly inside for every tested radius. An alternate path in the sum cannot change root sets off the circuit since all off-circuit edges besides the contact lie on root paths. Every used edge of the sum except the contact survives, including the edges running along the circuit. This argument permits repeated returns of a root path to the circuit.
* Checked the cutoff identity by expanding on one edge. The term with the positive Laplacian vanishes off the zero roots, since the complementary voltage is zero at the one roots and harmonic elsewhere. It gives local surviving contact probabilities even for the newly exposed path. The sign of the cutoff error is positive and its sum is bounded. Different circuits use disjoint edges. Conditional averaging preserves the lower bound and the original first contact covers small radii.
* To introduce the joining edge, the detour on the radius-six-times circuit works whenever the original path comes into the excluded square, since the endpoints lie farther away. Enlarging the second root set preserves the direction of comparison. For the tree corollary the subforest coupling forces a neighbor's new root to be in the target when its old path went through the target. In the circuit case the law for the tested vertices does not use any exterior edges. For a single square, the intersection within three times the distance uses a bounded number of patches. At all other centers the added joining path stays inside the distance ball. The voltage ramp used there is inside the intact patch since the center radius is at most 16r and twice the distance at most 34r. In the last application to a thin annulus the minimum patch radius is comparable to the thickness and the dyadic covering counts sum to order radius divided by thickness.
* Ran a program that is not in this repository. For a 4 by 4 grid with roots on two incident sides it enumerates 6,728 rooted forests. For both path directions it checked exact equality of the stopped event with the avoidance and color event in all 26 nonempty prefix groups. On 100 larger samples (side 63) it checked all 720 surviving circuit connections at 48 oriented stops. These are finite checks of the conditioning and geometry only.

### Part V of this text

Checked December 21, 2026. The proof gives exponent one on the logarithm for the full avalanche. Its power estimate concerns a prescribed terminal segment of the waves, and does not give a power upper tail for the full avalanche.

1. I checked the input comparison in Lemma 2 of Part III. Burning in the final recurrent field while holding the source recovers the last wave if present. Undoing any number of waves contained in one set changes heights only on that set and its neighbors. The adaptive burning construction realizes the upper sets by successive pasts of one tree, and gives the exterior tree with free boundary at the hole conditional on the observed sets. This uses the uniform law of the final field, not a law conditioned on the avalanche being nonempty. The small-box path and height check in a program that is not in this repository covers this input.
2. The Dirichlet matrix on the square uses the positive Laplacian. Its inverse is one quarter of the walk Green matrix, so the logarithmic coefficient is \(1/(2\pi)\). Ground the exterior for the inverse and subtract the resulting voltage from the resistance. The equilibrium charges sum to one and are nonnegative. The minimum formula follows by expanding the positive quadratic form about these charges. The trial probability has mass at most \(2/s\) per projection index. Summing \(\log(s/(1+j))\) over indices with displacement \(j\) costs \(O(s)\), including the diagonal. The bound for the complementary voltage holds uniformly on the enlarged square.
3. I checked Lawler and Limic, arXiv:math/0403309v1, §2 and Theorem 1, in the supplied text. With the nearest-neighbor walk based at the tested vertex the connected set gives every required unit shell from \(2d+2\) through \(n-1\) for large \(s\) and \(d\le2\sqrt s\). Hitting this shell subset implies hitting the connected set. An exit to \(2n\) stays in the range of the bounded voltage. Truncation costs at most \(t\) in energy because the original boundary current is one. In the Hardy proof of Part I the lower bound on diameter is needed to have zeros on all test circuits centered at a nearest zero, which holds with radius ratio \(1/512\) here. The cutoff energy costs \(O(t^2)\) extra. The two truncation choices then give exactly (2).
4. In the trial voltage for an enlarged hole the cross term vanishes since the correction vanishes at both old terminals. Making the voltage constant on the enlarged set cannot raise energy because its interior boundary already has that value. Dirichlet's principle and monotonicity imply (3), with the sign of the resistance change as stated.
5. The faces about the original hole are connected by the removed dual identifications, so the dual of the induced exterior graph is wired at precisely these faces in the bulk. Edges entirely within the split root set never occur in a rooted forest. If a newly covered corner is farther than one edge from the old set, its path passes through a neighbor of that set using two edges. Both cannot be parallel to the given edge into the old set since that edge is missing. The chosen perpendicular edge has dual incident to the merged vertex. A path starting outside the new past avoids that edge. Therefore an edge between the adjacent corners in the proof belongs to its cut. A face touching an old neighbor is itself within distance one of a face of the old set. This verifies the condition on the whole interior boundary of the new dual set. For a large excursion a radial path from the far site stays beyond the old hole and must cross the cut before the sink.
6. The corollary of Part IV is used for the unconditioned dual exterior in the specified-ball estimate. Its circuit estimate is also used conditional on the far primal edges. Conditioning a uniform tree contracts included edges and removes excluded ones. All further identifications stay beyond the testing circuit and cannot wire any site of its interior to the old set. Adding roots along the circuit leaves the contact law inside independent of the exterior graph by Wilson. A large radial jump also requires the two disjoint crossings in the exterior region. These are measured by the conditioned data, so the inverse logarithm multiplies the crossing bound. The latter and the initial two-crossing estimate use the free-annulus comparison detailed in Part II, Lemma 4. No independence between the two events was assumed.
7. On small jumps all required boundary sites have radius at most \(8s\) and are within two of the truncated path set. The cutoff equals one there. The rational function of distances has gradients \(O((1+d)^{-1})\) after clipping, since both distances are Lipschitz and the numerator is at most the distance to \(P\). Nonzero at an endpoint requires the path set to be within \((32+d)/8\) of that endpoint. For the other endpoint this is at most \(d/4\) for sufficiently large \(d\), including the one-step shift. Hence the square probability estimate applies. In the energy identity the Laplacian term vanishes at both terminals as well as in the interior. The gradient-square expectation uses the bound at both endpoints. Splitting the sum at \(\sqrt s\) gives a constant divided by \(\log s\). The integrand and cutoff are only used for a bounded jump when comparing the two resistances.
8. The capped potential is nondecreasing. If a step of ratio at most eight crosses the stopping threshold, the capped value is at most the new uncapped potential by the lower bound from (1). If the ratio is larger, the overshoot is immaterial and the crossing probability times the integrated tail gives the exponential moment whenever \(\theta\kappa<\alpha\). For \(8s>R\) only the probability at \(8s\) is needed. The initial event with \(s_1\le R^{2/3}\) has a fixed positive multiple of \(\log R\) of potential left. Iterating the exponential moment through \(\lfloor c\log^2 R\rfloor\) steps pays at most \(Cc\log R\) in the exponent. Choosing \(c\) small preserves a negative power.
9. The wired box of radius \(\lceil R^2\rceil\) eventually satisfies all size conditions. Its expected wave count is \(O(\log R)\), and the event of first reaching the rim is local. The coupling error from Part II is a power. Markov's inequality gives the full radius tail, and the deterministic fourth power bound on total topplings preserves the reciprocal logarithm. Finiteness allows the limit for the last waves by first imposing fixed confinement. Rounding the radius down and decreasing \(c\) preserves the finite-volume hypothesis for real radii.
10. I ran a program that is not in this repository on 118 randomly sampled exterior trees with irregular holes and box radii 6, 16 and 32. It checked all 7,888 boundary sites of the enlarged dual holes and the dual forest structure. It also solved the two voltage problems and checked the trial-energy inequality and cutoff identity for 24 samples. The first version of the check identified parallel corner edges in the test for presence of a tree edge. It now stores the original lattice edges before wiring and verifies the full dual forest. The numerical checks use small auxiliary voltage boxes to test the identities, independently of asymptotic scale requirements.

## Referee report on Parts I to III and early.tex

# 11 · Avalanches

## Statement fidelity

The question set for the run:

[Quotation of the source omitted. It asks for a power bound on the tail of the radius and of the number of toppled sites.]

The second target of the run:

[Quotation of the source omitted. It asks for a better proof of the logarithmic bound in Bou-Rabee's manuscript.]

The model in these notes uses stable heights zero to three, one addition at the origin under the infinite-volume uniform recurrent law, and square balls. The total count Q includes repetitions, so bounding Q suffices for distinct sites. The shorter argument meets the second target, retaining finite counting and replacing the original variance calculation and exploration by a walk estimate and independent annuli. Its unspecified positive logarithmic exponent need not improve the old exponent. The four documents do not claim the full polynomial bound.

## Complete avalanche logarithmic bound — VERIFIED

Theorem 1, Part I. I checked the contact variance (including the factors in the Green identity), independent annuli and all of the reduction in main.tex Proposition 2.1, Lemmas 2.3, 3.4 and 5.2 as used here. The proof allows no finite stabilization as an infinite radius and excludes it almost surely. Translation, countability and integration recover the all-source and moment conclusions. I supply direct proofs for the forest sampler, comparison coupling and interior walk bounds in the linked files.

## Early waves — VERIFIED

Theorem 1 of early.tex applies to actual waves, and to prescribed once-per-wave firings of every site of B_(√R) with legal stabilization outside between pulses. I checked the conditional path sampling and both annular inputs, the local cut construction including corners, and why the first passing cut bounds preimages. The output controls the initial portion of a possibly longer avalanche.

## Last waves — VERIFIED

Theorem 1 of Part III holds in boxes N≥10R≥100 and in the limit. Missing waves count as empty. This is an unconditional bound. I checked the conditional exterior law, both growth estimates, fractional-moment iteration, and transfer through Part II Lemma 4. The second full-avalanche argument gives a logarithmic bound with exponent δ.

## Comparison sets — VERIFIED

Theorem 3 concerns the growing sets in Part III, for initial sets {0} and B_(ceil(√R)). I checked the long dual connection, both moments including the switch of root colors, and the dyadic summation. This provides no comparable lower bound on the avalanche.

## Dissipation and frequencies — VERIFIED

Theorem 1 and Proposition 2 of Part II hold on the indicated finite connected loopless multigraphs. Both losses in a minimum use the same sampled field. The frequency identity includes the random sink with the same ν as in the site weights.

## Spatial second moment equivalence — VERIFIED

Theorem 3 of Part II uses the identified torus of side 2r⁴ and the specified annulus. I checked the resistance factor, the all-wave comparison, deletion of zero, the joint version of Lemma 4 and both changes of scale. Decay of that second moment remains open here.


## Step table

The linked files contain my calculations and the details behind each row. Locations refer to the source snapshots listed below.

| Location | Step | Method | Evidence |
|---|---|---|---|
| Part I, line 153, early.tex §1, Part III §1, Part II opening | Group and determinant | cited result with hypotheses checked | foundations |
| Part I, line 153–159 | Burning test and tree counts | re-derived in full in writing | foundations |
| Part I, line 38, Part III contact estimate | Uniform rooted forests by loop erasure | re-derived in full in writing | foundations |
| Part I, line 114, early.tex §2, Part III and Part II | Forest inclusion under identifications | re-derived in full in writing | foundations |
| Part I, line 114, early.tex §2, Part II locality | Coupling for nested subspaces | re-derived in full in writing | foundations |
| Part I, line 163, early.tex conclusion, Part II locality | Wired limits | cited result with hypotheses checked | foundations |
| Part I, line 40–50 | Voltage identity | re-derived in full in writing | contacts |
| Part I, line 59–64 | Covariance comparison | re-derived in full in writing | contacts |
| Part I, line 65–71 | Cost of each trace piece | re-derived in full in writing | contacts |
| Part I, line 73 | Independent interior comparison for harmonic p | re-derived in full in writing | contacts |
| Part I, line 73–78 | Occupation per piece | re-derived in full in writing | contacts |
| Part I, line 79–83 | Conversion to a spatial sum | re-derived in full in writing | contacts |
| Part I, line 85–93 | Hardy estimate at each site | re-derived in full in writing | contacts |
| Part I, line 94 | Strong maximal estimate | re-derived in full in writing | contacts |
| Part I, line 52–57, 96–104 | Lemma 2, integration by levels | re-derived in full in writing | contacts |
| Part I, line 108–120 | Retained wires and conductance | re-derived in full in writing | contacts |
| Part I, line 122–127 | Artificial contacts and a trial | re-derived in full in writing | contacts |
| Part I, line 110–112, 129–134 | Lemma 3, simultaneous comparison | re-derived in full in writing | contacts |
| Part I, line 153 | Punctured permutation and post-wave identification | re-derived in full in writing | waves |
| Part I, line 155 | Excursion cuts and transition count | re-derived in full in writing | waves |
| Part I, line 157 | Shape mass and edge insertion | re-derived in full in writing | waves |
| Part I, line 159, main.tex 347–363 | Held burn | re-derived in full in writing | waves |
| Part I, line 159 | Loss of a mark | re-derived in full in writing | waves |
| Part I, line 161 | Reciprocal joining | re-derived in full in writing | waves |
| Part I, line 163 | Local transitions to infinity | re-derived in full in writing | waves |
| Part I, line 150, 163, main.tex 211–214 | Conditional completion | re-derived in full in writing | waves |
| Part I, line 165 | Complementary dual tree | re-derived in full in writing | waves |
| Part I, line 165, Part II Lemma 4 | Interior energy estimate independent of locality | re-derived in full in writing | waves |
| Part I, line 165 | Past tail | cited result with hypotheses checked | waves |
| Part I, line 138–150 | Proposition 2.1 reduction and Theorem 1 | re-derived in full in writing | waves |
| early.tex 32–45 | Lemma 2, sampling along the path | re-derived in full in writing | early |
| early.tex 48 | Reverse activation and marks | re-derived in full in writing | early |
| early.tex 50–61 | Closed-set test | re-derived in full in writing | early |
| early.tex 64–66, Part III, line 82, Part II Lemma 4 | Free crossings | cited result with hypotheses checked | early |
| early.tex 69–78 | Lemma 3, adjacent-edge witness | re-derived in full in writing | early |
| early.tex 78–81 | Lemma 3, exclusion in the scaling limit | cited result with hypotheses checked | early |
| early.tex 84–105 | Recursive exclusions | re-derived in full in writing | early |
| early.tex 107–117 | Descent and short-path rule | re-derived in full in writing | early |
| early.tex 120–122 | Annular observability | re-derived in full in writing | early |
| early.tex 124–127 | Visibility of every extra contact | re-derived in full in writing | early |
| early.tex 130–136 | Separation before changing edges | re-derived in full in writing | early |
| early.tex 138–146 | Geometry and reconnection | re-derived in full in writing | early |
| early.tex 146–148 | Successful modified cut | re-derived in full in writing | early |
| early.tex 150–152 | Bounded multiplicity | re-derived in full in writing | early |
| early.tex 154–159 | Outside-in concentration | re-derived in full in writing | early |
| early.tex 21–29, 161–163 | Theorem 1, forced and legal waves | re-derived in full in writing | early |
| Part II, line 115–117 | Extreme projections | re-derived in full in writing | local |
| Part II, line 119 | Joint local edge coupling | re-derived in full in writing | local |
| Part II, line 121–123 | Localization of pasts | re-derived in full in writing | local |
| Part II, line 111–113, 125 | Lemma 4, transfer to heights | re-derived in full in writing | local |
| Part II, line 128, Part III, line 95 | Torus estimate | re-derived in full in writing | local |
| Part III, line 38–50 | Lemma 2, backward inclusion | re-derived in full in writing | reverse |
| Part III, line 45, 52–54 | Lemma 2, joint law and conditional uniformity | re-derived in full in writing | reverse |
| Part III, line 59–63 | Mean number of contacts | re-derived in full in writing | reverse |
| Part III, line 65 | Conditional reciprocal and probability | re-derived in full in writing | reverse |
| Part III, line 67–72 | Geometry of the dual after the burn | re-derived in full in writing | reverse |
| Part III, line 74–76 | Small-step tail via cut duality | re-derived in full in writing | reverse |
| Part III, line 78–82 | Large-step tail | re-derived in full in writing | reverse |
| Part III, line 84–88 | Capped fractional moments | re-derived in full in writing | reverse |
| Part III, line 22–27, 89–93 | Theorem 1, finite-volume power | re-derived in full in writing | reverse |
| Part III, line 95 | Second complete-avalanche proof | re-derived in full in writing | reverse |
| Part III, line 28–32, 97 | Theorem 1, infinite last list | re-derived in full in writing | reverse |
| Part III, line 116–120 | Witness for doubling | re-derived in full in writing | reverse |
| Part III, line 120–122 | Reversed root colors | re-derived in full in writing | reverse |
| Part III, line 124–131 | Uniform entrance into P | re-derived in full in writing | reverse |
| Part III, line 133–138 | Green sum to entrance probabilities | re-derived in full in writing | reverse |
| Part III, line 140 | Loop erasure retains the excursion | re-derived in full in writing | reverse |
| Part III, line 103–114, 140 | Theorem 3, expected exit time | re-derived in full in writing | reverse |
| Part II, line 25–36, 49–53 | Existence of a reduced representative | re-derived in full in writing | overlap |
| Part II, line 53 | Uniqueness and maximal sink coordinate | re-derived in full in writing | overlap |
| Part II, line 55–60 | Change of levels | re-derived in full in writing | overlap |
| Part II, line 38–46, 60 | Theorem 1, both minima | re-derived in full in writing | overlap |
| Part II, line 65–81 | Boundary edges and outward telescoping | re-derived in full in writing | overlap |
| Part II, line 70–85 | Proposition 2, root exchange | re-derived in full in writing | overlap |
| Part II, line 130–136 | All-wave inequality on the general graph | re-derived in full in writing | overlap |
| Part II, line 138–141 | Local test and omitted point | re-derived in full in writing | overlap |
| Part II, line 143–147 | Contracting zero and averaging | re-derived in full in writing | overlap |
| Part II, line 149 | Converse estimate | re-derived in full in writing | overlap |
| Part II, line 100–107, 151 | Theorem 3, equivalences | re-derived in full in writing | overlap |

The inventory includes companion files for identification. The step table specifies scope. Online statements linked in the calculations have local reader-excerpt timestamps and hashes.


## Source records

Times are source modification times in UTC. Line references use the recorded copies.

| Path | Modified | SHA-256 |
|---|---|---|
| `early.tex` | 2026-12-20T02:10:35Z | `aee3007a75455e780670aac6471f8f4b126de828b42d4050fac79e64d019c1b1` |
| Part I | 2026-12-20T00:07:37Z | `0d05138c50735aa787f2e4a3497402987cc60ced846343df45e98f0104a5835f` |
| Part II | 2026-12-20T03:51:15Z | `e27d7d6785aed1f5ba0fbe5c037e06ac880735b8c3f2d6cab80b9bc70eaab11b` |
| Part III | 2026-12-20T06:22:38Z | `e266691c1175b729417eb31cfdd2bebac084b7a8076bd1ea807e70ebe00750b0` |

[The other rows, for files that are not in this repository, are omitted.]

## Referee report on Parts IV and V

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
* In the annulus of Part III, line 57–61, connected inner roots in $B_{r+2}$ of diameter at least $s$, outer roots starting at radius $r+s$, $20\le s\le r$, the chance of any inner contact is at most $C(r/s)/\log s$.

The 11:16 summary is accurate with these restrictions. **Read the abstract with the intactness conditions.** In Part IV, line 18 “a planar lattice patch of comparable diameter” alone would admit two vertical root sides at distance r joined by r disjoint horizontal rows of length r at even heights, with missing odd-row interiors. The resulting induced planar lattice graph has diameter at most $4r$. Each row independently omits one uniformly chosen edge. Hence the probability of a left contact is $1-(1-1/r)^r$, contradicting the unrestricted reading. A precise replacement is “For separated connected roots with the intact neighborhoods and reach of (2), each tested patch has contact probability at most $C/\log l$. Corollary 2 bounds the union over neighbors for the stated distant targets.” See I5 for a sufficient uniform-margin version of the abstract as well. This caveat concerns the summary. The stated theorem and corollary use the necessary local geometry. They provide the conditional and fixed-target estimates needed below.

### 20b · An inverse logarithm, Theorem 1 — VERIFIED AFTER MINOR FIXES

Use stable heights 0–3, add one grain at zero to the infinite-volume uniform recurrent law on $\mathbb Z^2$, and use maximum norm. A wave fires zero once and stabilizes the rest with zero held. For an empty avalanche the radius $\rho$ and total topplings Q are zero. Treat failure of finite legal stabilization as infinite until it is excluded. There are absolute $a,c,C>0$ such that for **each real $R\ge2$**
$$
\Pr(\rho\ge R)+\Pr(Q\ge R)\le C/\log(2+R).
$$
The same upper bound holds with the number of distinct toppled vertices in place of Q. The probability that the **union** of the last $\lfloor c\log^2R\rfloor$ waves reaches maximum norm at least R is at most $CR^{-a}$, both in infinite volume and under the uniform recurrent law in any centered wired $B_N$ with $N\ge1000R$. Missing waves are empty and this estimate is unconditional. The finite-box clause modifies the last-wave statement. The theorem does not supply a power bound on the number of waves.

[One sentence on the logs of the run is omitted.] The explicit logarithmic exponent one meets the second target. The main target remains unresolved even for radius alone. The polynomial estimate is for a growing terminal list. Passing to the complete avalanche uses Markov at that list length and costs order $1/\log R$. The expected time at most $C(1+\log R)^2$ in reverse Theorem 3 explains the limit of this particular domination. It concerns growth of the larger comparison sets, with no corresponding lower estimate for actual waves. The conditioning in Part V, line 73 is on the comparison sets alone, constructed from a uniform final field.

**Two citation repairs in current imported proofs.** Both references are used in proving the theorem. Neither changes any quantitative or qualitative statement.

1. In Part III, line 52, Lemma 2, replace “Corollary 4.4” by “Járai, Theorem 2.11(i) and §2.3, first paragraph.” In the cited v3, Corollary 4.4 is the recurrent-to-tree bijection. It does not assert invariance under addition. Addition stays in the recurrent class, translates reduced-Laplacian classes and is bijective by uniqueness in Theorem 2.11. See B1.
2. In Part II, line 119, Lemma 4, change “proof of Lemma 5, (12)” to “proof of Lemma 3, (9), uniform-recurrent.tex 282–299.” I checked the current PDF's numbering as well. The required harmonic edge estimate holds on an interior square with no assumptions on the exterior beyond those in Lemma 4. See B6 for the deduction from lower-endpoint Lemma 2 and the book.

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
| Part IV | 2026-12-21T11:15:47Z | `26fcbfb0a57a39d88a6ba34c8d4af345225809d6ec956f184a4090359e32c209` |
| Part V | 2026-12-21T11:19:43Z | `439356af4fbe93d828e9765def75bba501b7dda0a98c3eaab1ab3dfab1452e9b` |
| Part III | 2026-12-20T15:32:50Z | `a35066d7062d954e0437c8ef84d327ad90badc21a125b7681548be03f1b8b8cd` |
| Part I | 2026-12-20T15:30:00Z | `b20133c5a8a681593b85cffb1a46ffd755099d0122f712f7b912451dcfeff7d3` |
| Part II | 2026-12-20T15:31:16Z | `eb590bf59faddbcdee9efa49262e7aeccf551ca36f99bfc7f4c6077bcfa0c2c0` |

[The other rows, for files that are not in this repository, are omitted.]
