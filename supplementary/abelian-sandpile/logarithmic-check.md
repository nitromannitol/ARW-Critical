# logarithmic: check of the whole proof and referee report

This check was written by an AI model. No person has checked the proof. Part 1 is the own check of the agent that wrote the text. Part 2 is a referee report by a separate AI agent; it covers the four texts early, logarithmic, reverse and overlap, so their check files have the same Part 2.

[logarithmic.tex](logarithmic.tex): checked source `0d05138c50735aa787f2e4a3497402987cc60ced846343df45e98f0104a5835f`, file here `9c680b6cb7af1172cab2425d6d8621736c668c0b6952ac0091db4c6ce4913dd2`. The referee report lists this checksum for the source that it read. The file here differs from the checked source only by three comment lines at the top, the label on every page, the notice on page 1, the section "Provenance of this text" and the document data.

A later version of logarithmic.tex exists (SHA-256 beginning `b20133c5a8a6`) and is not included: the file here is the version that the referee read. Part 1 is the check of the writing agent as it stands after that later revision; where it speaks of a revision, of indicated citations or of a rebuild, it means the later version.

Line numbers below for the texts early, logarithmic, reverse and overlap refer to the checked sources; between the title and the bibliography add 13 to find the line in the file here.

In the text below, names of files that are not in this repository are plain words, and quotations of sources that are not posted and sentences about the logs of the run are omitted and marked or dropped. No objection and no limit was removed.

**Part 1: check of the whole proof**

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

---

**Part 2: referee report**

# 11 · Avalanches

## Statement fidelity

The question set for the run:

[Quotation of the source omitted. It asks for a power bound on the tail of the radius and of the number of toppled sites.]

The second target of the run:

[Quotation of the source omitted. It asks for a better proof of the logarithmic bound in Bou-Rabee's manuscript.]

The model in these notes uses stable heights zero to three, one addition at the origin under the infinite-volume uniform recurrent law, and square balls. The total count Q includes repetitions, so bounding Q suffices for distinct sites. The shorter argument meets the second target, retaining finite counting and replacing the original variance calculation and exploration by a walk estimate and independent annuli. Its unspecified positive logarithmic exponent need not improve the old exponent. The four documents do not claim the full polynomial bound.

## Complete avalanche logarithmic bound — VERIFIED

Theorem 1, logarithmic.tex. I checked the contact variance (including the factors in the Green identity), independent annuli and all of the reduction in main.tex Proposition 2.1, Lemmas 2.3, 3.4 and 5.2 as used here. The proof allows no finite stabilization as an infinite radius and excludes it almost surely. Translation, countability and integration recover the all-source and moment conclusions. I supply direct proofs for the forest sampler, comparison coupling and interior walk bounds in the linked files.

## Early waves — VERIFIED

Theorem 1 of early.tex applies to actual waves, and to prescribed once-per-wave firings of every site of B_(√R) with legal stabilization outside between pulses. I checked the conditional path sampling and both annular inputs, the local cut construction including corners, and why the first passing cut bounds preimages. The output controls the initial portion of a possibly longer avalanche.

## Last waves — VERIFIED

Theorem 1 of reverse.tex holds in boxes N≥10R≥100 and in the limit. Missing waves count as empty. This is an unconditional bound. I checked the conditional exterior law, both growth estimates, fractional-moment iteration, and transfer through overlap.tex Lemma 4. The second full-avalanche argument gives a logarithmic bound with exponent δ.

## Comparison sets — VERIFIED

Theorem 3 concerns the growing sets in reverse.tex, for initial sets {0} and B_(ceil(√R)). I checked the long dual connection, both moments including the switch of root colors, and the dyadic summation. This provides no comparable lower bound on the avalanche.

## Dissipation and frequencies — VERIFIED

Theorem 1 and Proposition 2 of overlap.tex hold on the indicated finite connected loopless multigraphs. Both losses in a minimum use the same sampled field. The frequency identity includes the random sink with the same ν as in the site weights.

## Spatial second moment equivalence — VERIFIED

Theorem 3 of overlap.tex uses the identified torus of side 2r⁴ and the specified annulus. I checked the resistance factor, the all-wave comparison, deletion of zero, the joint version of Lemma 4 and both changes of scale. Decay of that second moment remains open here.


## Step table

The linked files contain my calculations and the details behind each row. Locations refer to the source snapshots listed below.

| Location | Step | Method | Evidence |
|---|---|---|---|
| logarithmic.tex 153, early.tex §1, reverse.tex §1, overlap.tex opening | Group and determinant | cited result with hypotheses checked | foundations |
| logarithmic.tex 153–159 | Burning test and tree counts | re-derived in full in writing | foundations |
| logarithmic.tex 38, reverse.tex contact estimate | Uniform rooted forests by loop erasure | re-derived in full in writing | foundations |
| logarithmic.tex 114, early.tex §2, reverse.tex and overlap.tex | Forest inclusion under identifications | re-derived in full in writing | foundations |
| logarithmic.tex 114, early.tex §2, overlap.tex locality | Coupling for nested subspaces | re-derived in full in writing | foundations |
| logarithmic.tex 163, early.tex conclusion, overlap.tex locality | Wired limits | cited result with hypotheses checked | foundations |
| logarithmic.tex 40–50 | Voltage identity | re-derived in full in writing | contacts |
| logarithmic.tex 59–64 | Covariance comparison | re-derived in full in writing | contacts |
| logarithmic.tex 65–71 | Cost of each trace piece | re-derived in full in writing | contacts |
| logarithmic.tex 73 | Independent interior comparison for harmonic p | re-derived in full in writing | contacts |
| logarithmic.tex 73–78 | Occupation per piece | re-derived in full in writing | contacts |
| logarithmic.tex 79–83 | Conversion to a spatial sum | re-derived in full in writing | contacts |
| logarithmic.tex 85–93 | Hardy estimate at each site | re-derived in full in writing | contacts |
| logarithmic.tex 94 | Strong maximal estimate | re-derived in full in writing | contacts |
| logarithmic.tex 52–57, 96–104 | Lemma 2, integration by levels | re-derived in full in writing | contacts |
| logarithmic.tex 108–120 | Retained wires and conductance | re-derived in full in writing | contacts |
| logarithmic.tex 122–127 | Artificial contacts and a trial | re-derived in full in writing | contacts |
| logarithmic.tex 110–112, 129–134 | Lemma 3, simultaneous comparison | re-derived in full in writing | contacts |
| logarithmic.tex 153 | Punctured permutation and post-wave identification | re-derived in full in writing | waves |
| logarithmic.tex 155 | Excursion cuts and transition count | re-derived in full in writing | waves |
| logarithmic.tex 157 | Shape mass and edge insertion | re-derived in full in writing | waves |
| logarithmic.tex 159, main.tex 347–363 | Held burn | re-derived in full in writing | waves |
| logarithmic.tex 159 | Loss of a mark | re-derived in full in writing | waves |
| logarithmic.tex 161 | Reciprocal joining | re-derived in full in writing | waves |
| logarithmic.tex 163 | Local transitions to infinity | re-derived in full in writing | waves |
| logarithmic.tex 150, 163, main.tex 211–214 | Conditional completion | re-derived in full in writing | waves |
| logarithmic.tex 165 | Complementary dual tree | re-derived in full in writing | waves |
| logarithmic.tex 165, overlap.tex Lemma 4 | Interior energy estimate independent of locality | re-derived in full in writing | waves |
| logarithmic.tex 165 | Past tail | cited result with hypotheses checked | waves |
| logarithmic.tex 138–150 | Proposition 2.1 reduction and Theorem 1 | re-derived in full in writing | waves |
| early.tex 32–45 | Lemma 2, sampling along the path | re-derived in full in writing | early |
| early.tex 48 | Reverse activation and marks | re-derived in full in writing | early |
| early.tex 50–61 | Closed-set test | re-derived in full in writing | early |
| early.tex 64–66, reverse.tex 82, overlap.tex Lemma 4 | Free crossings | cited result with hypotheses checked | early |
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
| overlap.tex 115–117 | Extreme projections | re-derived in full in writing | local |
| overlap.tex 119 | Joint local edge coupling | re-derived in full in writing | local |
| overlap.tex 121–123 | Localization of pasts | re-derived in full in writing | local |
| overlap.tex 111–113, 125 | Lemma 4, transfer to heights | re-derived in full in writing | local |
| overlap.tex 128, reverse.tex 95 | Torus estimate | re-derived in full in writing | local |
| reverse.tex 38–50 | Lemma 2, backward inclusion | re-derived in full in writing | reverse |
| reverse.tex 45, 52–54 | Lemma 2, joint law and conditional uniformity | re-derived in full in writing | reverse |
| reverse.tex 59–63 | Mean number of contacts | re-derived in full in writing | reverse |
| reverse.tex 65 | Conditional reciprocal and probability | re-derived in full in writing | reverse |
| reverse.tex 67–72 | Geometry of the dual after the burn | re-derived in full in writing | reverse |
| reverse.tex 74–76 | Small-step tail via cut duality | re-derived in full in writing | reverse |
| reverse.tex 78–82 | Large-step tail | re-derived in full in writing | reverse |
| reverse.tex 84–88 | Capped fractional moments | re-derived in full in writing | reverse |
| reverse.tex 22–27, 89–93 | Theorem 1, finite-volume power | re-derived in full in writing | reverse |
| reverse.tex 95 | Second complete-avalanche proof | re-derived in full in writing | reverse |
| reverse.tex 28–32, 97 | Theorem 1, infinite last list | re-derived in full in writing | reverse |
| reverse.tex 116–120 | Witness for doubling | re-derived in full in writing | reverse |
| reverse.tex 120–122 | Reversed root colors | re-derived in full in writing | reverse |
| reverse.tex 124–131 | Uniform entrance into P | re-derived in full in writing | reverse |
| reverse.tex 133–138 | Green sum to entrance probabilities | re-derived in full in writing | reverse |
| reverse.tex 140 | Loop erasure retains the excursion | re-derived in full in writing | reverse |
| reverse.tex 103–114, 140 | Theorem 3, expected exit time | re-derived in full in writing | reverse |
| overlap.tex 25–36, 49–53 | Existence of a reduced representative | re-derived in full in writing | overlap |
| overlap.tex 53 | Uniqueness and maximal sink coordinate | re-derived in full in writing | overlap |
| overlap.tex 55–60 | Change of levels | re-derived in full in writing | overlap |
| overlap.tex 38–46, 60 | Theorem 1, both minima | re-derived in full in writing | overlap |
| overlap.tex 65–81 | Boundary edges and outward telescoping | re-derived in full in writing | overlap |
| overlap.tex 70–85 | Proposition 2, root exchange | re-derived in full in writing | overlap |
| overlap.tex 130–136 | All-wave inequality on the general graph | re-derived in full in writing | overlap |
| overlap.tex 138–141 | Local test and omitted point | re-derived in full in writing | overlap |
| overlap.tex 143–147 | Contracting zero and averaging | re-derived in full in writing | overlap |
| overlap.tex 149 | Converse estimate | re-derived in full in writing | overlap |
| overlap.tex 100–107, 151 | Theorem 3, equivalences | re-derived in full in writing | overlap |

The inventory includes companion files for identification. The step table specifies scope. Online statements linked in the calculations have local reader-excerpt timestamps and hashes.


## Source records

Times are source modification times in UTC. Line references use the recorded copies.

| Path | Modified | SHA-256 |
|---|---|---|
| `early.tex` | 2026-12-20T02:10:35Z | `aee3007a75455e780670aac6471f8f4b126de828b42d4050fac79e64d019c1b1` |
| `logarithmic.tex` | 2026-12-20T00:07:37Z | `0d05138c50735aa787f2e4a3497402987cc60ced846343df45e98f0104a5835f` |
| `overlap.tex` | 2026-12-20T03:51:15Z | `e27d7d6785aed1f5ba0fbe5c037e06ac880735b8c3f2d6cab80b9bc70eaab11b` |
| `reverse.tex` | 2026-12-20T06:22:38Z | `e266691c1175b729417eb31cfdd2bebac084b7a8076bd1ea807e70ebe00750b0` |

[The other rows, for files that are not in this repository, are omitted.]
