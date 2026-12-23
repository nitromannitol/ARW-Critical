# early: check of the whole proof and referee report

This check was written by an AI model. No person has checked the proof. Part 1 is the own check of the agent that wrote the text. Part 2 is a referee report by a separate AI agent; it covers the four texts early, logarithmic, reverse and overlap. The last three are now Parts I, III and II of [planar-avalanches.tex](planar-avalanches.tex), whose check file gives the same report; where logarithmic.tex, reverse.tex and overlap.tex are named below, they are those parts, and line numbers refer to their checked sources.

[early.tex](early.tex): checked source `aee3007a75455e780670aac6471f8f4b126de828b42d4050fac79e64d019c1b1`, file here `14ba67e9d1de721b20052e6efc8b73ce040ad6a3711f6d1b2a7d4cc326e1aacf`. The referee report lists this checksum for the source that it read. The file here differs from the checked source only by three comment lines at the top, the label on every page, the notice on page 1, the section "Provenance of this text" and the document data.

A later version of early.tex exists (SHA-256 beginning `a95a68479807`) and is not included: the file here is the version that the referee read. Part 1 is the check of the writing agent as it stands after that later revision; where it speaks of a revision, of indicated citations or of a rebuild, it means the later version.

Line numbers below for the texts early, logarithmic, reverse and overlap refer to the checked sources; between the title and the bibliography add 13 to find the line in the file here.

In the text below, names of files that are not in this repository are plain words, and quotations of sources that are not posted and sentences about the logs of the run are omitted and marked or dropped. No objection and no limit was removed.

**Part 1: check of the whole proof**

I traced the initial six-page argument from the initial distribution to the claimed estimate on 2026-12-20 UTC. This result concerns the first logarithmically many waves, including forced pulses from an inner square. It gives no estimate for the remaining waves. The coefficient in front of the logarithm is unspecified and can be very small.

## Sampling and thresholds

* At each stage the target vertex must burn with earlier removed sites held. Deleting it and testing which neighbors can burn before it is exactly the test for its possible thresholds. Any smaller threshold in the interval yields the same burnt set once the vertex burns. With all earlier removed sites fired too, recurrence is then guaranteed by the remaining recurrence. The parent and threshold are conditionally independent, so summing over thresholds leaves weight one for each prescribed incident edge, including parallel edges. The new condition after this summation is just reachability of the next vertex. Induction in reverse shows the allowed intervals are independent given the path and the final field. The matrix-tree count on contraction agrees with the number of remaining fields.
* The activation ordering used to generate the path thresholds runs from the sink to the origin. The labeling test runs in the reverse direction on exactly the same exterior field. Giving each vertex the edge that reaches its threshold is a bijection with rooted forests, since the inverse reveals edges by the same deterministic order and waits for the parent edge. All roots except the active ones stay silent until called. Restoring the path gives an ordinary tree with no bias of its conditional branches. Marks are fresh and independent.
* With the chord there are at least two previously lit neighbors. A high binary digit forces threshold at least two even if the number of choices is odd. Firing the suffix exhausts precisely the suffix labels. The criterion checks the stability of every unburnt path site, while exhaustion checks that of every unburnt exterior site. Only exterior inequalities for the indicator of the suffix component are required.

## Uniform geometric inputs

* Condition on the complement of the edge set of an induced connected subgraph. The conditional tree edges complete a forest with the identifications given by the exterior forest. Additional identifications shrink the gradient space. The local detour and disjoint path events have witnesses consisting of present edges. In particular two selected tree paths continue to be the same paths under edge inclusion in a tree. Conditioning successively on complements of disjoint disks gives the product bound for their bad events even if their exterior vertices are identified. None of this comparison is used for the success test itself.
* Equation (5.3) and Corollary 6.3 of Aizenman, Burchard, Newman and Wilson give a positive exponent for two vertex-disjoint traversals with free boundaries. Within a large square annulus there is a concentric round annulus of radii twice the inner and half the outer radii. The crossing paths restrict to disjoint traversals there, with ample room for lattice rounding. Rescale before letting the mesh tend to zero.
* In Lemma 3 the path of a neighboring pair could leave the witness square when we pass to the free disk. This causes no problem. The full path in the disk still gives a simple fundamental cycle with the missing edge. All faces used as endpoints for the dual path are strictly inside the disk. A dual tree path between opposite sides must use the only dual tree edge crossing the cycle. The primal and dual path interiors approach within a constant number of lattice steps, and all endpoints after rescaling are bounded away from these close points, including for the dual quotient metric. In Schramm's path-ensemble topology (10.1) each limiting triple contributes its compact set minus the two endpoints to the trunk. Thus convergence along a subsequence of positive-probability witnesses would contradict Theorem 11.1(iii) for the round disk. This only uses qualitative convergence to zero, at fixed parameters.

## Subdivision and observability

* The center count at a node is at most (32b+1)². Child witness supports lie inside the parent support. The induction is in the free disks, and the bounding probabilities are p/2 for the local event and at most N²p² for the pair of disjoint children. The choices of M, b, p, L in this order place no quantitative demand on Lemma 3.
* The two grid centers at a step are at least r/4−2r'/16 apart, greater than 160r'+2 for the chosen parameters. Both are within r of the parent center. The descending chain changes the selected point by less than t/3. Each selected center at scale r is within r of the final point. In (3) the global test first gives diameter below t/b. For a remaining putative diameter at least L, a containing scale puts the entire detour and both truncated arms of P in the test square, impossible because that square is good.
* At least one traversal of each collar exists. Pairwise intersection implies a common vertex by the nearest-to-root description, which follows by considering the path from the root to any intersection with the deepest chosen subtree. The common vertex can be selected using the collar alone. A path from the sink to the origin gives a traversal of the whole observed annulus by stopping at its first inner hit and starting at its last preceding outer hit. Hence the unique path between the selected vertices is the one along P. Any visit of P to the central trial range is after the outer common vertex and before the inner one, by considering the paths from its two ends.
* On cutting at a trial, if the prefix component got into the inner disk of the nearer inner collar, the suffix's own crossing of this collar would be disjoint from the prefix crossing. The outer version uses the other component. Thus all contacts in the global criterion lie well inside the observed annulus. The route from the contact's suffix endpoint back to the cut cannot dip below the observed annulus and return, by the two-crossing prohibition on the innermost collar. This verifies the local test and its use both before and after the change.

## Local modification

* The square Q is wholly within the trial range. The component B after deleting the point is exactly the suffix component for the edge immediately after it. A contact within 100 of the prefix through x must have its prefix endpoint in the large radial range of (3), by the two components' confinement. Its tree path to B passes through the selected point and has diameter at least L, violating (3). For points near z the same contradiction uses the exclusion of two outer crossings if the path leaves the large disk.
* Removing Q gives outside components each attached by an original edge. The sink and origin components are different, since their path visited Q. Choosing just one connection for each makes cycles impossible. In the coordinates with z at the top, a horizontal direction of length at least L always exists, including at a corner. The suffix occupies part of the top and a column penetrating only to depth four. Its complement connects via rows at depth five or greater. The path approaching the cut uses interior vertices, except for those within seven of x, and its last detour starting at depth six has only the intended edge to the suffix. Any extra outside component forced onto the suffix side has an old attachment avoiding the selected point to a site within ten of z. It therefore lies in B. This verifies stability at all prefix vertices.
* The change leaves the collar crossings and their two common vertices fixed. For each earlier cut strictly before x, including the edge into x, the path up to the cut and the tested marks are unchanged. Original suffix vertices in the outside sink component stay on that cut's suffix side because their paths to the sink are unchanged. All vertices outside that component are now on the suffix side. Earlier extra contacts therefore persist. A new first passing test identifies Q to a bounded list. The remaining changes involve a bounded number of edge and mark bits. These bounds are uniform in t even though their dependence on L can be severe.

## From conditional trials to pulses

* Given any exterior assignment of positive probability, the compatible trees and fair mark configurations are uniform. The change is within the unobserved disk, and bounded multiplicity gives a positive success probability there. Specifically if the multiplicity bound is K, the success chance is at least 1/(2(K+1)). The support of a larger trial is exterior to the conditioning disk of the next smaller trial since the scale ratio exceeds 10000 M⁶. Iteration and Markov's inequality give a polynomial error at any sufficiently small positive c.
* The sum of the indicators can be used directly since only the outer boundaries contribute positive Laplacians and these are disjoint. Only a bound on inner firing counts is used in the first-excess contradiction. Each wave uses at most one firing per site. A legal infinite sequence confined to the finite support with the indicated finite count bounds is impossible. The existence of the selected sets at the required scales is checked using heights within the larger square alone. Járai's Theorems 6.3 and 6.4 give the local limit. There is no reliance on known avalanche finiteness in this step.

## Finite verification

A program that is not in this repository exhausts the wired 3 by 3 square. Inverting the decreasing-order labels on all 100352 trees, summing the rational weights for the possible thresholds, and accounting for parallel sink edges gave 100352 distinct recurrent fields, each with total weight one. The 1069472 performed single-cut checks all satisfied the stability inequality. The finite computation tests the sampling and sign conventions only.

## Reference audit, 20 December 2026

I checked Section 3 of adaptive_frozen_hull_markov.tex for the outlet count. The path argument also needs independent randomization of the outlet and the conditional off-path law. These are accounted for by the cancellation over thresholds. In Lemma 2 of uniform-recurrent.tex the adaptive order can exhaust the active roots one at a time on the wired graph. The explicit inverse in that source counts rejected arrivals before the parent edge, which equals our burn threshold minus one. The argument and result above remain valid with the indicated citations. I reran the two-pass PDF build.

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
