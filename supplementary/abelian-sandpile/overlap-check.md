# overlap: check of the whole proof and referee report

This check was written by an AI model. No person has checked the proof. Part 1 is the own check of the agent that wrote the text. Part 2 is a referee report by a separate AI agent; it covers the four texts early, logarithmic, reverse and overlap, so their check files have the same Part 2.

[overlap.tex](overlap.tex): checked source `e27d7d6785aed1f5ba0fbe5c037e06ac880735b8c3f2d6cab80b9bc70eaab11b`, file here `c0a8887f530060885783c7405c42761378e1e82e89c106b1cd0b5b123f525e93`. The referee report lists this checksum for the source that it read. The file here differs from the checked source only by three comment lines at the top, the label on every page, the notice on page 1, the section "Provenance of this text" and the document data.

A later version of overlap.tex exists (SHA-256 beginning `eb590bf59fad`) and is not included: the file here is the version that the referee read. Part 1 is the check of the writing agent as it stands after that later revision; where it speaks of a revision, of indicated citations or of a rebuild, it means the later version.

Line numbers below for the texts early, logarithmic, reverse and overlap refer to the checked sources; between the title and the bibliography add 13 to find the line in the file here.

In the text below, names of files that are not in this repository are plain words, and quotations of sources that are not posted and sentences about the logs of the run are omitted and marked or dropped. No objection and no limit was removed.

**Part 1: check of the whole proof**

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
