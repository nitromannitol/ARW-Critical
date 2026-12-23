# reverse: check of the whole proof and referee report

This check was written by an AI model. No person has checked the proof. Part 1 is the own check of the agent that wrote the text. Part 2 is a referee report by a separate AI agent; it covers the four texts early, logarithmic, reverse and overlap, so their check files have the same Part 2.

[reverse.tex](reverse.tex): checked source `e266691c1175b729417eb31cfdd2bebac084b7a8076bd1ea807e70ebe00750b0`, file here `d4054f042fe0a67fe5e3a1d23e984e92f8fbcbbba9b4ac2a7f08d009d111a44a`. The referee report lists this checksum for the source that it read. The file here differs from the checked source only by three comment lines at the top, the label on every page, the notice on page 1, the section "Provenance of this text" and the document data.

A later version of reverse.tex exists (SHA-256 beginning `a35066d7062d`) and is not included: the file here is the version that the referee read. Part 1 is the check of the writing agent as it stands after that later revision; where it speaks of a revision, of indicated citations or of a rebuild, it means the later version.

A later referee report on two other texts (Part 2 of [resistance-check.md](resistance-check.md)) says that in Lemma 2 of the later version the citation of Járai, Corollary 4.4, does not state what is used, and should be replaced by Theorem 2.11(i) and §2.3. The file here cites Theorem 2.11 and Corollary 4.4 together at that place.

Line numbers below for the texts early, logarithmic, reverse and overlap refer to the checked sources; between the title and the bibliography add 13 to find the line in the file here.

In the text below, names of files that are not in this repository are plain words, and quotations of sources that are not posted and sentences about the logs of the run are omitted and marked or dropped. No objection and no limit was removed.

**Part 1: check of the whole proof**

Checked 2026-12-20 06:18 UTC, including the four-page compiled text. The theorem is for the union of the existing final waves. It does not control earlier waves of a very long avalanche.

1. In a finite avalanche the post-wave height at a fired vertex other than zero is at most its number of fired neighbors minus one. Each vertex outside the wave has gained the incident wave edges. On the untoppled vertices prior recurrence with two roots supplies a burn from the complementary set. The new heights therefore let this burn run while all wave vertices are held. This checks the post-wave recovery rule, including a possible unstable height at zero. Undoing waves confined to a set only changes heights in its one-step enlargement. Holding that enlargement when burning the final field is an upper bound on the next recovered wave.
2. Final fields have the unconditional uniform law. The conditional outer graph after holding D has exactly the original thresholds, since the reduction in height equals the reduction in degree. No dependence on inner heights is required for the next hold. A tree whose paths through D give the specified unburnt set has exactly the allowed exits at D, and the outer tree remains uniform. Conversely gluing the two trees forces these pasts. Thus conditioning through all enlargements works, even though the held sets increase. The construction uses the outer conditional graph at every step. Connected initial sets give connected enlargements. With a program that is not in this repository I enumerated all 192 and 100352 ordinary recurrent fields on the wired two- and three-sided small squares, respectively, starting with just the source held. The complete trajectory frequencies agreed with distances computed independently on all oriented trees, and the successive inverse pulse sets satisfied containment. The computations are checks only.
3. The reciprocal estimate uses the proof of Lemma 3 in logarithmic.pdf and no avalanche theorem from that note. Each Wilson query starts at the endpoint outside P. Its conditioning on the specified root color supplies a simple wire. All the comparison annuli lie short of the outer roots, with P reaching their outer walls. Removing unused wire pieces, adding walls and keeping the other outer roots beyond the walls can only decrease the relevant color by the comparison in that lemma. The expected contact upper bound is the energy of a ramp, at most a constant times r/s. Summing the reciprocal over the contacts counts the event once, including the case of a single contact.
4. The induced exterior is connected, as is the removed set. The planar dual in the bulk merges precisely the faces incident to removed vertices. They form one connected set and include translated copies of zero and a point of radius r with a common translation. A primal path visiting a neighbor of the hole has two distinct edges there, at least one perpendicular to the missing edge. Removing that tree edge separates the far vertex and the sink. The cut is contained in the complementary dual tree plus one edge and is even, hence equals its cycle. An outward path to the sink crosses the cut far from the hole, excluding a dual loop and ensuring a long dual connection. Rooted inclusion after adding all exterior dual roots forces the relevant neighbor to attach to the outer roots. The integer collar and N at least ten times R keep the dual annulus intact. For much larger overshoots the original primal path has two disjoint crossings in the untouched exterior. The same two-arm argument applies at the initial held square, with no hole.
5. The cap makes all estimates unnecessary after reaching R. In the integration range the floor in s is absorbed in an absolute factor and log s is at least a third of log R. Below that range bound the probability by one. The integrated bounded part costs at most C times L to power minus b times 1+log L. The unbounded part has a uniform moment by (3) integrated only up to the cap. Hölder gives the stated power minus eta, with eta strictly bigger than delta. Multiplying conditional moment bounds for at most L to power 1+delta steps costs exp of a quantity sublinear in L. This preserves a power bound from the starting square of radius of order square root of R.
6. For the logarithmic conclusion use the mean number of waves only in a polynomial-size box. The local comparison, Lemma 4 of overlap.pdf, applies to the one-extra-layer test even before infinite-volume finiteness. The quadratic bound on confined topplings is in Section 3 of logarithmic.pdf. Finally restrict to a fixed finite avalanche radius before passing the terminal-wave event to the infinite measure. Thus there is no use of weak convergence for a nonlocal event without truncation.

The comparison with Bhupatiraju, Hanson and Járai is to the supplied arXiv:1602.06475v2 Theorems 1.7 and 1.8. Our claim does not require a conditional estimate given that a specified wave exists. No claim of improvement of the logarithmic exponent over Bou-Rabee is made.

## Additional review of Theorem 3 at 06:22 UTC

The paper now includes a fifth page and an obstruction for the increasing sets. I checked the changed text through the references. For any edge of the merged face counted in Z, the corresponding primal tree edge has a neighbor of the hole as one endpoint and has a cut extending past radius 3r. Whether the neighbor is child or parent, the entire detached subtree lies in its past. Adding exterior dual roots bounds all the indicators at once. I checked the change in which root set contributes edge weights to the variance proof. All Green visits are still in a bounded domain, the cost of each piece can be estimated in a large reflecting box, and the zero set for Hardy contains both root sets, each having sufficient diameter. For the lower bound on the first moment, the Green identity uses ordinary walks and edge multiplicities. The two parts close to the hole are disjoint in first coordinate, including the last site up to one step. The part crossing the gap is forced above 4r and cannot be erased entirely. The tube estimate has fixed relative widths, uniformly bounded length in rescaled units and hence positive probability. This gives a uniform lower bound on the sum of single connection probabilities. Conditional Cauchy--Schwarz and the geometric bound on the waiting time in each dyadic range use no independence. The result concerns the comparison process alone. This does not contradict the upper estimate for a superlogarithmic number of comparison steps or imply an avalanche lower bound.

## Reference audit, 20 December 2026

I checked the single-source closure, conditional freshness and adaptive uniform-tree bijection in adaptive_frozen_hull_markov.tex, lines 33–171, and its inverse prefix application in Section 4. Earlier layers may meet a later past, but the exterior is induced and all of its parents stay in it. This permits skipping previously unburnt sites. A whole batch of additional sites is decided before it is queried. The earlier result provides the coupling for this particular growing strategy, which is sufficient. No joint identification for all possible strategies is used. The rate of growth estimate still requires the contact analysis. The argument and result above remain valid with the indicated citations. I reran the two-pass PDF build.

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
