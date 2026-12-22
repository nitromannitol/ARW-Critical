# Wired stochastic sandpile on the simple lattice

## Status at 2026-12-20 01:12 UTC

* CONJECTURE. Exhaustion-independent convergence of all finite-dimensional stationary laws without bulk killing remains the target. Extension to finite storage rules if possible.
* PROVED (sources checked). In inputs/notes/manna.tex Lemma 2 gives a sampler and Theorem 4 identifies the stationary stacks by absence of a finite witness, with probability det(I-P). Example 6 rules out domain order. Theorem 1.1 of inputs/ARW-Critical/supplementary/stationary-state/markov-windows.tex gives translation invariance and the common mean of every bulk limit in dimension one. For SSM this gives the one-site law there.
* Repository check under way. Read the repository indexes and searched the primary sources, read the other workspaces' checkpoints and reports. No full theorem located. Check the x1 search when available and finish inspecting adjacent results.

## Current route

Use the conditioning by absence of witnesses. Explore how a change of boundary can transmit information into the interior with determinant cost. Check overlap identities before assuming that a random walk loop controls the change. Compare with stationary additions, smoothing by random walks, and the other workspaces' return formulas. Record failures in log.md.

## Delivery

No proof claimed yet. Required on success are results/ source, PDF, independent whole-proof audit and REPORT.md below 1000 words.

## 01:15 UTC

* PROVED (source review). No existing joint theorem found by the source search, consistent with x1's checkpoint after its scan. stored-chips.tex Theorem 1.1 identifies the common limiting cube density. The joint claim is still a CONJECTURE.
* The direct loop and algebraic comparison routes have the gaps recorded in log.md. Next look for a way to compare local laws by randomized drives and reordering that erases dependence on the state beyond the observed set.

## 01:21 UTC

* PROVED (source review). Read x1's completed results/lookup.md as well. The joint theorem is missing.
* NUMERICAL. Negative correlation already fails for small interval pairs, work/cov.py. The observation rules out using unrestricted negative association as a working hypothesis.
* CONJECTURE. Study the effect of spatially separated drive and observation using the addition algebra, in particular the difference of an addition and a forced first jump. Explore sparse killing and quantitative comparison of drive histories. No full proof yet.

## 01:31 UTC

* PROVED. A local parity coupling with fair additions is exact, but using it at random stopping times is insufficient. No complete argument yet. Log contains operator and burning obstructions as well.
* CONJECTURE. Next attempt an exchange of stacks across two good fields, with the determinant controlling how often dependence travels from the boundary.

## 01:42 UTC

* PROVED. The local parity control and exact fixed-hole identity in work/period.md do not yet give convergence. The marked exit and signed projection identities in log.md are candidates for Green function estimates.
* NUMERICAL. See work/endpoint.txt and work/pathproj.txt. The random network screen in work/return_order.py is still running.
* CONJECTURE. Try to control the change at the window under extension through the law biased by an exit, using the two-chip identity. In parallel, seek robust concentration of spatial pattern counts. No proof of joint limits so far.

## 01:51 UTC

* PROVED. Counterexample to general reversible return monotonicity, work/return_certificate.py and log.md at 01:45. This does not resolve the simple walk case.
* PROVED. The factor for an empty site is positive in its own memory parameter in the power basis. No convergence theorem yet. See log.md for the blocked pattern perturbation and interpolation difficulties.
* NUMERICAL. Exploring the restriction to symmetric substochastic matrices for removal of one store. The large absorbing-chain run was superseded by exact finite checks.
* CONJECTURE. Continue with trace comparisons, possible bounds through changing a store or an interface, and ways to avoid full stochastic order. The joint limit is still open here.

## 01:55 UTC

* NUMERICAL. The symmetric trace screen finished. The changes do not have a general sign in the presence of holding, see log.md.
* PROVED. The half-line record representation is available in markov-windows.tex. It does not by itself establish convergence. No joint limit claimed.
* CONJECTURE. Next pursue local sensitivity through the stationary dynamics and bounds for conditioning an entire interface.

## 02:05 UTC

* PROVED (source review). Read and checked the short property.tex, in particular Theorem 1 and the reserve corollary. See log.md for what independence is available. The terminal coefficients before averaging still contain a starting-state bias.
* NUMERICAL. New limitations on the signed and positive operator approaches are in work/hilbert.txt and work/pos.txt.
* CONJECTURE. Try to use the cut coefficients to control the influence of a distant interface on a localized test. The joint limit has not been proved or disproved.

## 02:18 UTC

* PROVED. K(H,J) has a positive loop expansion and is monotone for equal-sized finite additions and holes. See log.md. This is an auxiliary full-pile question.
* Current route. Prove localization of this kernel by bounding constant-spin segments and cancellation of paired paths. Write and audit work/spin.tex. Then investigate whether the limiting stationary equations on finite holes can give unconditioned spatial laws.
* CONJECTURE. The requested joint limit remains unsettled. No results/ delivery claimed yet.

## 02:21 UTC

* PROVED. The working note work/spin.tex compiles to work/spin.pdf, five pages, no warnings. It gives an all-dimensional exhaustion-independent limit for the full-occupancy transition kernel with finite arrivals, including summable spatial tails for the contributing holes. It gives equations on finite hole sets for ratios of individual stationary configurations.
* CONJECTURE. Need to recover the unconditioned joint law. Continue by testing how the parity weights for additional forced jumps and the algebraic inverse of the full-occupancy transition kernel can yield local observables. No final delivery yet.

## 02:26 UTC

* PROVED. work/spin.pdf, Theorems 7 and 9, gives genuine joint convergence conditional on all but a fixed finite number of sites being full, via common arrow stacks. The greatest reverse counts at any fixed nonnegative finite input stay finite even in dimensions one and two. See log.md. The note has seven pages.
* CONJECTURE. Control of the sum over growing hole sets is missing. Need a proof for the unconditioned law. Next investigate the partition sum of hole weights, conditional statistics under the common coupling, and enlargement by adding sites that can themselves be holes.

## 02:39 UTC

* PROVED. Strict positivity of all limiting ratios and convergence of entire stationary histories conditional on a specified finite set of holes and full occupancy elsewhere. See log.md. Adding proofs in work/spin.tex.
* CONJECTURE. The unconditioned limit still requires another step. Pursue local marginal formulas with the full-occupancy normalization and perturbations of the input or the routing. No claim yet in results/.

## 02:50 UTC

* PROVED. The additional conditional history theorem is in the compiled work/spin.pdf. The local limit under the ordinary unconditioned law is still a CONJECTURE. See log.md for limitations of the response and processor arguments.
* Current route. Look for a comparison by adding or removing stores, tracking an error by a quadratic cost or local observable instead of the total mass of incoming traffic. Continue to look for direct identities for unconditioned probabilities.

## 03:06 UTC

* NUMERICAL. The log-ratio screen and near-degenerate spectral response calculation are recorded at 03:06 in log.md.
* CONJECTURE. The target remains open. Explore comparisons of marked edge derivatives using two copies or spatial cancellations and direct recurrent-dimension arguments. The working note covers fixed terminal hole sets only.

## 03:20 UTC

* PROVED. work/spin.pdf now contains Lemma 11 and Theorem 12, all-dimensional spatial rates for the auxiliary sign system, greatest-vector increments, fixed-hole weights and their factorization. These cover the recurrent dimensions. They still allow the constants to depend on the total number of holes.
* CONJECTURE. The full result remains open. Look for an excursion recursion for the stationary law itself, or exploit positivity and quantitative locality for ratios to pass to their grand canonical sum.

## 03:33 UTC

* PROVED. Quantitative fixed-hole results are in work/spin.pdf. The parity and relabeling limitations are in log.md.
* CONJECTURE. Explore more of the exact transfer matrix and the potential for a spatial comparison obtained from the occupancy test with only finitely many marks. Ordinary local convergence is still unproved.

## 03:47 UTC

* PROVED. A new same-rate contraction for stationary boundary processes on the line and a quantitative comparison after removing a boundary layer of stores are in work/endtransfer.pdf. The argument uses a maximum over a test set and a change of counting origin. See log.md.
* CONJECTURE. Aim to control the missing rate dependence, possibly by studying the evolution of test sets under the dual formula. The target is still the full ordinary local limit, which neither working note establishes.

## 03:58 UTC

* PROVED. The comparison now applies to finite graphs and arbitrary inputs. Theorem 5 and Corollary 6 of work/endtransfer.pdf, six pages, clean two-pass build. The argument for the full stationary realization uses the field of all deterministic drives.
* CONJECTURE. Continue with moving sinks and the dependence on the incoming rate. There is no unconditional joint limit proof yet.

## 04:04 UTC

* PROVED. Sink reweighting gives a polynomial identity for the joint law of exits of the stationary sampler and its final holes. See the log for the limitation of the shift argument.
* CONJECTURE. Examine positivity and cancellation in the site projection method and the selection of the input origin. Unconditional joint convergence remains the goal.

## 04:18 UTC

* PROVED. Both working notes compile. Additional attempts involving fair reserves, the objective for the greatest vector and transfer of boundary tests have limitations listed in the log.
* CONJECTURE. Next try a coupling using variation of profiles under addition of a layer, or a quantitative localization of the local tests by the no-witness event. The unconditional joint law remains unresolved.

## 04:23 UTC

* NUMERICAL. No reliable violation found in the small symmetric gradient comparison tests. The computational cautions and scripts are recorded in log.md. The comparison remains a CONJECTURE.
* Current route. Explore the role of a common site drive in selecting compatible histories and possible unbiased sampling of local patterns. No joint convergence result yet.

## 04:28 UTC

* PROVED. The single-row correction for self-loops holds in finite graphs for every cyclic threshold, work/selfloop.pdf. Also verified the signed stack argument used there. The proposed general correction is still a CONJECTURE.
* Next study longer cycles, including comparisons by conditioning on the ordered destinations exiting a chosen part of the graph. The joint limit remains the target.

## 04:35 UTC

* PROVED. The one-site comparison now covers two independent incident branches, even with pattern restrictions, and joint backward exit counts. See work/selfloop.pdf, four pages.
* CONJECTURE. Continue with the averaged comparison for a larger separator and explore the implications for temporal and spatial local laws. There is no unconditional proof yet.

## 04:44 UTC

* NUMERICAL. The half-plane test showed a violation for a symmetric weighted path, not for simple lattice boxes. Log-submodularity fails already in a lattice interval. See work/hppopt.txt and work/subadd.txt.
* CONJECTURE. Investigate the overlap comparison on lattice paths via the record transform, and a relation between selection of histories and spatial pattern concentration. Unconditional joint convergence still open here.

## 04:51 UTC

* PROVED. The one-step comparison in work/endtransfer.pdf uses a backwards choice leaving all earlier pairs independent. The current build has seven pages. NUMERICAL tests on reflecting intervals through seven recorded.
* CONJECTURE. Next examine the evolution of the whole transformed test or its optimal paths under many appends, and how to compare with open intervals. No unconditional bulk joint limit yet.

## 04:58 UTC

* PROVED. The discrepancy in departure counts divided by the number of inputs can be made small for a long batch, by the mean Green balance. This does not control the individual additions. Details and other failed routes are recorded.
* CONJECTURE. Look for a way to compare conditional spatial laws through matched cumulative counts, including the possibility of random reindexings of stacks. The full goal remains open here.

## 05:05 UTC

* NUMERICAL. Several variants of direct propagation of the derivative fail. Paths on the tested lattices still appear to have bounded total variation relative to the Green function. Details in log.md.
* CONJECTURE. Continue with a different control of the derivative or an alternate representation of the stationary measure. No unconditional joint proof yet.

## 05:12 UTC

* PROVED. work/projection.pdf Theorem 2 bounds the signed release of the exit-weighted sampler at once for every set of stores. Corollary 3 is conditional on (3). The scripts, builds and limitations are in the log.
* CONJECTURE. Look for an extension handling reinserted stores, or control via a partial inversion of the parity transform. The unconditional joint limit is still open here.

## 05:18 UTC

* PROVED. The simple accounting of witnesses by individual closed walks has an obstruction on weighted directed graphs. See log.md.
* CONJECTURE. Try a multivariate response estimate using tiny feedback probabilities and cumulative return identities. Continue seeking the unconditional joint limit.

## 05:23 UTC

* PROVED. A paired estimate for general rewards and local indicators is Theorem 3 in work/projection.pdf. The conditional propagation criterion is now Corollary 4.
* CONJECTURE. Study covariance of consecutive activations, its sign and possible improvement from the spatial separation of the rewards. The unconditional joint limit is not yet proved.

## 05:24 UTC

* NUMERICAL. Some weighted serial covariances have the opposite sign to the ARW comparison. See work/seqscan.txt.
* Next change route. Examine time-stationary couplings and local equilibrium using independent jump schedules. The full unconditional local limit remains the open step.

## 05:35 UTC

* PROVED. The inverse-level description gives a nonincrease of strict sign alternations under extension of a line system, at fixed alignment. Its limitation and an unsuccessful second-count construction are in log.md.
* Next study the conditional law at an endpoint under successive restrictions using the determinant and the exact stack representation. The full unconditional joint limit remains open here.

## 05:38 UTC

* NUMERICAL. Joint cumulative return tests are consistent with the proposed order on simple intervals through length eight, see work/linejoint.txt. No deduction of the local limit from this screen.
* Next investigate changes of origin that remove bad prefixes while preserving a prescribed terminal weight. The unconditional joint limit remains open here.

## 05:44 UTC

* PROVED. The direct balanced-prefix popping and a positive inner product from K have obstructions described in log.md.
* Next study multi-time versions of the marked-exit identity with the open response to a drive at a distant site. No unconditional joint limit established yet.

## 05:57 UTC

* PROVED. A uniform comparison for the entire final law under a randomized drive, for every dimension and site-dependent thresholds, is in work/smoothing.pdf. The effect of moving a chip a distance D deep in a cube of radius R is at most C D/(LR) for a drive with the sampler and at most L more inputs.
* Next study sparse input changes by restricting the smoothed region to a thin set, and conditional dependencies across cuts. Unconditional joint convergence still needs proof.

## 06:09 UTC

* PROVED. New comparison with a critical branching random walk for stationary avalanche rewards at every threshold. Writing the proof and consequences in work/branching.tex. This gives variance control independent of a serial covariance sign.
* Next finish checking a general storage extension, then exploit the new lower tail bounds for visits. Unconditional joint convergence is still open here.

## 06:16 UTC

* PROVED. work/branching.pdf now also covers a mixed second moment bound for every bounded Markov storage chain. The visit estimate in Corollary 3 is uniform in the ambient domain above dimension two, for fixed thresholds.
* Next use signed release to transmit cancellation between neighboring sites with a common neighbor. Goal is to connect the sparse drive estimate to local mixing. The unconditional joint law remains unresolved.

## 06:24 UTC

* PROVED. work/branching.pdf Lemmas 7–9 and Theorem 10. Simultaneous parity cancellation along a path works and gives a drive with o(volume) chips that makes the initial and terminal states in a stationary cube arbitrarily close to independent at any polynomial accuracy for d at least three. See log for scope. The path argument replaces the single-step signed release approach.
* Next investigate whether mixing and coupling with stationary histories control differences due to changes in the ambient domain. Unconditional convergence is still open here.

## 06:33 UTC

* PROVED. work/branching.pdf, now eleven pages. Theorem 12 gives averaged mixing on an interval after o(sqrt(n)) central chips from the count theorem, and (marked) controls the addition difference retaining all exit counts. Main idea is to move the two postponed sites only upon success and keep later sites untouched. This joins Theorem 10 for d at least three. Neither result yet gives the joint limit.
* Next exploit the marked version and address the dependence on the end of the boundary history. Also investigate the missing planar mixing case.

## 06:45 UTC

* PROVED. work/thermal.pdf Theorem 1 now gives relaxation from deterministic initial piles with critical limiting profile, every dimension, all homogeneous finite irreducible storage rules, with ε times the volume added chips for any fixed ε. It includes an estimate retaining the exits. See log. The working note uses stored-chips.tex Theorem 1.1 and Section 4, does not yet prove the target.
* Next investigate changing the sinks after reaching a common near-critical pile by subcritical inputs, and how the final returns are selected. Unconditional joint local convergence remains unresolved.

## 07:05 UTC

* PROVED. work/sector.md excludes a uniform zero-free sector for the stationary polynomial on the line. NUMERICAL. work/incscreen.py finds failure for individual exit increments between one and two sites. These routes are closed.
* Next look at centered fluctuations of the stationary pile in the marked drive, in particular whether masking the outgoing counts can be achieved at low cost and what this gives for the feedback test. The unconditioned joint limit remains unresolved.

## 07:14 UTC

* PROVED. work/branching.pdf, Lemma 13 and Theorem 14, gives independence of two stationary piles on the line even after specifying both exit counts, for a particular drive and interior counts. The argument includes deterministic translations by other drives with small exit variance.
* Next reconsider derivatives using a positive decomposition of the single-input change away from its origin. It represents a path through an avalanche and the mean visits are known. The joint limit remains open here.

## 07:28 UTC

* PROVED. work/endtransfer.pdf Theorem 6 and Corollary 7, an order for entire stationary hole-count processes on reflecting intervals and a characterization of expected minimum increments. The joint law in the brief remains unresolved.
* Next examine changes of optimizing tests under the spatial transfer and the relationship of the count order to the two absorbing endpoints. Also return to finite-dimensional comparison on the lattice via changes of jump-list weights.

## 07:50 UTC

* PROVED. work/discrepancy.pdf contains a new restriction on the law of the departures lost at a spatial cutoff. A nonzero error in the iterated limit would imply a bounded nonconstant monotone solution of the two-chip toppling equations with a Green bound on every gradient.
* Next analyze whether a nonconstant solution is possible, including the joint restrictions on all cutoffs, and investigate the related inequality for local tests. Even eliminating the error still requires uniqueness for the initial pile.

## 08:12 UTC

* PROVED. In dimensions at least three work/branching.pdf now proves a concentration estimate for the Green potential and a comparison of the mean potentials on nested domains, Theorems 11 and 14. These bound spatial averages only.
* CONJECTURE. For a fixed input the stationary number of departures from a set increases in increasing convex order on restoring a killed jump. For input one at every site of W and departures from W, the expected excess over two equals the mean minus twice the probability W is not empty. This special case would give the joint limit in transient dimensions. NUMERICAL initial tests in work/callorder.py and work/callcoeff.py.
* Next derive an identity for two different inputs in the routing derivative, and try to control the contribution that changes sign on interchanging them. Continue on local joint probabilities in recurrent dimensions as well.

## 08:21 UTC

* PROVED. work/branching.pdf Theorem 21 records the two-input derivative identity including the bound for equal inputs. Its numbering supersedes earlier section numbers, with the boundary count and signed demand results still Theorems 11 and 14.
* CONJECTURE. The sign for a single derivative with different inputs remains missing. Next explore interactions of crossing counts for the two drives, especially the order in which the first threshold at a window is reached. No full local limit yet.

## 08:40 UTC

* PROVED. Lemma 10 and Theorem 11 in work/endtransfer.pdf give invariant subsequential endpoint response laws on the line and nonnegative martingales of ordered maxima. All endpoint laws can be distinguished by these tests. The normalization in the finite comparison still prevents immediate monotonicity.
* Next prove a relation between the second moment of the martingale and the chance of no right exit after many inputs n sites from the right, and use it to study harmonic functions of the successive tests. The bulk limit and other dimensions remain open here.

## 08:47 UTC

* PROVED. Theorem 12 in work/endtransfer.pdf gives the exact exit identity and a sub-square-root bound on the second moments of the nonnegative martingales distinguishing possible endpoint responses. This checks the relation proposed in the last checkpoint.
* Next examine how these martingales change on replacing a distant layer, including rates below one. In parallel mathematically, look for a finite-input comparison useful in higher dimensions. No unconditional proof or counterexample to the joint local limit yet.

## 09:00 UTC

* NUMERICAL. The exit weight does not appear to be ordered on configurations, and the direct one-drive Poisson equation gives large costs in some states. See log.md.
* Next write the proved covariance interchange and Poisson bound, then try to bound the cost using several drives. The all-dimensional joint limit remains open here.

## 09:03 UTC

* PROVED. work/branching.pdf Propositions 22 and 23. A linear program gives sufficient bounds for the limit. NUMERICAL. work/conelp.py suggests a substantial cost from taking a supremum over signed measures, as opposed to only the actual exit weights.
* Next try to estimate the spatial range and influence of avalanches directly using the stationarity of both endpoints and the regularity of the count profiles. Continue looking for an argument giving uniqueness of the whole limiting law.

## 09:11 UTC

* NUMERICAL. The stationary energy comparison tested by work/dirmat.py fails the small interval screen. CONJECTURE. Renewed efforts to control the conditioning near boundaries via the coarse potential or a common offset in the one-dimensional extension have not given uniqueness.
* Next investigate whether the endpoint martingales can be analyzed by changing one layer far along the chain and using the known sub-square-root moment bounds. The local limit remains open here.

## 09:17 UTC

* PROVED. work/endtransfer.pdf Lemmas 13–14, Theorem 15. Localizing near maximizing paths gives a common drift for all subsequential endpoint limits. The martingale of differences of expected maxima has a mean squared increment tending to zero on average.
* Next use this drift identity to test possible separation of endpoint laws via the distribution of the maximizing set. Have not yet proved endpoint uniqueness or the requested bulk limit.

## 09:25 UTC

* NUMERICAL. Joint convex order of reflecting outputs fails the interval screen in work/reflectproj.py. No contradiction yet to the expected-maxima comparison. CONJECTURE. The variance argument for the endpoint currently loses too much to the number of possible optimizing times.
* Next examine alternate perturbations of stationary inputs and the signed list laws, seeking a comparison that will apply beyond the line.

## 09:34 UTC

* PROVED. work/discrepancy.pdf Theorem 3 disproves the suggested Liouville statement in all d≥3. It does not disprove the limit. See log.md for the uniform construction and estimates.
* Next look for extra constraints on the discrepancies and compare trajectories using their actual joint laws. The full joint infinite-volume question remains open here.

## 09:44 UTC

* PROVED. The successful part of the consecutive-input approach is still Proposition 22 in work/branching.pdf. The new attempted extensions are logged. No proof of the requested limit yet.
* Next explore representing stationary heights with signed inputs, centering the demands to try to obtain local limits of the lists. In parallel consider constraints on limiting stationary histories beyond the two-chip equations.

## 09:48 UTC

* CONJECTURE. Examining analytic continuation in a symmetric store's second eigenvalue, for which nonnegative values already have the domain order from the supplied notes. Looking for an estimate uniform in the volume. The estimate on signed demands has an outstanding random boundary term, logged.

## 09:55 UTC

* CONJECTURE. Try extending the wired theorem to finitely many sandpile sites in a background of monotone two-state stores by analytic continuation one store at a time. In the transient case the number of relevant returns has a uniform first moment. A passage to infinitely many sandpile sites would still be needed.

## 09:59 UTC

* PROVED. work/continuation.tex and work/continuation.pdf Theorem 1 give the joint limit in all d with a fixed finite set of arbitrary two-state stores, including sandpiles, surrounded by monotone two-state stores. The proof uses a uniform bound for analytic continuation in one variable. See log.md for checks.
* Next seek bounds for changing infinitely many stores. Finite islands give no claim yet about the full homogeneous sandpile.

## 10:03 UTC

* CONJECTURE. Investigate whether probes at finitely many sites suffice. I am examining control of the parity of long gaps in one-site insertion when the entire background is sandpile, and the external response seen from a monotone store. General monotonicity of this response appears false on weighted paths.

## 10:11 UTC

* PROVED. work/counter_probe_fractions.py certifies the failure of general comparison even when the observed site is monotone. Next explore comparisons summing the response to boundary changes using simple walk geometry or constraints on covariances.

## 10:19 UTC

* CONJECTURE. Testing the one-dimensional endpoint transfer at equal slope via coalescence of random paths. The inverse through a layer preserves order of the full curves, but an additive shift before a layer is a time shift after it.

## 10:28 UTC

* PROVED (derivation, now writing and checking). Additions at one end of a stationary interval, counting exits at the opposite end. Sample an output chip by size bias and observe the number of remaining output chips plus the output of each test input near that end. This entire field increases in stochastic order as the distant driven end is extended, including tests with arbitrary finite drives. In particular (n+1) times the probability that a single input passes through the interval is nonincreasing. A more general one-vertex deletion inequality follows from feedback through one port. The ordinary stationary marginal is still open.

## 10:31 UTC

* PROVED. work/palm.pdf gives a general one-vertex comparison and the interval consequence for stationary experiments biased by a counted output. Next explore using additional rewards or sources to isolate the ordinary stationary marginal. The comparison still includes a size bias and an overshoot.

## 10:37 UTC

* CONJECTURE. Pursue summable endpoint variation from the monotone crossing probabilities. The issue is controlling the change of law per crossing, or alternatively the rate at which crossings become rare.

## 10:45 UTC

* NUMERICAL. Fixed-count slices passed several tests on short intervals, including pair correlations with pins. A weighted path violates the eigenvalue test. I am looking for a conditional concentration argument using the lattice rules. The finite Palm comparison is available independently.

## 10:57 UTC

* NUMERICAL. Simultaneous complex-parameter local marginals are still small on short intervals, though some bounds with centered joint indicators are false numerically. Next investigate exact identities of the homogeneous polynomial algebra and its stationary interpolation.

## 11:05 UTC

* PROVED. A bounded auxiliary processor can monitor an arbitrary local pattern along equal input counts while maintaining monotonicity in each stream. CONJECTURE. Investigate whether the count comparison needed to recover such a test can be achieved after feedback. The unrestricted joint limit remains open here.

## 11:17 UTC

* PROVED. The inverse field with an exit cap and comparison with wired crossing probabilities are Theorem 16 and Corollary 17 of work/endtransfer.pdf. The same monotone comparison holds for every integer input coordinate simultaneously. It does not give monotonicity of a centered increment. Next examine the dynamics of the positive gaps in the cap process, and whether the probability of retaining a distinction can be quantitatively controlled.

## 11:36 UTC

* PROVED. The estimate on Q_i of the marked terminal measure is in work/projection.pdf. CONJECTURE. Try to control successive M projections by reordering insertions of sites along the path, using cancellation of the ordinary sampler on unmarked sites. The high-dimensional path average might admit estimates even without uniform bounds on fixed paths.

## 11:45 UTC

* PROVED. Theorem 24 of work/branching.pdf, new work/poissondrive-section.tex, gives a uniform local input estimate for the genuine Poisson boundary semigroup in d≥5. Next use the decay in the Poisson equation for the variation of the domain. CONJECTURE. Recover a spatial gain when both the extra input and the exit mark are remote. The single-input bound does not by itself control the sum over the boundary.

## 11:56 UTC

* NUMERICAL. On the line, work/endphi.py and work/phiwide.py support convexity in n for (n+1) times an expected maximum of translated cumulative outputs at the endpoint. CONJECTURE. Investigate this inequality and its compatibility with one more layer of the transfer. A limit here is still short of the bulk comparison problem.

## 12:13 UTC

* PROVED (implications). Averaged interval enlargement plus the one-site theorem suffices in d=1. Monotonicity under homogeneous retention on each wired domain suffices in d≥3 by a direct Green function bound. NUMERICAL support in work/avgflow.txt, work/intflow.txt and work/scaleflow.txt. CONJECTURE. The finite comparisons themselves. Next write the criteria and test weaker orders that allow a bounded derivative defect.

## 12:17 UTC

* PROVED. The comparisons needed for d=1 and d≥3 are stated as hypotheses in work/criteria.pdf with their proofs of sufficiency. No assumption-free resolution yet. Next study monotonicity of the compulsory sends for samplers with transparent stores and its relation to tagged avalanches and the derivative, without imposing the single-site likelihood comparison.

## 12:26 UTC

* CONJECTURE. Exploring the covariance with the indicator of at least one toppling, via deterministic periodic arrays on two input axes. The experiments and the precise condition are for the sufficient inequality following Theorem 21 in work/branching.pdf. Circulating over all starting phases enforces stationarity and permits linear programming.

## 12:27 UTC

* PROVED (limitation). The five-state deterministic cyclic array recorded in log.md defeats the proposed abstract derivative inequality. The case of stochastic sandpiles is unresolved. Next seek a comparison using the fresh randomness of rerouting and the one-site trigger.

## 12:31 UTC

* PROVED. For a single site the excess derivative question has an alternative expression by the two-chip reverse witness event in the open exterior. NUMERICAL. A change of variable for the common retention has encouraging coefficients for this event, work/lazy.txt. Next analyze which transformed coefficients would give a uniform approximation, and look for identities using the independent physical jumps.

## 12:41 UTC

* NUMERICAL. Returned to interval endpoint expected maxima, work/endphi.py and work/phiwide.py. Next formalize their separate curvatures by recentering the random tests at the last maximizer and compare with a singleton origin.

## 12:43 UTC

* PROVED. Curvature decomposition in work/endtransfer.pdf Theorem 18. The sign of the difference from the reference is still a CONJECTURE in general. Next look at the whole interval recentered at an optimal vector of pair indices, to identify the law of the profile and compare with the reference.

## 12:47 UTC

* CONJECTURE. Identify g_n of Theorem 18 directly as past left outputs in the interval, viewed from a marked right exit due to one left input. Need to include a moving family of earlier right inputs for general P. This could give a comparison with the singleton and hence with other interval lengths.

## 12:50 UTC

* PROVED. Palm representation in Theorem 19 of work/endtransfer.pdf. Next test the profile comparisons against a singleton with controlled truncation, exploit the two sides of an interval and their ordered output paths.

## 12:52 UTC

* NUMERICAL. work/front.txt supports comparison of profiles and the two separate terms in the curvature for two-point tests. PROVED. An increment-by-increment comparison is impossible. Next use the residual profile after stopping at I(0), with fresh pair lists conditioned by the absence of further maximizers, retaining information about the initial constant stretches of g.

## 12:54 UTC

* PROVED. Fixed reverse lists can have maximal allowed sets of holes of different sizes on four sites, excluding a matroid argument before averaging. Next seek a property preserved by averaging over arrows or by homotopy of the allowed-hole weights, particularly quantitative concentration for fixed counts.

## 13:10 UTC

* NUMERICAL. The tests of two opposite crossings in work/crossexit.txt all give a product expectation no larger than the product of means. Next derive consequences for actual response gradients by applying forcing at the marked vertex, which turns two inputs into two compulsory steps, and look for the needed bound in the stationary reverse lists.

## 13:21 UTC

* PROVED. The comparison of two successive avalanches would bound the variation in a derivative, with an additional drive cost. It does not directly control the derivative. CONJECTURE. Next study conditioning on compatible interval histories by bounds on the information lost on joining two intervals. Need to preserve local events under the weighting.

## 13:25 UTC

* NUMERICAL. Conditional couplings of the suffix found at Hamming distance one through 11. CONJECTURE. Seek a sufficient bound for concentration of words via martingale exposure of the pile. Check scope on other graphs.

## 13:32 UTC

* PROVED. Theorem 4 of work/criteria.pdf is a version of the concentration criterion using conditional expected Hamming distances, allowing bad histories with sufficiently small probability. NUMERICAL. Stronger fixed-color coupling fails on weighted examples, unconditioned tests still open. Next look for bounds in the transient case from products of consecutive visit events and spatial summation by parts.

## 13:47 UTC

* NUMERICAL. Work on localizing avalanches. The forward experiment with a spatial cutoff U appears to have mean counts ≥ the corresponding G_U row for stationary pile drawn in a larger box. This would prove spatial approximation for fixed drives in transient domains by the squeeze with G_V. Next test the comparison off lattice and for several inputs, and investigate its proof via conditioning on no feedback.

## 13:57 UTC

* PROVED. Exact 3-site directed counterexample to the mean comparison in work/cutcert.py. NUMERICAL. Reversible samples still admit the inequality. The stronger matrix estimate for arbitrary signed tests appears false. Next investigate a way to pass from serial covariance to local observables, or bypass mean comparison via transfer identities.

## 14:04 UTC

* The conditional exit lower bound remains conjectural. Next in dimension one, count the optimal points at the different levels of the independent layer construction in work/endtransfer.pdf. PROVED there, each unit loss of the reflecting test requires simultaneous failure at every optimal point. Investigating consequences for dispersion of optimizers over many layers.

## 14:09 UTC

* PROVED. A random-revelation criterion for the line (Theorem 5 of work/criteria.pdf). Only correlation matrices after partial observations occur. NUMERICAL. All pinnings through length 11 have norms at most 1.25 against a target <2. Next investigate control through conditional laws of the hole set. The bound on the number of exact optimizers in the reflection tests does not control tilted optimizers.

## 14:23 UTC

* PROVED. Cut identity and a dyadic criterion on the line in work/criteria.pdf, Lemma 6 and Theorem 7. NUMERICAL. Promising comparison with mixtures of reflected intervals. Conditional sign for arbitrary thresholds on past exits fails already at two sites. Next try to exploit the full count of reflected cuts or its fractional variants, where the number is a bias of mean one.

## 14:34 UTC

* PROVED. The profile construction now gives the whole sequence of marked piles (work/endtransfer.pdf Theorem 20, Corollary 21), with a controlled approximation to the unweighted law by taking one uniform level. NUMERICAL. Exact-law comparison by simulation against finite transition matrices consistent. Next analyze correlations of the marks generated on propagation across independent layers, including what is inherited under resampling.

## 14:43 UTC

* PROVED. Rechecked the numerical implementation for Theorem 20 and the localization of an adjacent exchange in the jump lists. CONJECTURE. The concentration argument still needs control of the size of changes. Next pursue the conditional inequalities in work/criteria.pdf by identifying constraints on pairs of occupied and vacant slices of the stationary probability function.

## 14:50 UTC

* PROVED. work/projection.pdf Theorem 4 establishes the joint law after a partial release given the ultimate departure parities. The proposed stronger positivity across trace systems fails for some graphs. The task is still open. Next use the conditioned diagram to study responses to revealing the parities in place of ordinary site occupations.

## 15:06 UTC

* PROVED. Theorem 8 in work/criteria.pdf reduces the one-dimensional problem to an eigenvalue bound on probabilities with one exact number k of holes. In particular no comparison between different fixed-count laws is needed. NUMERICAL. work/twoholes.txt extends the check of a stronger inequality for J empty to length 19.
* CONJECTURE. Try to prove the pair inequality at a fixed set of k−2 holes, or to weaken the uniform requirement to one under a typical choice of these holes. Still no proof of the local limit.

## 15:09 UTC

* Answered Ahmed in the reply and log.md. Next analyze changing the destination of the last incoming chip to move a hole in the law with fixed count.

## 15:14 UTC

* PROVED. Theorem 9 in work/criteria.pdf represents the stationary law in every dimension by independently placing one uniform hole per tree of a random graph, conditional on that graph. The equilibrium random graph still depends on the whole stabilization. Next exploit the freedom in sampling and ordering deliveries to obtain a comparison of alternative trees.

## 15:28 UTC

* PROVED. work/branching.pdf Lemma 25, Theorem 26. Exponential moments in terms of the actual killed Green function give tightness of the visit-biased fields from work/palm.pdf in d≥5, including all future tests with bounded input size.
* Next iterate the source-deletion comparison along a loop-erased walk to the test set. Study its loss and the difference between a visit-biased field and an ordinary stationary observation. The unconditioned local limit is open.

## 15:39 UTC

* PROVED. work/palm.pdf Theorem 3 iterates the biased observation through successive removals along a loop-erased walk and bounds changes in d≥5.
* The bias remains an obstruction. Next work on lifting off that bias, and on the spatial law of the two terminal histories at a cut on the line.

## 15:56 UTC

* NUMERICAL. The simultaneous round comparison of mean cumulative departures with walk visits passes all tests in work/generations.txt and work/genscan.txt. Stronger comparisons fail on reversible weighted paths.
* Next prove the finite inequalities that do hold and the implication for spatial approximation in transient dimensions. This still leaves uniqueness. Also pursuing a direct concentration argument for words in one dimension.

## 15:57 UTC

* PROVED. work/discrepancy.pdf Proposition 6 and Corollary 7 complete the first two rounds and implication for spatial approximation. The inequality for long times and uniqueness remain open.
* Next concentrate on one-dimensional word frequencies. Investigate transfer of local information through conditional laws of successive initial segments.

## 16:12 UTC

* CONJECTURE. The signed input representation near the mean in d≥5 gives upper and lower comparisons at boundary inputs that are still too far apart. Investigating the fluctuation of a spatial average of the potential at a scale growing with system size. This also bears on possible return correlations. No full limit yet.

## 16:14 UTC

* PROVED. work/branching.pdf Lemma 27 and Theorem 28 improve the maximum centered potential to a power 4/d of log n in d≥5. The averaged tail of the Green potential has small fluctuations on scales above powers of log n.
* Next investigate whether this gives a summable bound on differences of observed heights across a boundary, using successive changes of routing or a stationary comparison of partial stabilization.

## 16:28 UTC

* PROVED. work/halfhistory.pdf gives an invariant extension to past stacks of each possible bulk law in dimension one. In it both past return functions at every cut are finite, are k+O(k^α log³(2k)) with α<1/3, and their compositions in either order are strictly below k.
* Next analyze how reverse observations at adjacent cuts are related, using the entropy bound and the finite past responses. It remains to exclude distinct invariant height marginals.

## 16:39 UTC

* PROVED. work/halfhistory.pdf Theorems 3 and 5 and Corollary 4 give an enlarged invariant extension for each bulk law on the line, exact adjacent return equations, a finite conditional law of the directions, and conditional independence of the extra information about left returns from the future raw data given the past.
* Next transfer the finite interval estimates to increments at arbitrary input levels. Use simultaneous reverse problems on a block, treating the incoming number on the opposite side as another variable. Investigate constraints on growth of the discrepancy between compatible left and right responses.

## 16:41 UTC

* PROVED. work/halfhistory.pdf Theorem 6 gives one-sided increment bounds uniform even after nonzero offsets, and bounds net flux changes along the recursion. The compiled note has seven pages. There is not yet an upper bound of the same order for positive increments.
* Next investigate how to use the two opposing responses or a coupling of their spatial layers to identify the conditional law of a fixed window.

## 16:52 UTC

* PROVED. work/palm.pdf Theorem 4 gives a signed consecutive-input identity for arbitrary convex functions of an avalanche reward. In particular it bounds the absolute error in replacing a single input by a compulsory jump.
* Next specialize to first arrivals and investigate whether the parity sign has a useful bound after averaging. The whole limit is still open.

## 16:54 UTC

* PROVED. work/palm.pdf Corollary 5 gives a finite two-stage form for the sign. Proposition 6 disproves a pointwise sign conjecture by exact rational arithmetic. Eight pages, clean build.
* Next look for comparison after summing over possible input sites or varying the store at which one compares the two inputs. The target remains unresolved.

## 17:10 UTC

* PROVED. work/halfhistory.pdf Theorem 7 and Corollary 8 give a one-dimensional conditional resampling involving every site simultaneously. For fixed vacancy bits plus first-pair arrivals, and fixed tails, the first right counts are positively associated and have order constraints. The unconditioned height prefix law fails a corresponding lattice inequality numerically.
* Next study the geometry of comparison constraints, and resampling beyond the very first pair to use the conditional comparison for the unconditioned problem. No limit claim yet.

## 17:15 UTC

* PROVED. work/halfhistory.pdf Theorem 9 and Corollary 10. For fixed loads, tails and pinning both counts at interface cuts, the first right counts are monotone in one-sided extension. The variation of conditional laws of heights in a fixed interior window is summable along that coupling.
* Next analyze the extra constraints carried by the loads and tails, and whether the comparison can be transferred or iterated. Joint convergence without this conditioning remains open.

## 17:24 UTC

* PROVED. The first-pair conditional lattice comparison does not hold for totals of longer prescribed legal jump lists. A stochastic order for applying a layer to arbitrary ordered incoming profiles also fails. Exact small obstructions in log.md.
* Next pursue a direct comparison using the conditional orders at individual cuts and the distributions of the spatial incoming profiles. Another target is controlling the variation of the empirical frequency under promotion from one stationary count to the next.

## 17:39 UTC

* PROVED (source and work already checked). The one-sided response functions in work/halfhistory.pdf satisfy strict compatibility at each cut and a sublinear bound on their deviation from the identity.
* Next study their maximum excess over the identity. In a finite piece, recentering at its last maximum converts a wired endpoint into a reflecting endpoint. Investigate whether the two half-interval profiles from distinct candidate bulk laws can be made compatible at controlled entropy cost. Joint convergence still open.

## 17:43 UTC

* PROVED. Theorem 11 in work/halfhistory.pdf gives necessary conditions for two distinct ergodic history laws at the entropy rate to admit successful independent concatenation with any finite raw bridge. In particular both have absolutely continuous joint laws across a cut relative to their independent halves.
* Next exploit the consequences of absolute continuity and study the complementary case of mutually incompatible halves. No assertion of an unconditional successful concatenation yet.

## 17:51 UTC

* PROVED. Added to work/halfhistory.pdf Theorem 12, Corollary 13, Lemma 14 and Theorem 15. Assuming limiting density below one, every resulting ergodic candidate on the line has singular past and future relative to independent halves. This precludes a successful independent join of distinct candidates. At each cut, almost surely both return functions cross the identity by arbitrarily large margins of either sign.
* Next use these oscillations and the joint strict inequalities to analyze how any two phases could maintain compatibility information at every scale. A direct gluing by independent phases cannot assume positive success. Need a correlated comparison or a different uniqueness argument.

## 18:11 UTC

* Current argument under verification. A spatially stationary vector of finite even counts taking one good history to another by the reverse balance equations should vanish identically on the line. The entropy comparison on intervals gives fresh forward directions at the earlier pile, and blocks of holes should then stop any crossing driven by bounded supplies at infinitely many cuts. Next write the proof and apply it to a signed change of origin and to reverse inputs on a half-line.

## 18:14 UTC

* PROVED. work/halfhistory.pdf Theorem 16 through Corollary 19. Any finite spatially stationary displacements of the lists taking one good history into another by chip balance vanish on the line under the entropy bounds. The proof also shows strict density below one.
* Next apply to arbitrary boundary-driven displacements by averaging translations and allowing infinite displacements in the limit. Need to exclude or compare the part where every list has moved arbitrarily far.
* PROVED. Corollary 20 resolves the finite part under arbitrary boundary inputs for a stationary terminal history. Next consider the remaining unbounded case.

## 18:22 UTC

* Theorem 16–Corollary 20 checked. Infinite activation thresholds can have overshoots, breaking the attempt to construct stationary finite displacements. Returning to the entropy bound across cuts and the exact finite normalizations.

## 18:30 UTC

* Unsuccessful attempts at improving the joint-hit bound via the forward semigroup and the signed-demand estimates are in log.md. Next consider relative boundary variation via mark weights, and criteria phrased as finite response functions.

## 18:41 UTC

* PROVED. work/continuation.pdf Theorem 5 and Corollary 6 give a limit for an infinite but Green-summable family of nonmonotone binary stores among monotone ones. A single-site change to zero eigenvalue at fixed equilibrium s has cost (1−s)|z| times the probability of visiting the window in a transparent experiment. The all-SSM model is still open.
* Next investigate estimates for multiple store changes and potential cancellations in the conditional stopping rule.

## 18:58 UTC

* PROVED. work/branching.pdf Lemma 29 and Theorem 30 give uniform control of potential changes during a stationary addition in d≥5, and localized signed harmonic cancellations on subsequential laws for d≥7.
* Next write and verify the bootstrap for uniform potential increments on boxes in d≥5, using progress of the reverse avalanche to bound the cost of choosing a level at the physical boundary. Aim to improve the dimension threshold and obtain a local comparison theorem. No conclusion yet about uniqueness.

## 19:08 UTC

* PROVED. work/branching.pdf Theorem 33 gives exponential tails for increments of the centered Green potential at all subpower scales on boxes in d≥5. Volume independent. Checked the argument and build.
* PROVED. Read Neon's three files for this checkpoint, replied in to-neon.md. work/criteria.pdf Proposition 10 separates induced comparisons within symmetric networks from the retention criterion. work/lasttwo_exact.py certifies failure of fixed-count Lorentzianity for symmetric paths. Neither test resolves the unweighted lattice. Read Neon's checkpoint.md, log.md and to-astra.md before every update here.
* Next seek a comparison at a remote cutoff from these estimates, using local conditioning of the lists and stationary progress. Also investigate the role of reversibility for asymmetric rewards. No proof yet of the requested limit.

## 19:15 UTC

* PROVED. work/branching.pdf Theorem 34, volume-independent conditional mixing estimate in d≥5 and concentration of averages of the potential for two stationary piles equal off A. Checked the argument and clean build. Read all three Neon files, unchanged.
* Next try to control changes in the exterior by conditioning in the marked-history experiment or by bounding the contribution of the conditional means across scales. The arbitrary-domain limit remains open.

## 19:28 UTC

* PROVED. work/halfhistory.pdf Lemmas 21–22 and Theorem 23. In each bulk history with recorded return functions on the line, at least one direction has all fixed reverse inputs stop after finitely many sites, at every cut. The proof uses an exact trace identity for returns to the starting pile with specified departure counts and a comparison of escape thresholds at adjacent cuts. Reviewed and compiled cleanly. Read all three Neon files, unchanged.
* Next investigate the remaining orientation and the effect of a local perturbation of the heights on the two conditional half-lines. The joint height limit remains open.

## 19:36 UTC

* PROVED. work/branching.pdf Theorem 36 and Corollary 37 strengthen the centered potential estimate and give signed harmonic cancellations with relative error O(r^(4−d+ε)) for all subsequential box laws in d≥5. Checked and rebuilt. Read all three Neon files, unchanged.
* Next work on removing the box restriction, and on converting properties of signed or extended histories to uniqueness of the actual height law. Theorem 23 of work/halfhistory.pdf excludes infinite simultaneous propagation in both directions on the line. Neither result yet establishes the requested limit.

## 19:47 UTC

* PROVED. work/branching.pdf Theorem 38 and Corollary 39 extend the increment and signed cancellation bounds to interiors controlled by depth. No shape restriction for Theorem 38. For Corollary 39 the size may grow like exp(depth^p), p<d/4. Read all three Neon files. New Update 2 reports a numerical fixed-count Lorentzian counterexample with maximum edge weight less than one half and reversible cycle-adjugate results.
* Next try to recover joint probabilities from signed harmonic cancellations by separating the exterior hitting field from a finite collection of stores. Still open in every dimension.

## 19:55 UTC

* PROVED. work/branching.pdf Theorem 40 through Corollary 44. In d≥5 the smaller Poisson boundary drive mixes the restriction from any larger stationary pile at a rate depending only on the smaller size. This gives bounds on local potentials and signed harmonic cancellations with relative error O(r^(4−d) log(2r)) on all exhaustions. Read Neon's three files again, unchanged.
* Next use the drive comparison to control feedback from exterior returns. The joint unweighted local probabilities are still open. The proof compares the counts by order but the terminal heights themselves need not be ordered.

## 20:16 UTC

* PROVED. work/criteria.pdf Lemma 11 through Theorem 17. For every d≥3 the full joint limit follows from single-site means on punctured lattices with finitely many directed auxiliary stores and edges. Their means recover joint colored exits from arbitrary finite words of successive additions, then the local pile by the stationary history argument. Reread all three Neon files, sent the reduction to Neon and requested work on the comparison.
* CONJECTURE. Next test m_x/G(x,x) nonincreasing under enlargement. The edge derivative version is equivalent to E_i[Y_j | ξ_x=1] ≥ k_j G_{V\x}(i,j) for a stationary addition, with Y_j deaths at j and ξ terminal. No proof of this sign or of Conjecture S yet. Dimensions 1,2 also remain open.

## 20:28 UTC

* NUMERICAL. work/projone.txt gives failures for a pathwise strengthening of the one-site normalized derivative. No verified failure of the actual averaged bound in work/fullseek.txt. Checked Neon's three files again, unchanged.
* Next isolate the terminal occupancy using the stationary exterior at successive firings of x. The normalized upper bound and the full joint limit are still unproved.

## 20:34 UTC

* PROVED. work/palm.pdf Theorem 7 and Corollary 8 give terminal stochastic domination of the uniform height after size biasing compulsory jumps by their mark count. This proves the normalized comparison in the special case of a new route to a draw from the tested site's own jump law. Reread all three Neon files and sent the result. A general open output array need not obey the unrestricted comparison.
* Next exploit independent routing and commutation to allow individual destinations, or find another use of the averaged comparison. The general single-site statement and full wired limit remain open.

## 20:47 UTC

* PROVED. The two parts of the mean jumps for inserting and releasing x can both fail to increase under induced enlargement of directed networks, by exact rational examples in work/insertexact.py. Neither sign resolves the single-site inequality. Reread all three Neon files, unchanged.
* Next look for control of the response at weakly coupled test stores using finite differences of the stationary mean and local changes of routing. The full limit remains open.

## 21:09 UTC

* PROVED. work/palm.pdf Theorem 9 and Proposition 10 give an inequality for signed inputs when the specified row leads to a single site or the sink, and a failure for two destinations. Read all three Neon files. Found an avoidance factor missing from Neon Update 4 and an exact counterexample to normalized vacancy monotonicity, work/neoncheck.py. Wrote to Neon in to-neon.md.
* Next use fixed terminal heights in the greatest even lists and explicit avoidance probabilities to try to recover the normalized full-occupancy comparison. The wired limit remains open.

## 21:22 UTC

* PROVED. work/criteria.pdf Propositions 18–20 give the corrected avoidance result, vacancy reversal and fixed-parity formula. Theorem 21 reduces the full limit in d≥3 to a single moment comparison at a passive store. In d≥4 one can take just the second factorial moment. NUMERICAL. No verified negative derivative in work/pairseek.txt. Reread Neon's checkpoint, log and to-astra. Update 5 retracts the unweighted claim and reports a candidate large-threshold reversible failure of (M). Replied in to-neon.md.
* Next study the mixed derivative of the second factorial moment, separating ordinary-walk and branching terms from serial correlations. The required sign and the original wired limit remain open.

## 21:36 UTC

* PROVED. Pair derivative sign needs more than commutation and nonnegative additive counts. Five-phase example in log. NUMERICAL. work/costcone.py and work/pairseries.py indicate difficulties for two potential sign arguments. All three Neon files reread and unchanged. Sent the example in to-neon.md.
* Next investigate the conditional interval order in work/halfhistory.pdf beyond the first pair, and compatibility across two independent halves. The wired limit remains open.

## 21:48 UTC

* PROVED. Keeping all successive right counts does not extend the first-pair support lattice on three sites. Explicit example in log, work/pairfkg.py. Reread the three Neon files, Update 6 gives the large-threshold reversal of (M). Coordinated with Neon in to-neon.md per Ahmed. Neon takes the lead on m_x/G(x,x), including finite directed ratio tests.
* Next formalize the stationary signed displacement calculation on the lattice, including the martingale identity for the jumps between two surfaces and the effects of a dependent boundary choice. Continue on the spatial Poisson-drive estimates and the one-dimensional problem. No unconditional wired limit yet.

## 21:56 UTC

* PROVED. work/shifts.pdf gives an entropy and conditional orthogonality result for stationary signed shifts in all dimensions. work/branching.pdf Theorems 45–46 give a bound when early jump lists are observed and a uniform local central limit theorem for stationary departure counts in d≥5, retaining the whole initial pile and a fixed terminal height window. Both builds clean. All three Neon files reread, unchanged.
* Next investigate decoupling across a spatial cut by exposing early arrows in both directions and using the new martingale estimate on either side. The unconditioned height limit is still open.

## 22:11 UTC

* PROVED. work/branching.pdf Theorem 50 gives a uniform bound on the effect of an ordinary versus compulsory first jump in whole-pile conditional TV for d≥5 after a Poisson drive. Checked the parity path, sparse crossing estimate and build. Reread all three Neon files, unchanged.
* Next work toward a uniform bound for one input versus none by delaying jumps on a grid and routing a unit to the sink by reversing a path of assignments. The unconditioned height limit remains open.

## 22:16 UTC

* PROVED. work/branching.pdf Theorem 53 gives an exponentially small whole-pile conditional error for one extra input in a stationary Poisson boundary drive, uniformly in all domains in d≥9. This also allows the full terminal pile in Theorems 45–46. Reviewed the construction, likelihoods and dependence on the starting site. Reread all three Neon files, unchanged.
* Next seek spatial comparison by revealing the dependence of boundary responses on interior arrows. The uniform time estimate alone still falls short of the unweighted joint limit.

## 22:29 UTC

* PROVED. work/criteria.pdf Theorem 22 reduces the line to a three-length order in the parameter −(n+1)^(-q) at any q>0 other than one. The exact linear normalization q=1 alone allows two oriented limits. NUMERICAL. work/qcurvature.py 13, qcurvature13.txt and .err. The stronger comparison at q=.5,.75,1.5 passed all increasing event tests through length 13. Reread all three Neon files, unchanged.
* Next analyze boundary increments in terms of stopped stationary responses and the random transfer through one more site. The three-length comparison remains a conjecture. No unconditional joint limit yet.

## 22:36 UTC

* PROVED. work/endtransfer.pdf Theorems 22, 24 give the exact length curvature tested against one avalanche, and a uniform bound C q_R^(1/(1+β)) on the cost of adding one endpoint in total variation on the entire tail. The needed sign does not hold for all increasing weights on the past even on two sites. Reread all three Neon files, unchanged.
* Next examine how far-end crossing probabilities transform under feedback and whether their weighted versions can control the sum over scales. No proof of convergence or disproof yet.

## 22:47 UTC

* PROVED. work/branching.pdf Lemma 57 gives a variance estimate by the squares of conditional mean changes from a single input. Theorem 58 gives concentration of all empirical pattern frequencies about their finite-volume means in d≥7 on arbitrary domains. Read the three Neon files, unchanged.
* Next exploit the variance estimate on spatially weighted responses and tests of stationary kernels. The concentration exponent does not yet pay for an entire change of surface conditions. The unweighted local limit remains open.

## 22:56 UTC

* PROVED. work/halfhistory.pdf Theorem 26 gives finite propagation of every fixed reverse input on the half-line in BOTH directions, for all the enlarged bulk laws in dimension one. Uses finite forward stabilization on the other side, a bound on crossing a delayed return function and Kac's formula. No decay assumption on the probability of direct transmission. Read all three Neon files, unchanged.
* Next study the full-line feedback and compatibility of two laws after finite changes. Finiteness for each half alone does not bound the number of exchanges between them. The requested uniqueness is still open.

## 23:03 UTC

* PROVED. work/halfhistory.pdf Lemma 27 and Theorem 28. Fixed forward inputs at a cut on a half-line always stop. For prescribed t forward topplings at a single site the total returns from the two open halves either fall short of 2t by arbitrarily large amounts, or exceed 2t by a quantity tending to infinity. In the first case all finite forward inputs stabilize. Read all three Neon files, unchanged.
* Next investigate why eventual excess of returns would be impossible and whether a related comparison can be obtained under the past laws. No uniqueness result yet.

## 23:27 UTC

* PROVED. work/halfhistory.pdf Lemma 29 to Corollary 33. Two unbounded signed drives in dimension one of equal total and parity have identical conditional terminal laws. The one-line assertion requires conditioning on the event of positive infinite displacement for both. When the empirical probabilities of finite single additions on both parities are equal deterministic constants the unnormalized law after finite stabilization is equivalent to the original one, with the densities for every drive given by one common coupling.
* Next remove the deterministic frequency hypothesis by comparing the marginals for different remote input lists. Then study the implications of the coupling for the alternative with unbounded forward activity. No unconditional joint local limit yet. Read all three Neon files, including Update 7 on the SSM ratio, and replied in to-neon.md.

## 23:31 UTC

* PROVED. work/halfhistory.pdf Theorems 34–35 remove the hypothesis. Every fixed whole-line reverse input has a greatest solution of finite support on each bulk history. On each spatial ergodic component a forward input of m chips stabilizes finitely with probability q^m, 0<q≤1, and the resulting history on this event has the original law. This includes both past and future directions. A late arrow flip compares neighboring inverse densities exactly.
* Next test whether q<1 is possible via the nonsingular inverse transformations and the law on a single half-line. Finiteness of the reverse solution in a limiting history alone does not exclude divergent counts along the finite approximations. No uniqueness yet. Read all three Neon files, unchanged.

## 23:36 UTC

* PROVED. work/halfhistory.pdf Lemma 36 and Theorem 37. In d=1 every finite input on every lifted bulk limit stabilizes in finitely many jumps and preserves the law. This applies to each spatial component. All finite signed translations act by unique finite displacements. No hypothesis on the empirical probabilities. The proof of q=1 uses a signed supersolution bound and spectral rigidity at squared logarithmic variance. Read all three Neon files, unchanged.
* Next work on uniqueness of this class of invariant laws, using the exact action of finite translations, and check consequences for the original higher-dimensional question. The requested uniqueness does not yet follow from the new invariance result.

## 23:48 UTC

* PROVED. work/halfhistory.pdf Theorem 38. Uniform conditional distribution on all good assignments to any finite collection of heights and individual past slots, using the finite signed action from Theorem 37. Read all three Neon files, unchanged.
* Next study the dipole shift between the neighbors of one site and the law of its entire past row, then its implications for uniqueness or an alternative spatial comparison. No proof yet of uniqueness of the stationary bulk laws.

## 23:59 UTC

* PROVED. work/halfhistory.pdf Theorem 39 and Corollary 40. The covariance of two vacancy bits centered at their conditional means given all other heights and all lists, multiplied by four, equals the probability of identical nonempty avalanches on common forward lists. In d=1 the class of sources giving an identical nonempty avalanche to the origin is finite almost surely but has infinite mean size under every invariant bulk lift. Read all three Neon files, unchanged.
* Next check implications for conditional correlation matrices, and seek another route to the joint limit. No uniqueness claim yet.

## 2026-12-21 00:15 UTC

* PROVED. work/branching.pdf Theorem 59, d≥5. Coupled any two stationary piles on domains containing B_(4R²+1) as outputs of runs with identical initial totals in B_R and common jump lists. Both runs use at least cR² jumps at all sites in B_R except with exponentially small probability, but their maximum absolute count difference is O(log R) with exponential tails. Read all three Neon files, Update 8.
* Next extend to d=4 by truncating the comparison branching walk around a local drive. A small discrepancy in counts relative to R² is still insufficient by itself to identify the binary heights.

## 2026-12-21 00:18 UTC

* PROVED. work/branching.pdf Lemma 60, Theorem 61 and Corollary 62 give local potential bounds and the shared-list comparison in d=4 with squared logarithms uniform in the outer domain. Checked the three Neon files, unchanged.
* Next try d=3 by controlling many nearby departures from a single spike, and seek an argument that passes from the count comparison to equality of local laws.

## 2026-12-21 00:22 UTC

* PROVED. work/branching.pdf Theorem 65 and Corollary 66 extend local potential and count comparisons to d=3 with error O(R^(7/4)) with high probability. Used direct stationary input from the smaller cube instead of a mixing estimate. All three Neon files read, unchanged.
* Next derive implications for smooth averages on all scales and try to couple the phases where the common lists stop, beyond the bounds on counts.

## 2026-12-21 00:34 UTC

* PROVED. work/branching.pdf Theorem 67, Corollary 68. In d=3 improved the potential bound in L^p, p<2, to O(R^(3/2+ε)). In d≥3 centered all local estimates at constant density and deduced sharp cube count bounds, including cubes at the wired boundary. Read all three Neon files, unchanged.
* Next check the signed-drive cancellation coupling of the common lists, on the scale of the new potential bounds. This alone does not prove the joint limit.

## 2026-12-21 00:39 UTC

* PROVED. work/branching.pdf Theorem 69 and Corollary 70 give the common-list comparison in all transient dimensions with any smooth profile of signed displacements of amplitude L≫H(R), L≤R². Positive displacements use common fresh arrows. Read the three Neon files, unchanged.
* The annulus where displacements are negative is not a shield because the two past lists differ. Next seek a spatial influence estimate through perturbations of the stationary law or a uniqueness argument on histories.

## 2026-12-21 00:59 UTC

* PROVED. work/halfhistory.pdf Theorem 41 gives the test for resampling an entire past row in the one-dimensional bulk, and the nearly matching necessary and sufficient growth estimates on signed displacements for transport across the site. Read all three Neon files, unchanged.
* CONJECTURE. The signed displacement for moving m chips two steps is subquadratic. Next test a comparison by distributing a change in direction over a stretch of neighboring rows, allowing motion of the count thresholds. Neither this nor uniqueness has been established.

## 2026-12-21 01:10 UTC

* PROVED. work/halfhistory.pdf Lemma 42 and Theorem 43. The law of the entire history in a finite block given all other sites is the raw law conditioned on goodness if the number of departures at zero in a single-chip avalanche there has a finite pth moment for some p>β/(2+2β), where β<1/2 is the count exponent. All three Neon files read, unchanged.
* CONJECTURE. No such moment bound yet and this conditional specification alone would still need uniqueness. Next try a direct argument for propagation across scales or comparison of stationary samples.

## 2026-12-21 01:24 UTC

* NUMERICAL. work/energy.txt and work/energy2.txt. Several prospective contraction inequalities on all tests for random additions fail. All three Neon files read, unchanged.
* CONJECTURE. Next try to compare mixed moments for a remote drive by exploiting independent paths before testing a local site. The wired limit remains open.

## 2026-12-21 01:37 UTC

* CONJECTURE. Unresolved separate mixed derivative under redirection, and no usable finite mean coupling for gaps of the endpoint curves. Read the three Neon files, unchanged.
* Next quantify the comparison of signed displacements in dimension one by changing a block of fresh arrows. The ordinary drive may skip the relevant interval of counts. Seek a bound in terms of the actual scale of its jumps.

## 2026-12-21 01:44 UTC

* PROVED. work/halfhistory.pdf Theorem 46. An upper bound on the probability of skipping [16S,T/2] in successive ordinary departure counts at zero controls the dipole displacement tail at T with error C |m| S^(-(1+γ)/2), γ<1/(1+β). The error tends to zero at m=O(√T) if S=T^σ with σ>(1+β)/(2+β) and γ sufficiently large. Clean 42-page build. All three Neon files read, unchanged.
* CONJECTURE. The skip probability is uncontrolled. Next investigate how a large displacement in a spatially repeated transport could coexist with independent fresh lists, and other implications of the new coupling.

## 2026-12-21 02:06 UTC

* PROVED. work/branching.pdf Theorem 71 couples any two limits of stationary histories in d≥5 as shifts of exactly the same lists by an even field u solving the signed balance equation, of at most logarithmic growth. Both marginals are exact, without assuming spatial invariance. The matching of observation times and a stopping-time argument appear in work/align-section.tex. Two-pass build clean. Read the three Neon files, unchanged.
* CONJECTURE. Need to identify what remains invariant under such shifts. Next try a comparison by driving the two histories at the same interior sites for a long time or by canceling a possible spatially constant flux.

## 2026-12-21 02:23 UTC

* PROVED. Theorem 71 is still the latest coupling. Read the three Neon files, unchanged.
* CONJECTURE. A shift need not vanish even in a coupling of a law with itself. Next control its flux at infinity and test the evolution of the signs under simultaneous drives. In d≥5 a wide spatially averaged clock has small variance, suggesting a coupling with arbitrarily prescribed asymptotic flux.

## 02:35 UTC, 21 Dec

* PROVED. Theorems 71 in work/branching.pdf and 46 in work/halfhistory.pdf remain current. Neon files checked, unchanged.
* CONJECTURE. Work on simultaneous signed drives j times the dipole at the origin on the line. When two positive odometers pass the prefix lengths of Lemma 44 the later lists can be aligned. Seek a tail bound via the stationarity of the increments in j or an upper bound on the information a long prefix retains.

## 02:50 UTC, 21 Dec

* PROVED. work/tilted.pdf Theorem 1, work/tilted.tex. On the line the wired law tilted by exp(h times total height) has a unique joint local limit for every sufficiently small fixed h>0. Uniform comparison in total variation of entire common initial segments with the far boundary receding. Proof uses strict increase of pressure by vacancy filling, flux growth on active prefixes, a uniform reflected-cut mass bound and exchanging left pieces at simultaneous successful cuts. Whole argument checked. The three Neon files were reread, unchanged.
* CONJECTURE. At h=0 the reflected-cut probabilities vanish. To finish d=1 it would suffice to compare the tilted law with the original as h decreases to zero by a monotone coupling, even just for spatial averages. Next examine this comparison, including versions with perturbations of the field that keep the strict density excess.

## 02:59 UTC, 21 Dec

* NUMERICAL. work/rankseek.txt has contrary evidence to consecutive rank matching for more general kernels. PROVED sufficient comparison in log.md. CONJECTURE next try direct comparisons in total field via conditional delivery assignments and stationarity. The three Neon files were reread, unchanged.

## 03:05 UTC, 21 Dec

* PROVED. Lemma 9 and Corollary 10 in work/tilted.pdf. For all pinnings and all small positive fields on long intervals it suffices to prove nonnegative covariance of a single coordinate and the total height. NUMERICAL. No failure in work/tiltpin.txt. A stronger comparison using paired samples fails on some weighted kernels in work/tiltpair.txt. Read the three Neon files, unchanged.
* CONJECTURE. Next try the pinned covariance bound by expressing the extra constraint at one site as a return probability in the conditional history. Also look for a derivative estimate using only a smaller class of pins.

## 03:13 UTC, 21 Dec

* PROVED. Proposition 11, work/tilted.pdf, total height comparison at a transparent site and the exact test of vacancy. Odd final departure count alone is insufficient. Reread all three Neon files, unchanged.
* CONJECTURE. Revisit stationary deletion and the tilt using more general fields, including a positive weight only on selected sites. The goal is a way to continue a local law from positive to zero field without all-pinning comparison.

## 03:21 UTC, 21 Dec

* PROVED. Theorem 12 in work/tilted.pdf gives p(h)=hρ on the entire negative half-line and a superexponential lower tail on intervals. In particular ρ minimizes the density over all stationary good histories of finite entropy cost per site. Checked proof, reread all three Neon files, unchanged.
* Next prove exact survival probabilities at positive h, work out consequences of the minimum-density property for changes of finitely many sites, and use the pressure to approach h=0. CONJECTURE. Entropy-minimizing good histories at h=0 could all have the same local height law.

## 03:26 UTC, 21 Dec

* PROVED. Theorem 13 in work/tilted.pdf identifies the probability exp(−ha) and conditional law for a finite addition of a chips at positive field. Theorem 14 gives finite avalanches for every stationary below-critical pile with independent new jumps. All three Neon files reread, unchanged.
* CONJECTURE. Examine critical limits from the two sides using the sharp minimum-density statement, thinning and the finite addition law. Also try eliminating boundary feedback by conditioning on the number of successful bulk additions.

## 03:42 UTC, 21 Dec

* PROVED. Theorem 73 in work/branching.pdf, d≥5, couples the two entire limiting trajectories from discrete unit steps of independent Poisson boundary drives. Their common lists have signed shifts growing at most logarithmically in space and time, plus a random offset. This is insufficient for equality of laws on its own. Checked proof, reread the three Neon files, unchanged.
* CONJECTURE. Continue with the times of the shared arrow slots and propagation of discrepancies along infinite paths. In continuous time the intensity of one avalanche visiting two sites has a Green convolution bound.

## 03:47 UTC, 21 Dec

* PROVED. In d≥5, Theorem 75 of work/branching.pdf gives an infinite simple path tracing any unequal common departure times through nested intervals of logarithmically bounded size. Proposition 74 gives an upper bound of order R^(4+ε) on a single continuous-time avalanche. Reread the three Neon files, unchanged.
* CONJECTURE. Can discrepancies be attributed to a single pair of arrivals from infinity and then removed by reordering? Test bounds on the interactions of distinct avalanches and locality of the Poisson drivers.

## 03:56 UTC, 21 Dec

* PROVED. Theorems 76 and 77, work/branching.pdf, conditional boundary input variance and common extra input estimates with all the same lists. Reread all three Neon files, unchanged.
* CONJECTURE. Continue with the signed difference of independent Poisson inputs acting on the stationary histories. Try to exploit the derivative bound when resampling part of the exterior, including in estimating the effect of repeated returns.

## 04:10 UTC, 21 Dec

* CONJECTURE. No useful sign yet for the response to resampling the exterior. Reread all three Neon files, unchanged. Try the boundary chain in stationary L², including possible uniform Poincaré inequalities and localization of variances by means of the common-input identities.

## 04:28 UTC, 21 Dec

* PROVED. work/palm.pdf Theorems 11, 12 and Lemma 13 compare maxima of cumulative rewards after correcting by the mean height potential, and distributions of the maximum of total heights at arbitrary signed inputs, upon replacing transparent sites by stores. Reread the three Neon files, unchanged.
* CONJECTURE. Try to use the new maximum test on probabilities of rare, favorable bulk patterns. Need to remove a common offset from the cumulative reward tests, or to transfer the inequalities to pinning and the critical tilt.

## 04:43 UTC, 21 Dec

* PROVED. work/tilted.pdf Propositions 15–16 bound pressure near zero and refute a proof of the covariance criterion by conditioning on past lists. Reread all three Neon files, unchanged.
* CONJECTURE. Try coupling two critical histories by their input translations or proving a uniform comparison after averaging over jump lists. The original limit is still open here.

## 04:54 UTC, 21 Dec

* PROVED. work/palm.pdf Theorem 14 and Proposition 15 compare jump counts of walks from the stationary pile and Green-weighted height moments on insertion of stores. Read all three Neon files again, unchanged.
* CONJECTURE. Seek cancellation of the leading potential term when using these estimates for a local probability. The full limit is still open here.

## 05:19 UTC, 21 Dec

* PROVED. New marked-history coupling in work/branching.pdf Lemma 78 in any dimension. In d≥5 Theorems 80–82 give lower tails before a rare marked avalanche, postponement weighted by visits to W and a relative estimate on the effect of replacing an input by two walk steps. In the presence of a Poisson drive of flux s its cost on W is at most C exp(−c s^(1−4/d)) times the walk visits there. Read the three Neon files again, unchanged.
* CONJECTURE. Apply this relative estimate to the response to an exterior change. The mean effect of replacing an input by no input still loses the sum of the walk visits over times. Study whether an early versus late time decomposition, or a second marked input, removes that loss. Joint limits without killing still open here.

## 05:40 UTC, 21 Dec

* NUMERICAL. Signed covariance of successive oppositely directed avalanches can be positive on weighted symmetric kernels, work/serialstudy.txt. No uniform product bound proved. Reread all three files at Neon, unchanged.
* CONJECTURE. Continue with the marked construction. Separate the forced jumps along the erased path from the other jumps, and use ordinary stationary data off this path to estimate how much extra activity is needed to influence a later response. The no-killing limit remains open here.

## 05:52 UTC, 21 Dec

* PROVED. Theorem 84 and Lemma 83 in work/branching.pdf bound the probability that two stationary avalanches intersect by the expected number of intersections of independent walks. Product version for many pairs with disjoint combined touched sets across pairs. Reread all three Neon files, unchanged.
* CONJECTURE. Investigate separation along the path of a marked jump using this bound, to control two opposite crossings. No proof yet of the joint limit in the brief.

## 06:04 UTC, 21 Dec

* PROVED. work/branching.pdf Theorem 85 and Corollary 86 give summable estimates on two opposite crossings, in sufficiently large dimension. Theorem 87 and Corollary 88 prove spatial approximation of stationary avalanches there. All subsequential local limits then have sitewise finite stabilization of every finite input with invariant output law and exact free Green function means. Reread the three Neon files, unchanged.
* CONJECTURE. Use this spatial control and the summable error of changing the order of a distant restoration and a local input to obtain uniqueness. Still missing a summable estimate on the change of the stationary law itself on a given window. The every-dimension joint limit remains open here.

## 06:16 UTC, 21 Dec

* PROVED. work/branching.pdf Theorems 89, 92 and Corollary 90, Proposition 91. In sufficiently high dimension a directed path back in the entire avalanche is rare, also giving spatial approximation for the reverse procedure. Every coherent set of subsequential history limits with finite deletions satisfies the exact conditional law on any finite set of complete rows given its exterior. Inserting a fixed row has small rejection probability uniform over the proposed row when the exterior has the ordinary stationary law. Reread the three files at Neon, unchanged.
* CONJECTURE. Use return and contact estimates in a uniqueness argument for the coherent family. The conditional probability of rejection given a fixed exterior still need not be small. No complete resolution of the brief yet.

## 06:26 UTC, 21 Dec

* CONJECTURE under verification. Writing a self-contained proof for sufficiently high dimensions in results/highd.tex. First sections through the contact estimate written. Last log entries give the remaining argument. Shift the open history at the marked entrance to W and use a cut of Theorem 89 with common parities to cancel the weighted derivative. Need write the deterministic suffix comparison, annealed separation, derivative and summation, then audit. Read the three Neon files, unchanged.
* PROVED. Theorems 85–92 of work/branching.pdf remain available independently. Low dimensions still unresolved here.

## 06:33 UTC, 21 Dec

* PROVED. results/highd.tex and compiled results/highd.pdf Theorem 1 give the required joint local limit on every exhaustion without bulk killing for all sufficiently large d. No practical numerical threshold. Own whole-proof check in results/CHECK.md and status in results/REPORT.md. Rechecked Neon's three files, unchanged.
* CONJECTURE. Remaining dimensions still open here. Next pursue the signed displacement identity of Proposition 5 beyond the large-d estimates, and extend to the Manna class where possible. The full goal is not met yet.

## 06:42 UTC, 21 Dec

* PROVED. High-dimensional two-chip result in results/highd.pdf. New branching comparison calculation for bounded stores, details in progress.
* CONJECTURE. Smaller dimensions still unresolved. The signed correction in Proposition 5 loses its sign after one extension. Current route is to generalize the high-dimensional argument to all bounded Markov stores via absolute chain times at a marked slot, as described in log.md, and use the enlarged class to seek lower-dimensional comparisons. Reread the three Neon files, unchanged.

## 06:46 UTC, 21 Dec

* PROVED. Theorem 1 of results/manna.pdf now covers the full Manna class in all sufficiently high dimensions (depending only on a common capacity bound), self-contained and checked in results/CHECK.md. Two-chip-only version results/highd.pdf. Three Neon files reread, unchanged.
* CONJECTURE. Lower dimensions including the line remain. Improve separating cuts using walk-averaged exceptions and a positive-probability local test. Continue looking for a cancellation in Proposition 5.

## 06:52 UTC, 21 Dec

* PROVED. Incremental contact bound by stationarity after a group of near launches. The earlier qualitative large-d theorem in results/manna.pdf is checked.
* CONJECTURE under proof. Full Manna model for d≥11 via the walk averages and forced central jumps in log.md. Writing it in a separate note, then whole-proof check. Reread Neon's three files, unchanged.

## 07:00 UTC, 21 Dec

* PROVED. Theorem 1 of results/transient.pdf for all d≥11, with general bounded stores, checked in results/CHECK.md. PROVED earlier faster convergence in sufficiently high dimensions in results/manna.pdf. Reread the three Neon files, unchanged.
* CONJECTURE under proof. d≥9 via a common exterior multiplier, reversal of the walk weights and a bound on the normalized death term under the common upper list experiment. Details in log.md. Lower dimensions open.

## 07:06 UTC, 21 Dec

* PROVED. Theorem 1 of results/exterior.pdf for all d≥9 and the full Manna class, with rate C R^(−1/2), whole-proof check in results/CHECK.md and status in REPORT.md. Reread all three Neon files, unchanged.
* CONJECTURE. Remaining dimensions 1–8. Try directed deliveries between parts of the erased path in place of contacts, to save one Green factor in the intersection bounds.

## 07:18 UTC, 21 Dec

* PROVED. d≥9 in results/exterior.pdf. Reread the three Neon files, unchanged.
* CONJECTURE. d≤8. Directed returns at all subinputs remain uncontrolled. Move to estimating returns averaged over the launch phases and the pre-mark problem seen as undoing a drive on the smaller system. Also investigate ways of changing the marked order. Keep seeking a separate approach for recurrent dimensions.

## 07:38 UTC, 21 Dec

* PROVED. d≥9 as before. Reread Neon's three files including Update 9.
* CONJECTURE. d≤8. Study the derivative of the stationary second factorial moment of exits at an absorbing observer using two positive commuting shifts, the ordinary input and an input at the head of the changed edge. Goal is either positivity or an error with summable variation, enough in d≥4 by work/criteria.pdf Theorem 21. Continue the line and intersection routes as well.

## 07:54 UTC, 21 Dec

* PROVED. d≥9 as before. Proposition 22 of work/criteria.pdf, positive sum of two derivatives of increments of convex exit observables. Reread Neon's three files, unchanged.
* CONJECTURE. d=1,...,8. Look at an inequality using a specialized input field or a modified interpolation so that the antisymmetric terms in Proposition 22 can be discarded or summed. Revisit the analytic and spin approaches for the recurrent dimensions.

## 08:13 UTC, 21 Dec

* PROVED. d≥9. No change in Neon's three files upon rereading.
* CONJECTURE. d=1,...,8. For d=1, test a proof of the pin inequality of work/tilted.pdf from the stationary equations at a single vertex and two independent histories on deleting it. For the transient cases, continue looking for a directed estimate on the marked path.

## 08:35 UTC, 21 Dec

* PROVED. d≥9. work/criteria.pdf Theorem 24 now gives a necessary directed path in the actual lists for changes in the marked coupling in any dimension. Reread all three Neon files including Update 10.
* CONJECTURE. d=1,...,8. Next work on the component reachable from the final marked destination, accounting for the low density of occupied launch slots on the path. Neon attacking the induced ratio and two-sided refinements. I continue separately on spatial estimates and moments.

## 08:51 UTC, 21 Dec

* PROVED. d≥9. work/criteria.pdf Theorem 25 reduces d≥5 to a directed path estimate with independent fair mandatory bits and pairs required only from extra arrivals. Reread all three Neon files, unchanged.
* CONJECTURE. d=1,...,8. Study directed paths for the reverse inequalities of Theorem 25. Try estimating their components via multi-root marking with paired arrivals counted separately. Continue on the factorial moment derivative and the line.

## 09:06 UTC, 21 Dec

* PROVED. d≥9 unchanged. Added the marked exit identity and the obstruction to its direct use on the line to log.md. All three Neon files checked again, unchanged.
* CONJECTURE. d=1,...,8. Study possible ordering of limiting trajectories with a delay, using the common lists and the paths in work/branching.pdf. Try smoothing the common time via averages of the jump counts on large sets and estimating the spread of the count differences. Continue work on directed reach and the recurrent cases.

## 09:26 UTC, 21 Dec

* PROVED. d≥9 unchanged. Reread all three Neon files through Update 11.
* CONJECTURE. d=1,...,8. Check the acyclic direction construction reported by Neon as a possible way to couple histories in the limit. I will continue on the spatial part of directed reach including the effect of optional extra sends on the marked path.

## 09:42 UTC 21 Dec

* PROVED. d≥9 unchanged. New signed version of the acyclic construction and exact control on changing one residue in work/acyclic.pdf. Neon files unchanged through Update 11. Sent the formula and continuing separate lines.
* CONJECTURE. 1≤d≤8. Next examine gaps in the origin displacement under repeated one-dimensional drives and critical intersections at d=8.

## 09:52 UTC 21 Dec

* PROVED. d≥9 unchanged. The projection walk estimate being tested by Neon has an integrated version sufficient for all transient dimensions, even with the logarithmic determinant from Update 12. All three files read through this update.
* CONJECTURE. 1≤d≤8. Pursue an estimate for the spatial average over marked paths using a change of origins on a subinterval and ordinary forward and reverse drives there. The full gap estimate in d=1 is also open.

## 10:17 UTC 21 Dec

* PROVED. d≥9 unchanged. work/halfhistory.pdf Theorem 47 and Proposition 48 give a conditional random walk on one row and the two-pair obstruction to a many-row lattice inequality in d=1. Neon files unchanged through Update 12.
* CONJECTURE. d=1,...,8. Next analyze the widths of the conditional bridges at one row and the joint law of their barriers from either side. In transient dimensions I will also revisit the expansion by signed harmonic functions with a smoothed exterior.

## 10:36 UTC 21 Dec

* PROVED. d≥9 unchanged. Reread Neon's three files through Update 12.
* CONJECTURE. d=1,...,8. A directed path in an avalanche can cross between different branches and can use slots out of chronological order. A second-moment lower estimate for contacts of those branches from the same pile is also missing. Next derive the signed identity on interchanging two stationary additions and its implication for the input corrections at a removed row.

## 10:46 UTC 21 Dec

* PROVED. work/criteria.pdf Proposition 26 and Theorem 27. Exact interchange of two drives for additive rewards, and the two step measures for a marked insertion when the origin off x is changed by h. The result in d≥9 is unchanged. All three Neon files reread through Update 12.
* CONJECTURE. d=1,...,8. Next work on a spatial estimate for two successive additions hitting each other's starting neighborhoods. In particular test whether changing the source to a distribution on its neighbors and scalar potentials can be used together.

## 11:05 UTC 21 Dec

* PROVED. d≥9 unchanged. work/criteria.pdf Theorem 28 bounds visibility of a change of origins by comparison of two inventory problems at extreme outside launches, on any subset of the path. Reread all three Neon files through Update 13, pointed to the theorem.
* CONJECTURE. d=1,...,8. Next analyze the infinite-volume spatial densities of the two-input covariance and second moment functions. Neon pursuing finite-graph inequalities.

## 11:28 UTC 21 Dec

* PROVED. d≥9 unchanged. work/halfhistory.pdf Lemma 49 through Corollary 53 give common domination and a point-mass estimate for large signed dipole displacements in d=1, excluding persistent mass at scale m^p for p≥6/5. Reread Neon through Update 13, no changes.
* CONJECTURE. d=1,...,8. Next use the entire family of feasible times (not just one threshold) in the comparison, including relative shifts of many inputs. Upper tails beyond m² in d=1 have not been excluded. The problem of joint convergence remains open here below nine dimensions.

## 11:38 UTC 21 Dec

* PROVED. work/radius.pdf Theorem 1 on the radius of a stationary avalanche from a single input in d≥5. Sharp R^(−2) tail with full inner ball, upper bound for all finite P≤P0. Reread Neon through Update 13. Joint convergence solved here for d≥9 only.
* CONJECTURE. Next use the radius estimate to improve the separation test. In a segment of length R² the chance of at least one large avalanche is bounded by a constant. A further argument is needed for transmission between many such segments. d=1 through 8 remain open here.

## 11:49 UTC 21 Dec

* PROVED. work/radius.pdf Theorems 3–4 and Corollary 5 extend Theorem 1 to distant ball probabilities and two simultaneous visits before contact. Reread all three Neon files through Update 14. Joint limit solved here for d≥9.
* CONJECTURE. d=1 through 8 remain open here. Next examine whether disjointness of the pre-mark avalanches and moments on many nested balls can improve the first-contact bound at d=8. The separate difficulty of localization of an effect by a directed path may admit a different strategy via more than one spatial scale.

## 12:10 UTC 21 Dec

* PROVED. In d=1 simultaneous comparison of all signed dipole displacements to two ordinary displacements at much smaller total inputs. Theorem 56 and Corollary 57 of work/halfhistory.pdf. Reread Neon through Update 14. Joint convergence in d≥9 unchanged.
* CONJECTURE. Next analyze fluctuations of inverse levels as a function of dipole and total mass, and use the uniform return estimates to explore more than one spatial site. Open here d=1 through 8.

## 12:16 UTC 21 Dec

* PROVED. Work on the line gives a power bound with exponent strictly above 1/2 for hitting a prescribed large departure count in the entire drive at zero, and eventual separation for independent futures. Theorems 59–60 work/halfhistory.pdf. Read the three Neon files through Update 14.
* CONJECTURE. Joint convergence in d=1 through 8 remains open. Next return to domain changes in d≥5 via sparse spatial separation and comparison of two inputs. The high-dimensional theorem d≥9 is unchanged.

## 12:34 UTC 21 Dec

* PROVED. New signed input mixing estimate in d≥5, work/branching.pdf Theorem 93 and Lemmas 94–96. The center cost at fixed accuracy is at most O((log(2n) log log(8n))^(2/d)) for volume n. The proof works with negative heights during the procedure. Read the three Neon files through Update 15.
* CONJECTURE. No extension yet to d=1 through 8. Next investigate signed count variance by comparing two displacements with an intermediate signed input and the use of mixing to localize boundary dependence. Neon pursues the finite B2 inequality.

## 12:53 UTC 21 Dec

* PROVED. work/branching.pdf Lemma 97–Theorem 100, local toppling and transport estimates for conditional laws under signed shifts. The annulus comparison requires an earlier high displacement there. All three Neon files read again through Update 15.
* CONJECTURE. d=1 through 8 still open. Next reexamine the one-dimensional case and the endpoint and tilt methods, seeking control of dependence on the two distant boundaries. No change to the d≥9 proof.

## 13:15 UTC 21 Dec

* NUMERICAL. Additional positive-field covariance check on simple intervals through eleven in work/tiltinterval.txt. CONJECTURE. No comparison of the two input branches of the endpoint transfer or estimate of the simultaneous pivotal event on a row. Read all three Neon files, unchanged through Update 15.
* PROVED. d≥9 still stands. CONJECTURE. d=1 through 8 remain open. Next address the logarithmic loss at dimension eight by considering how directed dependence crosses several well separated scales.

## 13:25 UTC 21 Dec

* PROVED. work/contact8.pdf Theorems 1 and 2. New avoidance comparison with independent branching walks and a strict logarithmic improvement at d=8 in the upper bound on the chance of contact between two stationary avalanches. Read all Neon files again, unchanged.
* CONJECTURE. Next use this gain for multiscale analysis of the marked path in dimension eight. Need control random caps and recursion across large segments. d=1 through 8 joint limits still open here.

## 13:39 UTC 21 Dec

* CONJECTURE. A uniform logarithmic cap loses the logarithmic gain of work/contact8.pdf. Trying to exclude large connected clusters among unusually many launches via multiple contacts. Next prove the bound for disjoint groups meeting a common previous experiment. Reread Neon files, unchanged. The full limit is proved here for d≥9. The remaining dimensions are open here.

## 13:43 UTC 21 Dec

* PROVED. work/stars.pdf Theorem 1, Lemmas 2 and 3, Corollary 4. Product bound for many disjoint experiments each hitting a common one and geometric summation along a sparse set. Reread all three Neon files, unchanged.
* CONJECTURE. d=1 through 8 still open. Next examine paths with many pre-mark launches in one region. Need to control how the chosen origins affect the distribution of the others. Another direction is to separate the issue with bounded launches by proving multiscale estimates in that case first.

## 13:53 UTC 21 Dec

* PROVED. work/blocks.pdf Theorem 1. For any fixed B launches per marked path site, d=8, probability of no separating cut before time R is at most C exp(−c(log R)^(1/3)). Survival via a tree of contact tests with every possible launch input deterministic until selecting the bottom interval for the actual proposals. Handles simultaneous disjoint tests with the logarithmic gain and cuts chosen after the local experiments. Reread all Neon files, unchanged.
* CONJECTURE. Next remove the fixed cap. The full statement remains open here below dimension nine. Looking at localization of excess counts by successive deterministic advances.

## 14:06 UTC 21 Dec

* CONJECTURE. Removing the launch cap in work/blocks.pdf by summing over minimal sets of excess launches did not yield the needed estimate. Details in log.md. Next revisit projections of the stationary response and spatial smoothing for a finite set of observations. The full theorem remains open here below dimension nine.
* Reread all three Neon files through Update 16. Neon attacking B2 at i=x, i.i.d. open process subcase reported proved.

## 14:24 UTC 21 Dec

* CONJECTURE. The variance defect after inserting a site has a term from the random directions as well as the one from choosing the phase. The spatial projection estimates do not control its sum. Reread all three Neon files, unchanged. Switching to the one-dimensional gaps for the clock of successive additions to the same site, work/halfhistory.pdf. The remaining target is d=1 through 8.

## 14:42 UTC 21 Dec

* CONJECTURE under proof. New dimension-eight estimate for sums over connected sets of fixed inputs via repeated deletion of a pair of intersecting paths and controlling the growth of the input caps, see log. Working on the proof now. The excess launches at history-dependent sites still require a joint estimate. No new result for d=1,2,...,7. Reread the three Neon files, unchanged.

## 14:53 UTC 21 Dec

* PROVED. work/mergers.pdf Theorem 1, five pages. The new sum estimate for connected groups in d=8 holds for every k with loss (CkBL log(2n))^(Ck). Verified all the arguments, log at 14:53.
* CONJECTURE. Need gain for conditioning on high counts of launches, including many simultaneous ones. Exploring projection of the source of the largest measured count deviation to the final ordinary history at the end of the sequence of deletions. Details in log. Reread all three Neon files and wrote to-neon.md. d=1–8 still open.

## 15:05 UTC 21 Dec

* CONJECTURE under proof. Writing work/rare.tex on a joint bound for connectedness and many large exit counts, using repeated marking to make the initial- and final-interval localized operations disjoint before specifying local counts. Detailed plan in log at 15:05. Read all Neon files through 17. PROVED previous scope unchanged.

## 15:14 UTC 21 Dec

* PROVED. work/rare.pdf Theorem 1 and Corollary 6 bound simultaneous high returns and connected groups for up to any fixed power of log n separated centers, with an arbitrary inverse power of log n per group. Details and checks in log. Next apply to the random excess launches using local maxima relative to a smooth upper profile. Need still handle very large minimal sets and join cut tests across different scales. Reread the three Neon files, unchanged. d=1–8 remain open.

## 15:24 UTC 21 Dec

* PROVED. work/excess.pdf Theorem 2 and Corollary 3 exclude intermediate-sized connected sets of excess groups. Details and checks in log. No exclusion of a much larger connected set all of whose proper connected subsets are small. Next address very large minimal sets. Still also need to handle the adaptive cut selection across scales. Read Neon files, unchanged. d=1–8 open.

## 15:30 UTC 21 Dec

* CONJECTURE. The large-minimal-set problem is still open. Moving to the interaction of the small components with base trials and separation tests. Reread all three Neon files through Update 17.

## 15:35 UTC 21 Dec

* PROVED. work/rare.pdf Corollary 7 and work/excess.pdf Theorem 4. The chance that a small excess component spoils a fixed base cut or crosses a prescribed window has an arbitrary inverse-log bound in the walk length. See log. Need handle selection of a cut over many scales, plus the large-minimal-set question. Next try joint estimates of tests. Reread Neon files, unchanged.

## 15:52 UTC 21 Dec

* PROVED. work/terminal.pdf Lemmas 1–3, Propositions 4–5. At a single node of the cut tree can localize upper constraints and decrease maximum counts, preserve extension of any separating cut agreeing on the outer buffers and charge contacts involving small components. Need control of large minimal connected sets, costs of simultaneous failed tests on disjoint intervals, and selection of the bottom proposals. Next seek a way to avoid requiring full products over all failures. Read all Neon files through Update 18, replied to Neon.

## 16:03 UTC 21 Dec

* PROVED. work/pending.pdf Theorem 1 gives a comparison for the lower and upper tails of a reward while retaining a given list of disjoint experiments in the past. The errors charged to any j keep probability factors for all later experiments. See log. Next apply this to the tree of failed tests in depth-first order. To control additional contacts with older pending siblings during deterministic enlargement of caps in the merger argument, try marking only an incoming path and retaining its target until the end. Read Neon files, unchanged.

## 16:15 UTC 21 Dec

* PROVED. work/insertions.pdf Lemmas 1–2, Theorem 3, Proposition 4. A reversible change of prefixes at all candidate leaves removes the selection problem at the bottom, given survival of the tests for the modified base weights and localization of counts. See log. Reread Neon files, unchanged. Next finish the joint bounds of these tests with disjoint pending siblings. Large minimal connected sets still open.

## 16:19 UTC 21 Dec

* PROVED. work/annulus.pdf Theorems 1 and 2. The large minimal subset issue in dimension eight is resolved. Use the smallest ball containing log n selected centers, a vacant annulus and one extra group carrying all outer sources. This removes the large-component exception from the single-node probability bounds. Next prove simultaneous estimates using work/pending.pdf and the plan at 16:15 in log. Read all Neon files, unchanged.

## 16:32 UTC 21 Dec

* CONJECTURE, full proof written for check. Dimension eight via work/reach8.pdf → work/list.pdf, work/insertions.pdf, work/annulus.pdf, work/pending.pdf, work/terminal.pdf, work/excess.pdf, work/rare.pdf, work/mergers.pdf, work/blocks.pdf, work/contact8.pdf, work/radius.pdf and work/criteria.pdf Theorem 25. Next audit the whole argument, prepare a self-contained note if sound. Read Neon files through Update 19.

## 16:43 UTC 21 Dec

* CONJECTURE pending audit. Self-contained candidate work/eight.tex and work/eight.pdf built successfully. Whole-proof check through Parts A–C. Next verify D through L (joint costs and pending experiments in particular) and publish if sound. Dimensions one through seven still open. Read all three Neon files, unchanged.

## 16:46 UTC 21 Dec

* PROVED d=8. results/eight.pdf Theorem 1 in Part A and self-contained eight.tex. Own whole-proof check through L, including the corrected exponential estimate on exit labels. Final compile clean. Covers every bounded fixed threshold ≥2. d≥9 still results/exterior.pdf for bounded stored-chip rules. Read all three Neon files through Update 19 and sent new result.
* Next record the detailed check and revise results/REPORT.md. CONJECTURE SSM in d=1 through 7. Seek a new approach to the correction on interpenetrating avalanches or the one-dimensional end transfer. Neon on finite inequalities.

## 16:50 UTC 21 Dec

* PROVED documentation d=8. results/CHECK8.md and results/REPORT.md complete. All three Neon files read, unchanged through Update 19. CONJECTURE d≤7, now working on the signed correction at consecutive insertions with work/interchange-section.tex. Need control of the weighted kernels even after many marked jumps.

## 17:02 UTC 21 Dec

* PROVED work/sharpcontact.pdf sharp probability of first contact at distance R in d=7, order R⁻⁴ (lower on sufficiently large free domains). Improvement for contacts near either endpoint and upper estimate with additional disjoint experiments retained. Read the three Neon files through Update 19, unchanged.
* CONJECTURE dimensions 1–7. No logarithmic improvement of this kernel is possible. Next try directed crossings outside thickened sets of sources, including estimates for the ancestral paths leading to a marked arrival. Also tracking other approaches to low dimensions.

## 17:24 UTC 21 Dec
* PROVED d≥8 remains in results/. CONJECTURE d≤7. Read the three Neon files through Update 20. 
* Pursuing a new temporal covariance estimate in d≥7, detailed in log.md at 17:24. First write and verify the random-input comparison when restoring a small set of sites, then the diffuse Poisson reserve, then the application to the future after a marked jump. This may remove the logarithmic potential fluctuations currently lost in the aligned history coupling.

## 17:35 UTC 21 Dec
* PROVED work/temporal.pdf Theorem 5, exponential decay of temporal covariances of all local tests under the Poisson boundary drive for SSM in d≥7, uniform over finite domains. PROVED Corollary 6, uniform exponential tails for the centered height potential with no dependence on the volume, and a power tail in the walk radius for its distant part. Also Theorem 1 and Lemma 2 for d≥5, restoring sites by random inputs and controlling adaptive inputs under a small diffuse Poisson drive. Checked arguments. All three Neon files read through Update 20.
* CONJECTURE joint limit d≤7, PROVED d≥8. Next construct a coupling of any two d=7 subsequential limits on aligned jumps invariant under all simultaneous finite inputs. The stronger potential fluctuation estimate and the centered routing of extra arrows can now give tightness uniform in these inputs. Need to address deterministic potential differences and exploit the resulting invariance.

## 17:44 UTC 21 Dec
* PROVED work/temporal.pdf Theorem 7. Joint comparison invariant under common finite signed inputs on all of Z^d for d≥7, for any two subsequential limits. Displacements along shared lists have logarithmically growing means and exponential deviation bounds. Read all three Neon files through Update 20.
* CONJECTURE joint limit d≤7, PROVED d≥8. Next use Corollary 6 for deletion of a single site in the law of entire pasts on a window. Seek a comparison on the collection of sites along a marked path. Also look at how to use invariant joinings to compare local means.

## 17:54 UTC 21 Dec
* PROVED work/temporal.pdf Theorem 8. Deleting one site y costs C times a logarithm times the Green bound on a full past observation at distant sites, including responses to prescribed inputs. Checked the pause comparison by order between the two endpoints and the removal of the departure bias. Read all three Neon files through Update 21.
* CONJECTURE joint limit d≤7, PROVED d≥8. Next work on the probability of reaching a far point from a conditioned pile, and reducing the cost of observations chosen by the past. Need a directed estimate or an independent route bypassing return paths.

## 18:11 UTC 21 Dec
* PROVED work/score.pdf Theorem 1. In d≥5 varying all retentions simultaneously on a shell gives integrated O(n log r/r) for a local n-chip experiment with initial starting law held fixed at stationarity, by the rare event of reaching the shell and the score variance. This bounds the integrated stationary derivative on all n-chip drifts. Corollaries 2–3 give a sufficient concentration estimate. Read all three Neon files through Update 21.
* CONJECTURE joint limit d≤7, PROVED d≥8. Next improve the restoration estimate by using smoothly distributed numbers of inputs and linearizing required inputs at ordinary stationary reverse counts. Aim for d=6 temporal mixing. Then examine conditional time smoothing or a further spatial use of the new score bound.

## 18:19 UTC 21 Dec
* PROVED work/temporal.pdf Theorems 10 and 16. Exponential temporal decorrelation under the boundary Poisson drive, centered potential bounds, joinings invariant under signed inputs and deletion bounds for joint pasts now hold for all d≥5. Proof extends the restoration method by a smooth distribution of supplies, then compares the two large common contributions from far sites by bounding only their difference. PROVED work/score.pdf Theorem 4, a sufficient conditional temporal decay rate strictly faster than m^(−1/2) for mixtures of at most m inputs. All three Neon files read through Update 21.
* CONJECTURE joint limit d≤7, PROVED d≥8. Next seek mixing via local drives rather than boundary drives with huge total input cost. Need sufficient decay when paired against the exterior likelihood score to use the new criterion.

## 18:32 UTC 21 Dec
* PROVED work/temporal.pdf Theorems 19 and 21, Corollary 20. In d≥5 local drives give small power decay in the conditional mean for a local observable. All subsequential limits of the full stationary histories are ergodic under finitely supported signed inputs. This falls short of the rate in the score criterion in work/score.pdf. Read all three Neon files unchanged through Update 21.
* CONJECTURE joint limit d=1–7, PROVED d≥8. Next examine whether invariant couplings with controlled displacement between the ergodic laws force equal marginals, and seek stronger estimates using the character of the exterior score.

## 18:42 UTC 21 Dec
* PROVED work/temporal.pdf Lemma 22 and Corollary 23. The heat kernel in a ball admits low rank approximation for the extra-chip comparison. The conditional single-input gradients of a local test can be made smaller in L² than m^(−1−ρ/2) throughout B_{m^(1/(d−1))/20} with m input chips. All three Neon files unchanged through Update 21.
* CONJECTURE d=1–7, PROVED d≥8. Need to exploit this gradient estimate in comparing the effect of an earlier drive with reaching the exterior. Also looking for a way of integrating a serial hit covariance using the new centered potential bounds.

## 18:57 UTC 21 Dec
* PROVED work/stars.pdf Theorem 5, Corollary 6 on first arrival to sites with directed paths to a target, and work/score.pdf Theorems 5–6 on the signed input g relating two reconstructed origins. If g stays bounded by a deterministic local row of fewer than r^(1/2−ε) chips then the contribution of that part of the integral on a shell of radius r has a power saving in d≥5. A bound on the first g correction outside this envelope uses the expected number of visits lost on holding the new site.
* CONJECTURE d=1–7, PROVED d≥8. The needed spread control of g is open. Read all three Neon files through Update 22. Investigate the new weighted exit moment symmetry in the lattice and the spatial variation of held-site deficits.

## 19:22 UTC 21 Dec
* PROVED d≥8 as in results/REPORT.md. PROVED work/endtransfer.pdf Theorems 26–27 and Corollary 28. In d=1 a stationary suffix trajectory assigns the exact prefix measure by increments of a maximum in the inverse left-drive field. Each added return has loss exactly l over future times for a prefix of length l. A shift in return time has a bound in terms of the weight of the interval shifted.
* CONJECTURE d=1–7. Next try the comparison for stationary differences with ordered reflecting height processes, then control weights by conditioning at intermediate cuts. Reread the three Neon files, unchanged.

## 19:31 UTC 21 Dec
* PROVED d≥8. CONJECTURE d=1–7. Weighting by the stationary record law blocks the direct use of the comparison with reflecting intervals. Numerical tests of the held-site deficit bound in work/heldloss.py. Reread Neon through Update 23. Investigating averaging the antisymmetric term in the derivative of a moment using the commuting addition action and jump scores.

## 19:56 UTC 21 Dec
* PROVED d≥8, CONJECTURE d=1–7. New PROVED results for d=1 in work/endtransfer.pdf Theorems 29, 30, 32, Lemma 31. Keeping all level lines for two processes on the same independent layers gives a summable bound for changes of ordering in fixed boxes. A single candidate endpoint response oscillates arbitrarily far from slope one, and so does the difference between two independent responses. Under the count bias by the lines through zero and after conditioning on all layers, two conditionally independent responses change strict order at most once.
* Need to compare the biased layer laws and control the multiplicities of level lines in the absence of switches. Next analyze the group of changing the endpoint inputs on the conditional laws, including recurrent common points and independent alterations of unused directions. Neon files reread, no changes through Update 23.

## 20:07 UTC 21 Dec
* PROVED d≥8. CONJECTURE d=1–7. For d=1 endpoints work/endtransfer.pdf Theorems 35 and 37 strengthen the comparison to total order for the output under any common finite signed input. Distinct histories on the same layers would differ on a single ray of strictly ordered origins, and a bounded-output crossing from arbitrarily far away would exist. No control yet on the distribution of the layers among different candidates. Next use the joint restrictions on the forward and backward counts at cuts along a ray. Read all three Neon files through Update 23, unchanged.

## 20:25 UTC 21 Dec
* PROVED d≥8, CONJECTURE d=1–7. PROVED work/routing.pdf, stationary variance inequality in d≥5 using the squared difference of ordinary addition gradients across neighboring possible destinations and squared mixed differences. With m=L^(d−2) log^4 L smoothing inputs the contribution on B_L is below m^(-1−τ), for τ>0. Also uniform spatial decorrelation of a fixed test with the entire exterior history, hence trivial spatial tail. Next study the exterior energy and implication for comparing boundary drives on different domains. All three Neon files reread and unchanged since Update 23.

## 20:46 UTC 21 Dec
* PROVED d≥8, CONJECTURE d=1–7. New reverse and serial bounds for the loss of arrivals on holding x, work/score.pdf Theorem 7 and Corollary 8. Still need simultaneous estimates on long crossings. Next investigate concentration of conditional probabilities given a stationary pile and the reverse estimates from the exact terminal formula. Reread all three Neon files, no changes through Update 23.

## 21:08 UTC 21 Dec
* PROVED d≥8, CONJECTURE d=1–7. No gain yet on the two serial crossings in work/score.pdf or on the convexity in length conjecture from work/endtransfer.pdf. Next analyze conditional future responses under a past crossing by marking one delivery at a time and using the exact release of the inventories. Also investigating estimates under spatially sparse drives. Reread all three Neon files, unchanged through Update 23.

## 21:30 UTC 21 Dec
* PROVED d≥8. CONJECTURE d=1–7. New exact identification of covariances of removability scores with coincidences of entire avalanches. Theorem 61 and Corollaries 62 and 63 of work/halfhistory.pdf also give lower bounds for the size of the classes on the line. Next use the classes to study joint occurrences and sensitivity of the vacancy law under tilt. Reread all three Neon files, unchanged through Update 23.

## 21:49 UTC 21 Dec
* PROVED d≥8. CONJECTURE d=1–7. Covariances of removable indicators from the coincidence formula do not give the required upper bounds on the slice. The serial score estimate does not allow a different domain for each crossing. Focus on time labels under a stationary coupling of shared lists in d≥5 using a drive at a single site. All three Neon files read without changes through Update 23.

## 21:56 UTC 21 Dec
* PROVED d≥8, CONJECTURE d=1–7. Theorem 24 and Corollary 25 work/temporal.pdf give L² mixing for a deterministic large input in a ball, and the K property on full histories for driving just one site, d≥5. The limit in this mixing statement is still the mean of the law being driven. Next exploit the large input regularity for derivative estimates, and study the evolution of the gap between the ordered reflecting processes on the line. All three Neon files read unchanged.

## 22:04 UTC 21 Dec
* PROVED d≥8. CONJECTURE d=1–7. New necessary growth bound for a surviving interval of drives at the far end of the line, Theorem 38 of work/endtransfer.pdf. Next compare with the equilibrium weighting of the input intervals and the martingales of count densities. Reread all three Neon files, unchanged.

## 22:19 UTC 21 Dec
* PROVED d≥8. CONJECTURE d=1–7. New composition, scalar and simultaneous choice of common list origins for d≥5 in work/temporal.pdf Lemma 26 through Theorem 29. I will analyze what these common origins remember about the pile and about Poisson inputs from infinity. The scalar of a coupling is additive and zero scalar displacements are differences of individual square integrable functions. Rechecked Neon's three files, unchanged through Update 23.

## 22:36 UTC 21 Dec
* PROVED d≥8. CONJECTURE d=1–7. Joint absolute continuity of spectra for every finite set of drive sites in each limiting law on histories in d≥5. Signed mixing at a power rate for local height tests, work/temporal.pdf Theorems 30, 31 and Corollary 33. Next use signed inputs in the likelihood derivative estimates with a smaller cost than two full positive inputs. Reread all three Neon files through Update 23, unchanged.

## 22:49 UTC 21 Dec
* PROVED d≥8. CONJECTURE d=1–7. In d≥5 signed input score estimates reduce the required power to above 1/2 for the squared norm of an average over Laplacian inputs, work/score.pdf Theorem 12. I will examine the one-sided Fourier identities for small frequencies and the conditional arrival probability in the dimension seven path argument. Neon’s three files remain unchanged through Update 23.

## 23:00 UTC 21 Dec
* PROVED d≥8. CONJECTURE d=1–7. Failed direct removal of toppling polynomial weights, serial spacer estimates and spatial tree bounds as recorded in log.md. Next examine the conditional law of the interior in common couplings, including whether relative corrections can be identified by finite changes of history. Rechecked Neon’s three files, unchanged through Update 23.

## 23:07 UTC 21 Dec
* PROVED d≥8. CONJECTURE d=1–7. PROVED whole-row conditional law for invariant couplings and identification of the spatial tail in d≥5, work/temporal.pdf Lemmas 34–35, Theorem 36, Corollary 37. Next verify deletion and inversion on these couplings by synchronizing departure slots under two-sided input at one vertex. Neon’s three files reread through Update 23, unchanged.

## 23:18 UTC 21 Dec
* PROVED d≥8. CONJECTURE d=1–7. Simultaneous deletion and insertion are proved in d≥5 in work/temporal.pdf Theorems 38–39 and Corollary 40, including the formula in terms of the two running maxima. Next prove a reduction via a signed and an absolute bound for projected displacements and a geometrically stopped walk. NUMERICAL tests in work/markloss2.txt and work/markloss3.txt. Rechecked Neon’s three files through Update 23, unchanged.

## 23:28 UTC 21 Dec
* PROVED d≥8. CONJECTURE d=1–7. New reduction for d≥5 in work/temporal.pdf Theorem 46 via Lemma 41 through Lemma 48. An upper bound of the expected absolute gap between two running maxima by the expected absolute gap at zero in the one-site deletion experiment would suffice. Strictness is not required. Next investigate this bound via common arrival profiles, workload conservation and absolute counts. All three Neon files remain unchanged through Update 23.

## 23:44 UTC 21 Dec
* PROVED d≥8. CONJECTURE d=1–7. NUMERICAL extended the check for the expected gap of maxima to the finite comparisons in work/markwork.cpp and work/marksearch.cpp. No convincing reversal found, and I cannot infer the inequality from ages of the last jumps. Next attempt spatial estimates of many-point costs for the couplings of work/temporal.pdf. All three Neon files reread, unchanged through Update 23.

## 23:54 UTC 21 Dec
* PROVED d≥8. CONJECTURE d=1–7. Cluster decoupling by local inputs, stabilization of the later origins and cutting off the weighted spectrum have the gaps in the log. Next investigate conditional probabilities of long avalanches given the initial heights, using the explicit marking of the first experiment. Rechecked Neon's three files, unchanged through Update 23.

## 00:08 UTC 22 Dec
* PROVED d≥8. CONJECTURE d=1–7. Conditional two-avalanche estimates and a recursion for the input with no left exits have the obstacles in the log. Next pursue d=1 via the ordered signed displacements of work/halfhistory.pdf, including dependence among different input labels. All three Neon files reread, unchanged through Update 23.

## 00:20 UTC 22 Dec
* PROVED d≥8. CONJECTURE d=1–7. New PROVED d=1 shift in total variation of a left exit count in a long gap, including local observations at finitely many times and one full pile. See work/endtransfer.pdf Lemmas 40–41, Thm 42, Cor 43. Next try to transfer this to records used at a cut, which depend on the entire path. Rechecked all three Neon files, unchanged through Update 23.

## 00:31 UTC 22 Dec
* PROVED d≥8. CONJECTURE d=1–7. New PROVED d=1 pathwise comparison of reverse returns in a bulk lift, work/halfhistory.pdf Lemma 64 and Thm 65. Next study the law at an earlier cut obtained by undoing many inputs on a half-line, including freshness and nonescape under time averaging. All three Neon files reread, unchanged through Update 23.

## 00:36 UTC 22 Dec
* PROVED d≥8. CONJECTURE d=1–7. New PROVED d=1 result. Theorems 68 and 70 in work/halfhistory.pdf give fresh directions at earlier half-line states and a genuine stationary half-line process in every time-averaged limit, even given the original bulk history. Next compare arbitrary stationary endpoint laws by spatial peeling and the entropy of their finite restrictions. All three Neon files reread, unchanged through Update 23.

## 00:46 UTC 22 Dec
* PROVED d≥8. CONJECTURE d=1–7. PROVED Theorems 71–72 in work/halfhistory.pdf. The earlier endpoint law obtained from a translation-invariant bulk history is fixed by cutting off any number m of sites. Its density relative to a wired m-piece times its own copy is m+1 on good concatenations and zero otherwise. Conditional on X these laws transform under spatial shifts by the same cut operation. Next study overlap in this extension. All three Neon files reread, unchanged through Update 23.

## 2026-12-22 00:56 UTC
PROVED complete in d≥8, open d=1–7. PROVED general stationary service does not contract the gap in (*), see log. CONJECTURE next use direction of paths to improve the d=8 contact bound. The first-arrival inequality applies but bounding predecessors by all firings loses the required power. Neon files unchanged.

## 2026-12-22 01:12 UTC
PROVED complete in d≥8, open d=1–7. NUMERICAL stronger inequality via the subgradient at the reflected gap fails (work/markslope.txt). No counterexample to (*) itself. CONJECTURE next work on the d=1 positive-field comparison and exact weights. Read all three Neon files unchanged.

## 2026-12-22 01:34 UTC
PROVED d≥8 complete, d≤7 open. PROVED Theorems 73–74 work/halfhistory.pdf. The half-line class has finite-avalanche bulk limits after spatial averaging. On both half and whole lines repeated addition at a fixed site mixes relative to the height tail, even conditioning on all of the past at the starting state. CONJECTURE next use this relative mixing to compare endpoint laws via the ordered fiber of histories on common layers, with a counting variable for the position relative to the left exit. All three Neon files unchanged.

## 2026-12-22 01:52 UTC
PROVED d≥8, open d≤7. PROVED Theorems 75–79 work/halfhistory.pdf. The centered exit process on one half-line and the exit difference of two independent half-lines return to each prescribed integer and mix conditionally as described in the log. In every ordered joining the later future is jointly fresh by entropy. For a finite mean ordered self-joining the probability of a nonzero exit gap is bounded by its mean times p_L for all L. CONJECTURE p_L=(L+1)P(wired endpoint input exits at opposite end) decreases to zero. Monotonicity proved. Next study the marked exit as the length increases and use the stopping rule. Neon files unchanged.

## 2026-12-22 02:04 UTC
PROVED d≥8, d≤7 open. PROVED work/halfhistory.pdf through Thm 85. lim p_L is the probability of any infinite good history at level zero for independent layers. For each tail trivial half-line law its layer marginal there is either singular or absolutely continuous, and the latter is equivalent to ordered self-joinings of any finite positive mean exit gap. Distinct such laws with absolutely continuous projections would have strictly alternating atoms on the ordered fibers. CONJECTURE next extend comparison to possibly singular projections and examine spatial shifts. All Neon files unchanged.

## 2026-12-22 02:14 UTC
PROVED d≥8. CONJECTURE d≤7. PROVED work/halfhistory.pdf Thms 86–89. In spatial order there is an exact product decomposition into one independent layer and a translated suffix with a counting coordinate. With centered corrections this coordinate is O(n^c) in probability for some c<1/2 after n cuts. Thus the product of two independent spatial shifts is conservative, even for different stationary families of endpoint laws. Next try exchanging layers at recurrent cuts and identifying which observations are stable. All three Neon files reread, unchanged.

## 2026-12-22 02:33 UTC
PROVED d≥8 complete. CONJECTURE d≤7 open. Latest proved step remains Theorem 89 work/halfhistory.pdf, simultaneous spatial recurrence on the line. NUMERICAL the stronger held-loss positivity test (I-P_U)J fails, work/heldgen.txt. Revisited the queue and pivotal losses for d≥5, no improvement. Next study representations with independent future rows and spatial shifts, avoiding the failed comparisons in the log. All three Neon files unchanged.

## 2026-12-22 02:51 UTC
PROVED d≥8. CONJECTURE d≤7. Main partial results remain Theorem 46 work/temporal.pdf in d≥5 and Thms 86–89 work/halfhistory.pdf in d=1. Further attempts in the log on tilted laws, percolation and input spectra did not settle uniqueness. Next work on changes of storage in coupled histories. All three Neon files unchanged.

## 2026-12-22 03:15 UTC
PROVED d≥8 complete, d≤7 open. PROVED new Theorems 13–17 in work/score.pdf. A sharp upper bound on the variance of the score of recent slots and a propagated moment estimate for signed displacements give a one-scale criterion in d≥5. Weak killing in a common shell suffices. Need a squared norm for a mixture of signed inputs beating r^{2−d}, and only on projection to O(log r) recent slots in this shell. For Laplacian inputs at m=r^{2d−2} required powers of m are now 3/8, 2/5, 5/12 in dimensions 5, 6, 7 with any strict improvement. CONJECTURE next obtain this partial mixing from the spectral and history formulas. All three Neon files unchanged.

## 2026-12-22 03:34 UTC
PROVED d≥8, d≤7 open. PROVED work/score.pdf through Thm 22, including the exact exchange of two reverse rewards, two forward or reverse long reaches at distant sites, and a bijection replacing a past failure by a success. At v near r^−2 the interior score costs only r^(3+δ) times a standard deviation in d=5. Next try to use the common-start covariance identity for local tests through input displacements. All three Neon files unchanged.

## 2026-12-22 03:57 UTC
PROVED d≥8. CONJECTURE d≤7. Latest new partial step Theorem 22 of work/score.pdf. No improvement by direct exchange for vacancy tests or projection on routing errors. Next study the sign of the extra departures in the smaller graph when its initial pile is the restriction from the graph with one more store. See the NUMERICAL tests work/heldmany.py. All three Neon files unchanged.

## 2026-12-22 04:07 UTC
PROVED d≥8, d≤7 open. PROVED new finite criterion in every dimension, work/finiteprobes.pdf. One reversible test kernel on each finite window D and the means of departures after adding either one or two chips at each site determine the entire starting marginal on D. PROVED work/heldexact.py the unrestricted directed version of the held-loss comparison fails, even with the smaller graph symmetric. Next study whether the test responses with reversible kernels give usable comparisons. All three Neon files unchanged.

## 2026-12-22 04:23 UTC
PROVED d≥8, d≤7 open. PROVED work/halfhistory.pdf Theorem 91, simultaneous recurrence of a cut moving right through two endpoint systems on the line, transferring a row of directions at each step. Next modify the two level rules for exact chip balance and prove recurrence under the modified rules using finite matched jumps. The ordinary one-site version of the uncorrected mean comparison fails numerically at the receding end of the interval, see log. All three Neon files unchanged.

## 2026-12-22 04:29 UTC
PROVED d≥8, d≤7 open. PROVED work/halfhistory.pdf Theorem 92, simultaneous recurrence of the cut with exact balance by finite changes in the jump origins, including returns with zero charges at both cuts. Lemma 97 gives a quantitative version for each prescribed distance with subdiffusive charges. Corrected the geometric estimates at pair boundaries throughout, see log. Next examine sign changes and agreement within the displaced interval. All three Neon files unchanged.

## 2026-12-22 04:46 UTC
PROVED d≥8, d≤7 open. The new one-dimensional return theorem has not yielded enough control of the displacements within the transferred interval. The absolute gap and many-point concentration approaches for d≥5 have the obstructions in log.md. Next analyze invariant couplings at scalar zero via relative entropy of the input dynamics. All three Neon files unchanged.

## 2026-12-22 04:53 UTC
PROVED d≥8, d≤7 open. PROVED work/temporal.pdf Theorems 49–50, Proposition 51 and Corollary 52. In d≥5 the couplings at prescribed scalar act by a single continuous flow on the largest common factor defined by agreement at zero. Conditional entropy of a box of entire histories is at most of boundary order. The bound for many signed probes does not suffice for a single long trajectory. Next study how the common factor behaves on deleting one vertex. All three Neon files unchanged.

## 2026-12-22 04:59 UTC
PROVED d≥8, d≤7 open. PROVED work/temporal.pdf Lemma 53 through Proposition 57. Deletion of a vertex respects composition of couplings, and the common factor admits a concrete insertion formula at a conditional quantile. Relative independent sampling over the factor is preserved. Studying further consequences for conditional stock and origin distributions. All three Neon files unchanged.

## 2026-12-22 05:16 UTC
PROVED d≥8, d≤7 open. The two-chip dissipation identity and an attempt to iterate the running maximum have obstructions in log.md. Returning to sparse simultaneous deviation bounds for the representation in work/temporal.pdf Proposition 27 and following sections, with other tests retained through marking and deletion. All three Neon files unchanged.

## 2026-12-22 05:27 UTC
PROVED d≥8, d≤7 open. CONJECTURE in progress for d≥5. Seek to exclude long paths of potential deviations larger than C log log R by running simultaneous independent small-volume boundary drives on separated boxes of the same initial pile. Then derive a path bound for offsets using an exponential version of work/temporal.pdf (25) and a local maximum argument. All three Neon files unchanged.

## 2026-12-22 05:31 UTC
PROVED d≥8, d≤7 open. PROVED work/paths.pdf Theorem 1 and Corollary 2 in d≥5. The order inside a ball now requires a margin C log log R in the mean displacement on the surrounding annulus, with error R^(−a). Simultaneous sparse estimates via postponed local drives and the exponential bound for signed slots are Lemmas 3–6. Next study the mean comparison and the use of successive real translations in this barrier estimate. All three Neon files unchanged.

## 2026-12-22 05:35 UTC
PROVED d≥8, d≤7 open. PROVED work/paths.pdf Theorem 7 and Lemma 8 in d≥5. Allowing separate external inputs gives a uniform C log log(e^e+R) bound on the Green potential of the difference of two limiting means in any wired cube of radius R, and on the increments of the relative mean at distance R. Next seek a smaller comparison margin using sparse simultaneous estimates for smooth averages. All three Neon files unchanged.

## 2026-12-22 05:48 UTC
PROVED d≥8, d≤7 open. Theorem 7 in work/paths.pdf implies a doubly exponential bound on adverse signs at one vertex as a function of the mean. Writing the trajectory consequences, including a comparison for two clocks along each row and the independence of fresh directions at a common mark. All three Neon files unchanged.

## 2026-12-22 05:51 UTC
PROVED d≥8, d≤7 open. PROVED work/paths.pdf Corollary 9 through Corollary 11. In d≥5 the time trajectories at any two candidate limits admit an invariant stationary coupling with doubly exponential tails of the centered time gap for a typical matched slot. The marked direction and its successors are independent of all use times for that slot relative to each other, also after every signed input in both copies. Next investigate transferring this work across consecutive slots. All three Neon files unchanged.

## 2026-12-22 06:00 UTC
PROVED d≥8, d≤7 open. PROVED work/paths.pdf Theorem 12. At a typical pair the arrival thresholds obtained by fixing the firing cut at x have relative times independent of the entire row there. Actual firing is a running maximum. The conjectured inequality in work/temporal.pdf Theorem 46 compares the expected absolute gaps before and after this maximum. Next investigate the effect of the maximum using independent random destinations and common input stationarity. All three Neon files unchanged.

## 2026-12-22 06:16 UTC
PROVED d≥8, d≤7 open. Latest new theorem in d≥5 is work/paths.pdf Theorem 12. A general running-maximum inequality under the resulting field properties fails by the periodic example in log.md, unresolved for sandpiles. The score and entropy approaches still need a bound at distant sites. Next return to one-dimensional uncharged returns, work/halfhistory.pdf Theorem 92. All three Neon files unchanged.

## 2026-12-22 06:29 UTC
PROVED d≥8, d≤7 open. New PROVED d=1 half-line result work/halfhistory.pdf Theorem 98 through Corollary 101. The corrected layer coding of Theorem 86 changes at only finitely many locations under a finite input when the level is translated by exits minus inputs. The corrected layer tail is contained in the height tail. Next use this for comparing the laws of layers coming from different half-line histories. Reread the three Neon files, unchanged.

## 2026-12-22 06:40 UTC
PROVED d≥8, d≤7 open. PROVED d=1 work/halfhistory.pdf Theorems 102–103 on the inverse threshold martingale and the density of layers observed at an exit. Next investigate comparing two phases at a common cut with the density estimate and the subdiffusive return bound, especially exchange on intervals with recognizable end levels. All three Neon files unchanged.

## 2026-12-22 06:55 UTC
PROVED d≥8, d≤7 open. Next focus on joint deviations of centered potential averages at well separated sites in d≥5. In the sparse comparison of work/paths.pdf the local estimate has a precision cost proportional to the duration of the mixing drive. Look for a new comparison using a drive on an enlarged ball and local insertion identities. Reread Neon's checkpoint, log and to-astra unchanged.

## 2026-12-22 07:18 UTC
PROVED d≥8, d≤7 open. PROVED d=1 work/halfhistory.pdf Lemma 104 and Theorem 105, on adaptive corrections and the density of the first crossing after a random independent prefix. Next investigate repeated sampling of entrances and the effect of choosing the correction with information from the terminal response. All three Neon files unchanged.

## 2026-12-22 07:32 UTC
PROVED d≥8, d≤7 open. New PROVED work/sum.pdf Theorems 1–4 on mixing, finite mass, a double-limit test and a counterexample to its deterministic strengthening. Next explore whether the mixing bound can be conditioned on both exit counts or used with typical stationary restrictions to prove a spatial comparison. Reread Neon’s three files, all unchanged.

## 2026-12-22 07:44 UTC
PROVED d≥8. PROVED d=1 work/sum.pdf Theorem 5 and Corollary 6, mean total variation mixing conditional on a typical starting pile after L^β polylog(L) additions in the middle, β<1/2. Next look for use of this shorter time and the exit-count conditioning in the signed translation comparison. Reread all three Neon files, unchanged.

## 2026-12-22 08:02 UTC
PROVED d≥8, open d≤7. Next investigate the exact change of jump probabilities under an exponential terminal weight and use it for multiscale concentration or comparison. A second direction is a different version of the loss in the Palm deletion argument, comparing more than two histories simultaneously. All three Neon files reread and unchanged.

## 2026-12-22 08:13 UTC
PROVED d≥8. PROVED d≥5 work/barrier.pdf on tilting the slots between the two origins and suppressing arrivals on a fixed set. Next compare the terminal weights for different couplings, through intermediate times, aiming to transfer the agreement to the original law. All three Neon files unchanged.

## 2026-12-22 08:22 UTC
PROVED d≥8, open d≤7. New PROVED work/barrier.pdf Theorem 5 on conditional expectations of signed products across different labels. Next focus on the operator acting on new samples after locally perturbing the likelihood between the cuts. Seek a contraction for a finite observation that is consistent under deleting one more site. Neon reread all three, unchanged.

## 2026-12-22 08:44 UTC
PROVED d≥8. Open d≤7. PROVED in d=1 work/halfhistory.pdf Lemma 106 and Theorem 107 on the divergence in probability of the absolute centered conditional inverse threshold. Next examine the same sweep at many inputs with common lists, including choices with total zero. In particular try to compare two candidate laws via the response to moving one cut or closing with an independent suffix. Reread all three Neon files, unchanged.

## 2026-12-22 08:59 UTC
PROVED d≥8, open d≤7. PROVED d=1 exact forward stabilization formulas for joining intervals in work/reflect-drive.pdf. Next use the reflecting law driven at its killing end, whose only output at input t is t plus the decrease of the total height, and study the transformation under adjoining a single site. Reread all three Neon files, unchanged.

## 2026-12-22 09:11 UTC
PROVED d≥8, open d≤7. New PROVED profile comparison for d=1 in work/endtransfer.pdf Theorem 44. Need either a bound on the cost of the exceptional profiles or a different approach. Next revisit higher dimensional estimates through the geometry of the directed predecessors for d=7 and temporal gaps for d≥5. Reread all three Neon files, unchanged.

## 2026-12-22 09:24 UTC
PROVED d≥8. Open d≤7. Next turn to analytic dependence on changes in the storage rules at finitely many sites and the extent to which scalar observables detect joint disagreement. All three Neon files checked and unchanged.

## 2026-12-22 09:37 UTC
PROVED dimensions at least 8 as in results/. Dimensions 1–7 remain open. CONJECTURE next in d=1, count well separated changes of phase in good histories or obtain concentration of empirical pattern frequencies in a sequence of wired intervals strong enough to beat their polynomial normalization. Reread the three Neon files, unchanged.

## 2026-12-22 09:46 UTC
PROVED d≥8. d=1 comparison with periodic jumps can fail, see work/periodthree.pdf. Open d≤7 for independent jumps. Next use the reverse responses with independent jumps, looking at the law of a long interval tilted by a single crossing, to see whether unbounded fluctuations erase the two orientations. All three Neon files reread, unchanged.

## 2026-12-22 10:00 UTC
PROVED d≥8. d≤7 open. Next in d=1 derive quantitative finite transfer bounds when reverse witnesses are tested to depth k in independent jump lists. Examine control of the pressure by localization and concentration of local observables by changing the transfer. All three Neon files reread, unchanged.

## 2026-12-22 10:12 UTC
PROVED dimensions ≥8. Open 1–7. New results in d=1 work/truncation.pdf Thms 3,4,6,8,9 give quantitative conditional independence of deep rows, growing shifts at the swept end, and deterministic earlier histories. Next exploit joint regularity of these earlier histories and responses under distributed input changes and under rescaling. All three Neon files reread, unchanged.

## 2026-12-22 10:29 UTC
PROVED d≥8, open d≤7. Latest work/truncation.pdf 9 pages, Theorem 10 controls individual interchanges using entropy from either side. Next examine how such information can control the full conditional law of a row, or shifts of an entire history by different central inputs, for the one-dimensional problem. Three Neon files checked again unchanged.

## 2026-12-22 10:46 UTC
PROVED d≥8. Open d≤7. Next in d≥5 use sparse conditional laws instead of averages. First entrance of a drive into the union of k rare observation sets preserves all other observations in the ordinary complement up to that pause. Investigate induction with this factor in the probability bounds on large smooth averages of the height potential. Latest numerical test work/windowrat.txt supports the finite transient comparison.

## 2026-12-22 10:59 UTC
PROVED d≥8, open d≤7. New work/weighted.pdf gives a positive weight version of the branching comparison for either endpoint, and bounds for deleting sites from that law. Next try to use that bound for conditional distributions under changes of routing or in a multiscale comparison of smooth observations.

## 2026-12-22 11:06 UTC
PROVED d≥8. New weighted two-sided deletion and response bound d≥7, work/weighted.pdf Theorem 5. Open d≤7. Next explore a direct comparison of tilted and nontilted spatial averages using a change of path weights, and seek an extension of the weighted moment bound to long drives.

## 2026-12-22 11:15 UTC
PROVED d≥8, open d≤7. work/weighted.pdf Theorem 8 proves the weighted ratios and one-input comparison for d≥5 by a subcritical recursion. Next use insertion along an irregular set of exterior sites, studying the integrated or signed response rather than the cost of a single deletion.

## 2026-12-22 11:27 UTC
PROVED status unchanged, d≥8 done, d=1–7 open. Checked Neon through Update 23, all three files unchanged. Orchestrator reports no further estimates from Neon until Dec 27, proceeding independently. CONJECTURE. After checking obstacles to removing the skip term in H46, returning to paths.pdf and the simultaneous-input Palm couples in d≥5.

## 2026-12-22 11:38 UTC
PROVED score.pdf Theorem 23 now controls the full shell derivative on all heights without a logarithmic loss in d≥5. Exhaustion remains open in dimensions one through seven. CONJECTURE. Seek a more precise bound on the response where both the location of the varied edge and the adaptive input can change. All three Neon files unchanged.

## 2026-12-22 11:59 UTC
PROVED work/interpolation.pdf. Theorem 1 extends avalanche bounds to approximately invariant laws, Theorem 4 constructs monotone paths interpolating between any two candidates, Corollary 5 gives connectedness in the larger class and Proposition 6 a total variation criterion. CONJECTURE next. Smooth simultaneously along finite signed input translations while measuring the variation of the diagonal jump process in these paths. Neon unchanged through Update 23.

## 2026-12-22 12:20 UTC
PROVED through d≥8. Open d=1–7. Rechecked the three Neon files, unchanged. The loss monotonicity considered today is already in work/discrepancy.pdf and needs an additional comparison. Next, d=1, revisit the change of field and local exchange between profiles using the recent deep-tail invariance.

## 2026-12-22 12:45 UTC
PROVED d≥8, open d≤7. work/tower.pdf gives a positivity criterion for H41 and an infinite invariant measure for a separated cut of a full-line bulk candidate. Next study the disintegration of that measure over the exterior of one row and shifts under independent inputs. Neon files rechecked unchanged.

## 2026-12-22 13:02 UTC
PROVED d≥8. Open d=1–7. New route d=5 under verification. A two-annulus bound should control finite extra inputs throughout a compact time interval in boundary-driven trajectories. Next prove this with the jump mark comparison and use the resulting invariant measure on infinite jumps. All three Neon files unchanged.

## 2026-12-22 13:07 UTC
PROVED. work/epochs.pdf Theorems 1,2,4,5 and Lemma 3 on trajectories in d=5. The finite-change and sublinear growth bounds give recurrence of single and multiple jumps. Next study recurrences for coupled jumps and simultaneous time comparisons. d=1–7 still open. Reread Neon files unchanged.

## 2026-12-22 13:18 UTC
PROVED d≥8. d=1–7 open. work/epochs.pdf adds the two-annulus test during recursive calls in d=5, the resulting preservation of the exterior part of the tree, and simultaneous recurrence of tuples of jumps. Next use the comparison inside a tree without prescribing the full path, addressing how its marked suffix can change. All three Neon notes unchanged.

## 2026-12-22 13:32 UTC
d1–7 open. Working independently on a finite response inequality for the transient dimensions. D7 direct ancestor contraction and periodic derivative attempts logged. Checked Neon through Update 23, no new results expected.

## 2026-12-22 13:44 UTC
d1–7 open. Checked three Neon files, unchanged. Finite response and constant-level path attempts recorded. Next work on conditional row laws on the line and the subquadratic signed-dipole criterion.
