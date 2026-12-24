# directed-limit: checks of the text

These reports are by AI agents of the same family of models. Each is one reading by hand. Neither is a verification. No person has checked the proofs. Theorem 1.1 and Example 1.2 have a Lean proof in `lean/directed-sandpile`; neither reader has seen it.

[directed-limit.tex](directed-limit.tex): source that was checked `7a9d841f26c2c5a5096414fa65ad9f211ebe4e4e036d343c06cbbf47326aef31`, file here `996cfe16fd4360a6bbb55e8784965825def52d3907f505f8a9ce66d91ea4f4c0`. Line numbers in the reports refer to the source.

The file here differs from that source by three comment lines at the top, the paragraph on how to cite in the notice on page 1, and the section "Provenance of this text". No statement and no proof is changed. Names of files that are not posted are replaced by plain words, and what is left out is marked or is a remark on the organization of the work; the remarks on unchecked references are replaced by the last section.

- The section "Provenance of this text" said that there is no Lean proof of the text. It now says that Theorem 1.1 and Example 1.2 have Lean proofs, in `lean/directed-sandpile`, which go another way than the text in places. The readers of the text have not seen the Lean proofs.

---

## First report: the check of the writing agent (Claude Opus 5.6), 23 December 2026

### Result
No gap and no wrong constant was found.

How far this goes: the reading was done by hand, by the same model that wrote the text. It is not an independent check. No person has verified the text.

### Changes made in this round
1. Introduction, sentence on Pegden and Smart: it said "with a constant background". It now says "started from n chips at the origin", which is what the introduction of [BR21] says about their theorem.
2. Lemma 3.11, old part (iv) (explicit bounds for F̄), and its proof: deleted, because no proof used it. No number of a lemma or an equation changed.

### What was read
The whole text, every step and every constant. In the same round I went a second time through Example 1.2 and Sections 2, 3 and 4.

- Example 1.2 cites Lemmas 3.12 and 4.1, and no proof uses the example. So nothing is circular.
- The hypothesis η_max ≤ 2d−1 enters first in Lemma 4.2, and through it in 4.3 and 4.4. All other lemmas hold for η_max ≤ 2d.

### Every use of the comparison principle
The comparison of two arbitrary upper-stable functions [...] is false. Remark 2.4 proves this: raising a value at the last time keeps the upper inequality. The text compares only a subsolution with a supersolution.

| Place | Below (subsolution) | Above (supersolution) |
|---|---|---|
| Example 1.2, twice | the solutions g and u | v_n |
| Lemma 2.6 (iii) | v_n, only where v_n > 0 | g ≥ 0 |
| Lemma 3.9 | f + integer affine function | g |
| Lemma 4.2, by 2.6 (iii) | v_n | the barrier |

Definition 3.3 and Lemma 3.10 use only the existence of a solution, Lemma 2.3 (iv). Lemma 4.4 does not compare two odometers. It compares each limit with the set Σ̄.

### Tests in d = 1 (by hand, all consistent)
- 2.2: the three parents give T f = M − 3h.
- 2.3: η = 1, one point, sum of the parents 1, 2, 3, 4: the greatest subsolution and the least supersolution are both 0, 1, 1, 1.
- 2.5: (k,r,x) = (1,0,1): 2/3 ≤ 2; (1,1,0): 4/9 ≤ 2; (4,0,1): 38/81 ≤ 1.
- 2.6: η = 0, n = 10: v = 3, then 1,1,1, then 1 at x = 0, then 0. The final configuration has values in {0,1,2} and 10 chips.
- 2.7: p_k(0) = 1/3, 1/3, 7/27, 19/81 against 0.4886/√k.
- 2.8: same example: w(0,0) = −1/3 (bound 2/3), w(1,0) = −1/9 (bound 4/3).
- 3.2: two neighbors at one time, parents 0, both values 1: the slope sets have area 1/2 each and meet in a line. The total 1 is at most 1 + 1, as (iii) says.
- 3.4: one point, M = h = s = 0: μ for ζ = 2 and μ* for ζ = 0 are both 1/4, computed separately.
- 3.5: one point, parents 0, value a: the estimate reads a ≤ 2a.
- 3.6: the same point with a = k/3: k²/9 ≤ k²/3. For the integer example in 3.4: 1/4 ≤ 4/3.
- 3.7: W = (0,1]×(−1,1], R = 2: 16 points = R³|W|. The covering count is (4ρR²+1)(4ρR+1) ≤ (5ρ)²R³.
- 3.8: for u = −(k/4)P the slopes are spread evenly, so V^R has the share |V|/|W|.
- 3.9: K = 145, L ≥ 137, overlap at least 1/2.
- 3.10 to 3.12: for η = 0, 1, 2 the function 0 is a solution and F̄(0,0) = 0. For η = 1, x(x+1)/2 is a solution, F̄(M,0) = 0 for 0 ≤ M ≤ 1 and F̄(0,h) = −h for 0 ≤ h ≤ 1. For η = 2, ⌊(x+t)/2⌋ is a solution and F̄(0,h) = 0 for 0 ≤ h ≤ 1/2. This agrees with 3.11 and with the bounds (3.26).
- 4.1: F̄(M,h) = 0 forces M − 3h into [−η_max, 2 − η_min]. The bound 0 ≤ s_n ≤ 2 where v_n > 0 gives the same interval.
- 4.2: η = 1, n = 10: v = 3, then v = 1 at x = −1, 0, 1 for all t ≥ 1. The support is bounded in x and unbounded in t, as the text says.
- 4.3, 4.4: w = −Φ satisfies all of (1.8) except the last line, so that line is needed. w̄ + ct with c ≥ 0 satisfies (1.8) and is ≥ w̄.
- 4.5: the limit operator is ∂_x² − 3∂_t, and 3∫Φ dx = 1 matches 3 Σ_x Φ_n = n.

Example 1.2 was also run by computer in an earlier round (files not posted), not again in this one. Slope 1/2 falls by 11 in each period (the proof needs 4). The least value of X(t) − X(t') is −36 (claimed −36). The least value of 12(X(t) − X(t')) − (t − t') is −479 (claimed −696).

### Formal checks, after the two changes
- latexmk runs without errors. The log has no warning, no overfull or underfull box and no undefined reference. 32 pages.
- The label is at the top of each of the 32 pages. The notice is on page 1. \author{} is empty.
- [One line on file hygiene is left out.]
- All ten entries of the bibliography are cited.

### What remains
1. A reading by someone other than the author model. The places where an error would matter most: Lemma 3.7 (covering, Steps 2 and 3), Lemma 3.9, Lemma 4.3 (Steps 3 and 4), and the proof of Example 1.2.
2. [The remark that the bibliography was not looked up is replaced by the section on references below.]
3. For η_max = 2d the convergence is open in this text. Example 1.2 shows only that a limit need not be the least solution.

---

## Second report: a reading by another AI agent (Claude Sonnet 5.6), 23 December 2026

No fault found in any statement or step. The text was read in full before the first report. No computation was run. "No fault found" is the result of one reading by an AI model. It is not a verification.

### Section 1: model, Theorem 1.1, Example 1.2
Scaling, the formula for Phi and Phi(t,0) = (12 pi t)^(-1/2) for d = 1 agree with Sections 2 and 4. The remark that the last line of the obstacle problem cannot be dropped is right (w = -Phi satisfies the other lines).

Theorem 1.1:
- Both hypotheses are stated and used. (H1) enters the ergodic lemma and the final-configuration lemma. In (H2) the lower bound on eta enters compactness, the upper bound the odometer lemma, and eta_max <= 2d-1 the support lemma and what depends on it.
- Proved as claimed: any d >= 1; almost surely; the whole sequence of integers n; (i) uniformly on compact subsets of the closed half space without the origin; (ii) minimality among the continuous solutions; (iii) saturation; (iv) weak-* convergence of the whole sequence to a nonrandom limit. The set Sigma-bar is nonrandom, closed and monotone as stated.
- The abstract claims no more than the theorem.

Example 1.2, eta_max = 2d: every step holds.
- The one-step rule and the invariance of differences in {0,1} are right.
- Over one period the quantity a drops by at least 4, so the pigeonhole step and Lemma 3.12 (iii) give (0,-kappa) in Sigma-bar with kappa > 0.
- The step motion bounds (+6, +41, -36) give X(t)-X(t') >= -36 and >= (t-t')/12 - 58.
- Both comparisons have the right sides, domains and boundary values; integer rounding at time 2t0 is right. The limit function is bounded below as stated and w < w-bar for t >= 2+3/kappa.
- No circularity: the example uses Lemmas 3.12 and 4.1, which hold for eta_max = 2d and do not use the example.

### Section 2: Lemmas 2.2 to 2.8
All hold. Checked in particular: comparison (i) to (iv) (t bounded below; strictness from 2d < 2d+1); the random walk bounds; the odometer lemma (v_n is a supersolution for eta and for eta + n delta_0, a subsolution where positive); the constant in the local limit theorem and uniform convergence near t = 0 away from x = 0; the Arzela-Ascoli argument.

### Section 3: Definitions 3.1, 3.3, Lemmas 3.2 and 3.4 to 3.12
- 3.2, 3.4: duality, translation by a shear, subadditivity. Hold.
- 3.5: maximum principle with C = 2 omega_d^(-1/(d+1)). Holds.
- 3.6: volume bound k^(d+1)/(2d+1), zero thresholds, monotonicity in M and h, the shift in s. Hold.
- 3.7: the L^1 step, the Vitali covering and its constant, the boundary layer O(R^(d+1)), the maximal inequality, rational boxes. Hold.
- 3.8: contact points. Holds.
- 3.9: K = 144 d^3 + 1, the choice of L, the set A before min(t0,t1), the error terms, the random-walk averages, the mass bound and the final contradiction. Holds.
- 3.10: the two thresholds agree; signs of the boundary values are right.
- 3.11, 3.12: properties of F-bar, the interior of Sigma-bar, the single event (directions of the rational approximation are right), (0,0) in Sigma-bar. Hold.

### Section 4: Lemmas 4.1 to 4.5 and the end of Theorem 1.1
- 4.1: the parabolic boundary in the limit (P >= r^2/2), v_n as super- and subsolution on the right sets, Taylor remainder. Holds.
- 4.2: the barrier has second difference exactly 1 where needed; this uses eta <= 2d-1. Boundary and initial values are right. Holds.
- 4.3: penalization, all boundary cases including the origin, sup- and inf-convolutions, positive measure of the contact set, Lipschitz gradient, Aleksandrov, the signs of the two inequalities, eps = s/2. Holds.
- 4.4: holds.
- 4.5 and the conclusion: the choice of m(A) fits Lemma 3.7; summation by parts; the limit of the discrete operator; duality. Holds.

### Every use of the comparison principle
| Place | Subsolution | Supersolution | Domain, boundary, initial values |
|---|---|---|---|
| 2.6 (iii) | v_n, on {v_n > g} | g, for eta + n delta_0 | right |
| 3.9 | f + integer affine function | g | A, before both contact times; right |
| 3.10 | none (only existence, 2.3 (iv), with 3.5) | | right |
| 4.2, through 2.6 (iii) | v_n where positive | barrier G for eta | t = -1 gives v = 0; on x1 = k, v <= KR^2 <= G |
| Example 1.2, first | solution g | v_n (t > 0) | A = {t0 < t <= 2t0, x > 0}; right |
| Example 1.2, second | solution u | v_n | t > 2t0; right |

Lemma 4.4 does not compare two odometers. Each limit is compared only with Sigma-bar.

### Statements about earlier work
- "In [BR21] the last step uses the Harnack inequality": agrees with the proof of the lemma in [BR21] which shows that the two quantities cannot both be positive. That the two quantities there are analogues of mu and mu* agrees with [BR21]. The comparison was made with a copy of the source of [BR21], not with the journal version.
- The sentence on Pegden and Smart agrees with what [BR21] says about their theorem.
- No AI-written text is cited.

### Minor remarks, not faults (no change needed for correctness)
- The letter K is used with several meanings (lines 773, 898, 1124, 1194).
- In Example 1.2, a bound stated "for all x >= 0" holds at x = 0 by the boundary inequality and not by the comparison inside A.
- A "step up" is introduced only through the reflection of a "step down" (lines 175-179); its meaning is clear.

### The first report, read afterwards
Its list of comparison uses agrees with mine. I did not rerun its computer test of Example 1.2 and did not redo its hand tests in d = 1.

---

## References

A third AI agent compared the references with public records on 23 December 2026. All ten entries agree in title, journal, volume, pages and year with the Crossref records; the Russian pages of [K76] with the MathNet record; for [EG92] a public list of contents of the book gives Section 6.4 as "Second derivatives a.e. for convex functions". None of the cited papers was read for this comparison, only their records.
