# operator: check of the whole proof and referee report

This check was written by an AI model. No person has checked the proof. Part 1 is the own check of the agent that wrote the text. Part 2 is a referee report by a separate AI agent; the report covers many texts of one run, and only its parts on this text are here.

[operator.tex](operator.tex): checked source `b1a403d59f17e609efd4f582a28fa96fac7e94d636cbea20dcd46cef3c1e109b`, file here `453d7b95d40cb21ba6285d8044c039eadb3d99a00a6e8c46ac44379647796370`. The source loads a preamble file with SHA-256 `74b78f8e0251e1f2a6bb5cddd6cfdcf5d19608b39c7fa141e768e586cd224237`. The referee report lists both checksums.

The file here differs from the checked source only in these points: three comment lines at the top; the preamble file written out in place of the line that loads it; the label on every page; the notice on page 1; the section "Provenance of this text"; the document data; and the removal or rewording of the sentences that named an unposted draft, unposted notes and the companion notes, in the abstract, the introduction, the section "Which scalar is being computed?" and the closing paragraph "Sources and provenance". No statement was changed, and no proof beyond these words.

Part 2 writes that patching and the envelope at infinity "require the quantitative error control spelled out in limits.md". That is a working file of the referee and is not in this repository. The text was not changed for this remark.

Line numbers below refer to the checked sources. For operator.tex, between the start of the abstract and the closing paragraph, add 66 to find the line in the file here; for preamble.tex, after the line that loads hyperref, add 8. The page count in Part 1 is that of the checked source.

In the text below, names of files that are not in this repository are plain words, and quotations of sources that are not posted and the parts of the report on other texts are omitted and marked. No objection and no limit on this text was removed.

**Part 1: check of the whole proof**

Checked from the definitions on 2026-12-20 UTC. This is my own proof audit. The claims in this note are proved. The finite tests below are independent arithmetic checks, not premises. No assertion of finite decidability of all equalities is made.

## What the formulas classify

- Read the draft definition at 175–184 and its scalar calculation at 252–264 alongside §2.1 and §6.1 of Bou-Rabee (arXiv:1909.07849v2). The sign of the correction is fixed by the negative center value of a positive correction on a ball with zero difference at the boundary. The trace change is d times the coefficient of I. The exterior infimum has the opposite sign. Section 6 in the new proof addresses actual partial legality at high density. At low density the interpretation uses the ball comparisons or an integral shift of the input. A counterexample in §6 rules out using unrestricted partial legality without this qualification.
- The boundary assertion concerns the unmodified ceiling at every individual matrix. The formula for the probability is valid without any zero-one assertion at exceptional slopes. Simultaneous almost sure statements in this note concern strict signs, closure, the relaxed set and the boundary, together with the samplewise test. They do not exchange an uncountable intersection with probability one for the individual boundary events.

## Section-by-section verification

1. Given fixed exterior data, the exact slack equation is L f = input + exterior contribution − s + slack. Its integer condition is membership of the slack in the negative of the indicated class. Every nonnegative vector is represented by a word in the generators. A connected grounded graph has a strictly positive inverse row. The center minimum is thus exactly (1.1), including negative values. No recurrence assumption on the initial word is used.
2. At a strict interior maximum the difference of integer potentials loses at least one on each edge leaving the maximizing set. This is the required burning contradiction even on disconnected sets. Taking minima and subtracting an indicator give the least Dirichlet solution. Subtracting that indicator remains legal for the obstacle inequality on the raised component because there the obstacle has at least one unit of slack in the potential. Its exterior has unchanged obstacle values. This proves both directions of the maximum identity. Extension of a site bound through neighbors uses only finitely many heights on a fixed path. The order of the sup and inf in (1.8) follows by first keeping the bound fixed while exhausting. Periodicity of the event with an integral linear correction permits arbitrary constant shifts by rounding up in either direction.
3. In the sensitivity proof the maximizing slope is integral. Hence every maximizing set supplies at least one positive input discrepancy. A discrepancy of size u receives at most (s+1+u)^d slopes. The normalization gives a modulus 32 d B m^(1/d)/n for X_n. Using (3n)^d input variables, the separation exponent for b_n is at least (4/3)^d 12d log(3n). A union over (3n^4)^d possible centers costs less than half the probability. At a local maximum, translating back and rounding the slope costs at most sqrt(d)(n+1)/2 and the annulus costs |lambda|(n+1), plus two rounding units. Multiplication by 2/n² leaves less than 40 B/n when |lambda| ≤ 6B. The proposed lower lambda is below every nearby statistic by at least 50 B/n. Near the larger boundary, the barrier and the scalar shift have combined error below 20 B N n. The bound for the other sign follows by the corresponding minimum. All medians therefore obey the comparison. Squaring a scale costs a factor at most sqrt(2/n) ≤ 1/2 on b_n when n≥8. The scale intervals start at n² and include arbitrarily large integers. The resulting median error is at most 20 a_n. The tail affects the expectation by less than a_n beyond b_n. The dyadic series is absolutely summable in uniform norm.
4. The larger Hessian raises boundary data and lowers the negative normalized value. The scalar shift and norm comparison extend a countable set of simultaneous estimates to all Hessians. Borel–Cantelli on centers in Q_(r^4) suffices for all centers in Cn with r=floor(sqrt(n)). The extrema with the two signs of epsilon have the correct orientation by (3.4). Affine terms are removed by rounding their slope and center value. The limit inequalities follow by applying comparison twice. For the weighted trace lower bound each internal edge charges the first of its endpoints to burn, with no edge charged twice. Rotation of a single diagonal period in each coordinate pair supplies both diagonal and off-diagonal directions. The grids exhaust a fundamental parallelepiped and the errors tend to zero. Strict sign detection does not require equality testing on irrational inputs.
5. The integrated radial profile is C¹ even with downward jumps of b, and adding b(R)|x|²/2 leaves a nonincreasing concave radial profile on the ball. In an eligible patch r_x and r_y are comparable, n_x,n_y lie between r_y and 4r_y, and both sites lie in the balls used. At distance r_y/8 the gain is at least b(2r_y)r_y²/128. It eventually dominates both solution errors and both integer tangent rounding costs. Therefore a minimizing branch is valid at all neighbors. The sign of the inequality for the minimum is the required upper bound. The exact pass for positive sign uses a quadratic gain. Exclusion at negative sign uses the Dirichlet center. For the relaxed representative with positive sign, subtracting coordinate convex primitives changes the Hessian by exactly the required identity shift and can only lower the Laplacian.
6. Local legality implies burning on the fired sites by the order of the last firings. Burning with nonnegative counts gives a legal sequence by the maximum remaining set. For the contact bound the random walk stays in the domain until it exits the small ball. Reflection and permutation symmetry give the lower projection moment. The slope-box bound holds after an arbitrary affine shift. Almost every slope has a unique minimizer. A second value within epsilon_n n² at distance kappa n gives a coordinate change of at least kappa n/(2 sqrt(d)) after moving the slope by t=o(n). Integration uses the full minimizer function, which is coordinatewise monotone in the corresponding slope variable even outside the slope box. The small-value legal contacts are either excluded by a negative eigenvalue or lie near a proper subspace. At large-value contacts positivity of P near the contact remains true even for arbitrarily large g(x), since the term involving its size is multiplied by the small relative radius. Comparison on fired sites then forces a near contact on the outer boundary. All constants for these steps can be chosen for fixed theta and delta before n grows. For the strict side the solution at the zero has gap of order n² for a ball of slopes with volume of order n^d. Shifting sitewise slope sets preserves their volumes and different sites overlap only at ties. These observations justify uniqueness of the equal limits.
7. For clipping, the d-norm of discrepancies on Q_R divided by R converges to twice the one-site norm by the ordinary strong law on a nested enumeration. The constants 12 and 24 leave extra room. The comparison extends to growing translated domains by enclosing them in one larger cube. A countable intersection over truncations suffices. On the line, translating the integrated input changes it only by an affine function in the shifted coordinates. The least concave majorant transforms accordingly. The average nonnegative drops converge to zero in probability, so truncating each drop shows by stationarity that every drop vanishes, without an integrability assumption on the random slopes. The resulting tightness contradicts independence for every nondegenerate integer input, even with infinite variance.

## Computation and output check

Ran a script that is not in this repository. On 1,000 random finite words and obstacles in dimensions 1, 2 and 3, the graph cost agreed with a separate lowering algorithm, and the connected maximum agreed with direct legal firing. In 445 trials the single full domain would have given the wrong raised value even after clipping below at zero. The check made 14,500 subdomain queries. A further 258 integer diagonal torus probes passed. The deterministic seed and log are not in this repository. Built the TeX twice, inspected text extraction and the first rendered page. Ten pages, no unresolved references or overfull material. The source provenance paragraph has a harmless loose line.

---

**Part 2: referee report**

## Statement fidelity

[Quotations of an unposted draft and of the instructions given to the agent are omitted. They ask for a classification of the effective operator for i.i.d. backgrounds, in particular when it is radially symmetric.]

These are classifications under specified laws, countable tests and local formulas. They do not give closed formulas for all laws. I use the neighbor-minus-center Laplacian, s=2d−1, q_M=xᵀMx/2, signed integer heights and the literal ceiling. Write c=tr M and S=M−cI/d. The draft’s unit-ball comparison (252–264) uses the scalar T added as TI. The interior operator in the first paper uses dT, and the exterior symbol there is −T for zero input. I checked the distinction against the supplied v2 text. Outside the bounded stationary high-density setting the proposed value is an extension. Exact stabilization is a separate question from a subquadratic error. Γ_p means probability one at a specified M. I indicate simultaneous statements separately.

## Operator value, sign, rotations — VERIFIED

Theorem 1 of operator.tex. Finite directed group distances compute the Dirichlet center. I checked the integer-slope bound, product concentration, median comparisons with the explicit constants, uniform translated approximation, range, periods and rotation argument. Strict signs and nonradiality admit finite certificates. An infinite test for equality is not a decision time bound.

## Exact obstacle and closure — VERIFIED

Theorem 2. Almost surely for all matrices the two strict signs force inclusion and exclusion respectively. The zero set is the boundary of both the sample and probability-one sets, and the relaxed obstacle set is their closure. Patching and the envelope at infinity require the quantitative error control spelled out in limits.md.

## Contact normalization — VERIFIED

Proposition 7. I checked both normalized contact volumes, the legality restriction and uniqueness of the shift. At d=2, η=0 and M=I the ball value vanishes and the locally legal upper volume stays positive. The low-density value here uses the ball prescription or a compensating integral change to a high-density law.

## Moment extension and line — VERIFIED

Proposition 8 and Theorem 9. The line value for integrable input is 1−μ−M. The nonconstant case uses no second moment. I checked stationarity of the majorant increments after subtracting the integrated input and the contradiction to tightness.

[The sections on other texts, which are not in this repository, are omitted.]

## Step table

Working files of the referee, named in the last column, contain my calculations and the details behind each row. Locations refer to the source snapshots listed below.

| Location | Step | Method | Evidence |
|---|---|---|---|
| preamble.tex 21–54 and operator.tex 12–33 | Conventions and boundary sign | re-derived in full in writing | finite |
| operator.tex 95–108 | Lemma 3, comparison and existence | re-derived in full in writing | finite |
| operator.tex 24–33, 110 | Lemma 3, finite group distance | re-derived in full in writing | finite |
| operator.tex 113–117 | Connected-domain maximum | re-derived in full in writing | finite |
| operator.tex 80–91, 119 | Literal test and shift zero-one law | re-derived in full in writing | finite |
| operator.tex 124–134 | Lemma 4, sensitivity | re-derived in full in writing | finite |
| operator.tex 136–145 | Quadratic envelope | re-derived in full in writing | finite |
| operator.tex 147–157 | Lemma 5, Hamming tail | re-derived in full in writing | finite |
| operator.tex 159–167 | Contact at a translated center | re-derived in full in writing | finite |
| operator.tex 169–174 | Lemma 5, two scales | re-derived in full in writing | finite |
| operator.tex 35–57, 176–180 | Series and truncation | re-derived in full in writing | finite |
| operator.tex 182–187 | Ball formula and Lipschitz estimate | re-derived in full in writing | limits |
| operator.tex 189–194 | Translated simultaneous zero approximation | re-derived in full in writing | limits |
| operator.tex 196–201 | Comparison characterization | re-derived in full in writing | limits |
| operator.tex 203–207 | Weak stable height and range | re-derived in full in writing | limits |
| operator.tex 209–213 | Periods and planar coordinates | re-derived in full in writing | limits |
| operator.tex 47–69, 213 | Theorem 1, rotations and grid test | re-derived in full in writing | limits |
| operator.tex 218–230 | Lemma 6, construction of global branches | re-derived in full in writing | limits |
| operator.tex 71–78, 233 | Theorem 2, closure and exact versus relaxed tests | re-derived in full in writing | limits |
| operator.tex 236–242 | Reference prescription | cited result with hypotheses checked | contact |
| operator.tex 244 | Local legality and burning | re-derived in full in writing | contact |
| operator.tex 246–253 | Contact density and slope localization | re-derived in full in writing | contact |
| operator.tex 255–265 | Volume from a remote near-tie | re-derived in full in writing | contact |
| operator.tex 267–271 | Near-tie at interior contacts | re-derived in full in writing | contact |
| operator.tex 273 | Small values for local legality | re-derived in full in writing | contact |
| operator.tex 240–242, 275 | Proposition 7, strict contacts and equality | re-derived in full in writing | contact |
| operator.tex 278 | Low-density qualification | re-derived in full in writing | contact |
| operator.tex 281–290 | Proposition 8, finite d-th moments | re-derived in full in writing | contact |
| operator.tex 292–296 | Theorem 9, line and parity | re-derived in full in writing | contact |
| operator.tex 296–298 | Exclusion for a random integrable law on the line | re-derived in full in writing | contact |

[The rows for other texts are omitted.]

## Source records

Times are source modification times in UTC. Line references use the recorded copies.

| Path | Modified | SHA-256 |
|---|---|---|
| `operator.tex` | 2026-12-20T00:13:14Z | `b1a403d59f17e609efd4f582a28fa96fac7e94d636cbea20dcd46cef3c1e109b` |
| `preamble.tex` | 2026-12-20T00:07:04Z | `74b78f8e0251e1f2a6bb5cddd6cfdcf5d19608b39c7fa141e768e586cd224237` |

[The rows for other files are omitted.]
