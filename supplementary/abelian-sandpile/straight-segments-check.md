# straight-segments: check of the text

This report is by an AI model. No person has checked the proof.

[straight-segments.tex](straight-segments.tex): source that was reviewed `c3c744cee919811f1557fadacb8857d86327499ddfadd390a74e11037f9d3056`, file here `70f58837f156ae67d2d34968405af9a977424e12015078161a954298ae98b4e8`. Line numbers in the report refer to the source.

The file here differs from that source as described in its section "Provenance of this text". No theorem and no step of a proof is changed.

Links in the report to files that are not in this repository are removed. Nothing else is changed in its wording.

---

## Report of the referee (GPT-6.3 Astra), 27 December 2026

## C10 · Independent referee report on v71

**Overall verdict — CORRECT.** I find no mathematical gap and no required repair. The proof gives deterministic Hausdorff limits at the specified common scale, both proper inclusions and four nontrivial straight boundary segments for **each** background. I independently obtained the exact negative integer upper bound used in the second inclusion.

Full proof audit, 22-page PDF · LaTeX including the data · Whole-proof check · Hashes

Reviewed 27 December 2026 UTC. The source is `snapshot/extra-facets.tex`, SHA-256
`c3c744cee919811f1557fadacb8857d86327499ddfadd390a74e11037f9d3056`.

### What is proved

Write $s=n^{-1/2}$, $\mathrm c(i,j)=(i+j)\bmod 2$, $S_{n,h}=\{u_{n,h}>0\}$ and $T_{n,h}$ for the reached sites. The odometers $s^2u_{n,h}(\cdot/s)$ converge locally uniformly off zero to $U_h$. Final height minus background converges weakly-* to $f_h$, with $\Delta U_h=f_h-\delta_0$. Final height itself has limit $\bar h+f_h$. On setting $U_h(0)=+\infty$ and $K_h=\overline{\{U_h>0\}}$, one has

$$
sS_{n,h}\longrightarrow K_h,\qquad sT_{n,h}\longrightarrow K_h
\quad\text{in Hausdorff distance},\qquad
K_0\subsetneq K_{\mathrm c}\subsetneq K_1.
$$

For $R_h=\max_{x\in K_h} x_1$, each $K_h$ agrees locally at $(R_h,0)$ with the closed half-plane $x_1\le R_h$, and likewise after each quarter-turn. This proves genuine line segments on the boundary. The two strict comparisons use different radii.

$$
R_0<R_{\mathrm c},\qquad
\max_{x\in K_{\mathrm c}} |x|\le \sqrt{2/(3\pi)}
<\max_{x\in K_1}|x|.
$$

The second comparison supplies a point of $K_1$ outside the checkerboard disk. The axial conclusion for these two shapes is only $R_{\mathrm c}\le R_1$. Each proper difference contains an open disk because the smaller set is closed and the larger one is the closure of an open set.

### Verdicts in source order

The line numbers are for the frozen TeX. Page numbers point to the independent proof audit.

| Item | Lines | Verdict | Decisive check | Pages |
|---|---:|---|---|---:|
| Theorem 1 | 71–106, 727–733 | **CORRECT** | The two strict separations combine with nesting at a single scale. Each patch fills an inward half-disk. | 1, 20 |
| Stabilization and comparison | 111–128 | **CORRECT** | Count retained and outgoing grains in a legal prefix, then use reflections to obtain a uniform support bound. The first excessive firing proves least action. | 2 |
| Lemma 2, fields | 130–174 | **CORRECT** | The logarithmic coefficient, mass one, and both checkerboard phases check out. The direct uniqueness proof applies to the full sequence. | 3–6 |
| Lemma 3, sets | 176–205 | **CORRECT** | A finite net gives the inner approximation. The integer quadratic with Laplacian two rules out distant sites with arbitrarily small scaled odometer. | 7 |
| Lemma 4, deposit and disks | 207–245 | **CORRECT** | Count an internal edge once by the later last toppling. The Hessian vanishes almost everywhere on the full zero set. The poles cancel and both circle derivatives vanish. | 7 |
| Lemma 5, columns and translations | 247–308 | **CORRECT** | Reflection gives a maximum at one of $0,\pm1$. An even shift preserves the phase, and the scaled boundary correction tends to zero. | 8 |
| Lemma 6, strict improvement | 310–347 | **CORRECT** | Saturation of $1/8$ gives a linear drop with slope $-1/2$ from an even $C^1$ point. The rescaling is locally precompact in $C^1$. | 9 |
| Lemma 7, local integer comparison | 349–393 | **CORRECT** | Both center parities contradict the neighbor sums. The proof uses values out to radius four and Laplacians only through radius three. | 9–10 |
| Proposition 8 | 395–446 | **CORRECT** | The negative interior deficit keeps the rounded contact away from the sides. This gives all three patches. A common first pole would give a superharmonic difference with an interior minimum and strictly negative Laplacian in the inward half. | 11 |
| Lemma 9, integer concavity | 448–496 | **CORRECT** | The four rounded differences sum to zero. At a face two minimizing costs supply at least the slope drop of the nearest-site term. Continuity handles corners. | 12 |
| Lemma 10, height-one restriction | 498–547 | **CORRECT** | The integer upper comparison and the whole-lattice majorant give opposite eigenvalue constraints. The endpoint $\lambda_{\min}=-1$ is handled separately. | 5, 13 |
| Lemma 11, integral test | 549–633 | **CORRECT** | The singularities cancel before using the two $L^2$ identities. Both Hessian branches and the annular zero-set cost are covered with the correct signs. | 14–15 |
| Lemma 12, finite inequality | 635–725, 768–941 | **CORRECT** | Verified reflection, triangle gradients, variation, rounding, signed clipping and all integer weights. A separate implementation obtains the stated bound. | 16–19, 21–22 |

### Certificate audit

The standalone `verify.py` has SHA-256
`5d7c03aa63c49fd584005dc76b4ca8047a18d68deb8bf47b82201fb09fbb59d5`.
It matches TeX lines 779–845 byte for byte. Lines 853–940 including the final newline give the field data with SHA-256
`7e92444c0bd84d299cb35dffa09bb4156abc078f338b456fb8297de18694c890`.
These hashes and the original manifest were checked. The only setup needed to replay the submitted program is to extract the data beside a working copy, as the appendix instructs.

I ran the independent summation program before replaying the submitted calculation. It takes the integer pairs from the TeX, constructs the vertex set by unions, solves the affine interpolation equations by determinants, and visits triangular rows on a common denominator of 7,680. It uses no submitted routine or expected sum. The count before splitting and the signed contributions are

| Subdivision $k$ | Coarse triangles | Small squares | Weighted numerator |
|---:|---:|---:|---:|
| 192 | 25 | 461,280 | 1,339,185,711,389 |
| 96 | 75 | 345,840 | 1,582,638,057,148 |
| 48 | 300 | 345,840 | 2,738,488,827,760 |
| 24 | 893 | 247,276 | −6,149,801,186,816 |
| **Total** | **1,293** | **1,400,236** | **−489,488,590,519** |

One half-square at the finest scale has area $1/(2\cdot7680^2)$, and the bounds are for $2048^2G$. Thus the **upper bound** on one octant integral is

$$
\frac{-489488590519}{2(7680\cdot2048)^2}
=\frac{-489488590519}{494780232499200}<0.
$$

All eight integrals agree by signed permutation symmetry. This rules out the containment assumed in Lemma 11. The independent output and submitted replay agree. The proof of the enclosure, including the use of zero when clipping a negative bound, is on pages 16–18.

**Diagnostic computations.** Two legal orders agreed on 288 finite configurations. The 2,890 sampled radius-four contacts were all excluded. At $8c+2\epsilon=1$ there is a feasible example on page 9, confirming why strictness matters. The code checks compared all 1,293 gradients and tested 4,802 rational point evaluations including every square cut by the circle. These diagnostics are separate from the general arguments. See the pile and parity log, cell checks and PDF checks.

### Repairs, dependencies and remaining gap

**No required mathematical repair.** The original comparison proofs and certificate work. For a version independent of specialist citations, the following exact substitutions are available.

- At lines 112–115 use the prefix count, second moment and reflection proof on page 2.
- At lines 146–169 use the potential kernel and strict-contact uniqueness argument on pages 3–6. At line 221 use the ordinary expansion proved on page 4.
- At lines 535–541 apply equations (8)–(9) on page 5 to $u_{n,1}-Q_A$ with Laplacian cap zero. This supplies a global integer superharmonic majorant, absorbing the residual affine error in the permitted small quadratic loss and an integer constant.

**Remaining mathematical gap — none found.** The bibliographic check is **UNDECIDED** where it requires absent texts. The only frozen files were `extra-facets.tex`, `verify.py` and `SHA256SUMS`. There was no second frozen TeX, external paper, prior check or `FAILED.md` in the folder. I used the C10 text in the brief and observed the folder-only and no-external-communication instructions. I could not authenticate theorem numbers, exact outside wording, historical priority or later solutions. The audit proves the specific mathematical inputs used here, including the periodic field theorem. No claim of novelty or of checking the full generality of the cited papers is made.
