# tree-source: checks of the text

These reports are by AI models. No person has checked the proof.

The file here is [tree-source.tex](tree-source.tex), SHA-256 `8098f07724658e97c888322e5c65e59f9ae9c6f19b74d62e2ba15686887f638b`. It joins the following sources, in this order. Their SHA-256 are:

- `monotonicity.tex`: `0048bcaf95e2872494c29a027a4b37ac5b1d7fbeef35348d38750688106ca82a`
- `tree-source.tex`: `702910ffdfb675a1877ab6a3c970e84db88f48866ead1540bb30fcfe938202ea`
- `occupied-siblings.tex`: `9b85db4ca59039c10ddde763554c3b745440fcc72f11e8bfa314fd887b9ea9a1`
- `phase-curve.tex`: `0190918a3b1473bde1a32b762c4d70e5dc9902a7c2186ed0ea142fa5ca7bc1b6`

A program compared the joined text with the sources word by word. The proofs agree. The differences are those described in the section "Provenance of this text".

---

## Comparison of the joined text with its sources (Claude), 27 December 2026

An AI agent that did not write or join the texts read them against each other and opened every reference between parts. It read the longest estimates for logic and dependencies, not constant by constant.

- The four parts use nothing that is not proved in them, elementary, or a published theorem that is cited. In particular Part 2 proves every clause of its Theorem 2: the almost sure approximation under every coupling, the continuity and periodicity, and both bounds.
- Every reference between parts points to a statement that says what is used, with the same hypotheses.
- No theorem became weaker or stronger.
- It found a few sentences that no longer made sense without the texts they compared with, some undefined notation, three wrong section numbers in citations of Levine and Silvestri and of Rolla, and a title that claimed more than is proved. These are corrected here.
- Some letters have different meanings in different parts. For example, $D$ is the periodic function in Parts 2 and 4 and a count of occupied edges in Part 3.

---

## Report of the referee on the sources (GPT-6.3 Astra), 27 December 2026

It covers the notes that are Parts 2, 3 and 4 here, and also two further notes, `small-rate` and `conservative-comparison`, which are not part of this text. The passages about those two notes are left out. Links to files that are not in this repository are removed. Nothing else is changed in the wording.

## Independent referee verdict for T9, v72

**CORRECT** for the mathematical claims of `phase-curve.tex`, `occupied-siblings.tex` and `small-rate.tex` and for the results in the two frozen supporting papers. I found no counterexample to any of the 43 numbered statements and no remaining mathematical gap in their stated ranges. I recommend making one elementary step explicit in the neighbor estimate below.

Full proof audit, PDF · LaTeX source · Whole-proof check

**Primary source SHA-256**  
`0190918a3b1473bde1a32b762c4d70e5dc9902a7c2186ed0ea142fa5ca7bc1b6`

### Answer to the original question

The universal convergence assertion is **false**. On the infinite regular tree, start $N$ active particles at the root and none elsewhere, without killing. $A_N$ is the entire set ever visited by active particles, including the root. Exactly $N$ sites end occupied. The question concerns convergence in probability of $N/|A_N|$. The fixed-energy threshold $\rho_c$ uses independent Poisson all-active input. Seed survival and the density of a wired ball are different observables.

Write $b=d-1$, $s=\lambda/(1+\lambda)$, $t=1-s$, $X_N=\mathbb E|A_N|/N$. For **every integer $d\ge100$ and every fixed $0<\lambda<\infty$**, set $M=db^{m-1}$, $m\ge2$. Once $M\ge d^3/s^2$, the estimates give

$$
X_{10M}-X_M\ge\frac{st}{100d^3},\qquad
D(\log_b d)-D(\log_b(10d))\ge\frac{s^3t}{100d^3}.
$$

Here $D$ is continuous and one-periodic. For fixed $d,\lambda$, $N/|A_N|-D(\log_b N)\to0$ almost surely under every coupling of source sizes, and $X_N-1/D(\log_b N)\to0$. The densities along sizes $M$ and $10M$ therefore have distinct deterministic limits, the first larger. For instance at $d=100,\lambda=1$ the size condition already holds at $m=4$, and the limiting density gap is at least $6.25\cdot10^{-10}$. The finite comparison by itself excludes a constant probability limit using the uniform second moment of $|A_N|/N$ at fixed $s$.

The identification assertion also fails. For all $d\ge3$ and finite positive $\lambda$, every phase satisfies

$$
s\le D(u)\le \rho_c-\frac{s^3t(d-2)}{d^3}<\rho_c .
$$

Consequently even where a constant limit might exist it could not equal $\rho_c$.

### The two asymptotic checks

For $\varphi(z)=(1-e^{-z})^2/z$, $\Psi_b(z)=\sum_{j\in\mathbb Z}\varphi(zb^j)$ and the positive root $z_*$ of $e^z=1+2z$, the claimed formulas hold as $d\to\infty$.

$$
\begin{aligned}
D(\log_b(dz))^{-1}
 &= C_{d,s}-\frac{st}{d^3}\big[(1+st)\Psi_b(z)+O(d^{-1})\big],\\
\max D-\min D
 &= \frac{s^3t}{d^3}\left[(1+st)\left(\varphi(z_*)-\frac2{\sqrt b}\right)+O(d^{-1})\right].
\end{aligned}
$$

Both error bounds inside brackets are uniform in $0<s<1$ and phase. I obtain the source's offset $C_{d,s}=1+t/s-(t/s)(k+2\delta c L_*/R_*)$, $\delta=1/d$. Direct two-step returns give $t^2+s$ and the edge correction adds $2st+O(\delta)$, yielding $1+st$. Only two levels require a uniform per-level approximation. The remaining terms are summed geometrically. The finite-size error $O((t/s)\delta^2/N)$ vanishes at fixed $d,s$ before the uniform assertion about $D$.

### Precise clarifications

* **P lines 280–285 and 722–730.** Insert “When the starting bit is zero, there is at most one first emission, so the direct-hit probability is exactly $t\delta$ and $k\ge t\delta$.” Then $c/\delta\le(1+t)(1+K^2\delta)-t\le1+2K^2\delta$, which is at most $1.0441$ at degree 200. Subtracting just the two relaxed bounds would only give $1.0466$, insufficient for $1.045$. In the sharper argument use $(1+t)J-t\le1+2(J-1)$. This is the explicit one-emission case of the printed rule. I count it as an implicit elementary step. All constants and statements stand.
* **T lines 237–248.** Keep “finite connected tree” in Lemma 5 if the statement is extracted. Two nonadjacent vertices would give $R=0$ and violate its lower bound. The manuscript supplies connectedness directly above the lemma.
* **O lines 96–134, P lines 119–128 and S lines 169–191.** A test of a visit elsewhere keeps previous marks and adds new ones in the forced run. All conditioning is before the candidate last instruction. The full audit proves this version directly.
* **T lines 430–468.** Independence in the concentration argument is for deterministic comparison inputs on the disjoint branch stacks, before restricting to the good event. Conditioning the subtrees on the actual crossing counts would be unjustified. The source's sandwich avoids that conditioning.

### Per-result verdicts

The line numbers refer to the frozen TeX. The last column points to sections of the audit. The same verdict covers the stated hypotheses and proofs, with the clarifications above.

#### P · phase-curve.tex

| Result | Source lines | Verdict | Main check and audit section |
|---|---|---|---|
| P1 Theorem | 59–67, 466–518 | CORRECT | $16M$ comparison. Scaled return margin $0.0579>1/20$. §§1–4 |
| P2 Theorem | 78–91, 585–633 | CORRECT | Offset, coefficient, extrema and uniform inversion. §5 |
| P3 Lemma | 175–261 | CORRECT | Marked pair bound, arm counts, exceptional root and IDLA. §3 |
| P4 Lemma | 268–347 | CORRECT | Exact vacant direct term and two-step influence. §3 |
| P5 Lemma | 351–394 | CORRECT | Middle bit, both vertical orientations and tail $<1.5s^2$. §4 |
| P6 Lemma | 409–464 | CORRECT | Edge equation, signs and root term. Weighted and unweighted errors distinguished. §4 |
| P7 Lemma | 524–583 | CORRECT | Uniform sibling periodization including $l=1$ and formal levels. §5 |
| P8 Theorem | 641–892 | CORRECT | All sharpened estimates rechecked at $100$, including the vertical triples. §§3–4 |

P Section 2 is CORRECT. The additional estimates inside P8 are each CORRECT. The count bounds are at lines 658–697, the emission and freezing bounds at 699–744, the local comparison at 746–795, and the edge correction at 797–862. The three upper error coefficients in the local comparison are bounded by $4.900,5.037,1.120$. The last error bracket is at most $8.32528<8.4$. With $\Delta H=H_M-H_{10M}$ this gives

$$
\frac{\Delta H}{s^2\delta^3}\ge
0.375(1-7\delta)-0.212(1+19\delta)-8.4\delta
\ge 0.01247>0.01 .
$$

The signs are fixed by $X_{10M}-X_M=(t/s)\Delta H$. In particular, the proof for degrees $100$ through $199$ does not import a numerical estimate valid only from $200$ onward.

#### O · occupied-siblings.tex

| Result | Source lines | Verdict | Main check and audit section |
|---|---|---|---|
| O1 Theorem | 60–70, 520–552 | CORRECT | $32M$ comparison for $d\ge10^6$, scaled margin at least $0.15746$. §§2, 4 |
| O2 Lemma | 96–134 | CORRECT | Terminal identities, exhaustion and moment bound. §1 |
| O3 Lemma | 155–187 | CORRECT | Stopped radial sum and exact extra-delivery coupling. §1 |
| O4 Lemma | 205–265 | CORRECT | No reuse of a successful trial, ordered-pair sums. §3 |
| O5 Lemma | 267–312 | CORRECT | Separate two-site reservations and completed explorer walks. §3 |
| O6 Lemma | 325–386 | CORRECT | Local error coefficient at most $584<600$. §3 |
| O7 Lemma | 396–444 | CORRECT | Total error coefficient at most $9893<10000$. §4 |
| O8 Lemma | 460–518 | CORRECT | Coarse edge elimination with the diagonal on the right. §4 |

#### T · tree-source.tex

| Result | Source lines | Verdict | Main check and audit section |
|---|---|---|---|
| T1 Theorem | 68–78, 307–335 | CORRECT | Independent large-rate example and finite split $1/(20\lambda d^3)$. §10 |
| T2 Theorem | 80–89, 630–642 | CORRECT | Continuous scalar approximation and strict fixed-energy gap. §§2, 9 |
| T3 Lemma | 128–172 | CORRECT | All finite input moments, including the half-tree. §1 |
| T4 Lemma | 194–235 | CORRECT | First correction has absolute error at most $6q^2$. §10 |
| T5 Lemma | 237–261 | CORRECT | Connected tree, first returns at lengths 2 and 4, tail. §10 |
| T6 Lemma | 265–305 | CORRECT | Two expected degree counts straddle $0.37d,0.23d$. §10 |
| T7 Lemma | 348–361 | CORRECT | Input comparison applies to the increasing total return test. §2 |
| T8 Lemma | 363–418 | CORRECT | Correct half-tree Green factor and conditional tails for continued walks. §2 |
| T9 Proposition | 420–469 | CORRECT | Interpolation, deterministic bounds and summable sixth moments. §2 |
| T10 Lemma | 541–579 | CORRECT | Harmonic limit of gains and killed Green-weight average. §§2, 9 |
| T11 Lemma | 581–628 | CORRECT | Signed projections and three factors of $1/d$. §9 |

### External inputs and evidence

The referee instruction confines this work to the folder and bars external communications. I used the T9 row reproduced in `BRIEF.md` and the five frozen sources, read before any checks. The separate archive, tree draft, other cited manuscripts and published editions are outside this snapshot. **UNDECIDED** for exact bibliographic cross-references, historical attribution and later literature. I have not claimed to inspect them. The audit derives the required mathematical inputs directly.

* §1 verifies the site-stack rules, last test, exhaustion, moment and walk estimates.
* §2 proves finite comparison for any increasing test and domain enlargement by marking the lost transition. It proves the scalar theorem without the cited tree manuscript.
* §6 proves the reverse-stack probability and its restriction inequality for the actual killed balls, including normalization and the tail over possible reversed prefixes.
* §9 verifies the Poisson and ergodic threshold conventions, strict endpoint bounds and both fixed-energy comparisons. No behavior at criticality is assumed.
* §11 gives exact one- and two-site tests, finite chains, outward interval enclosures, and a separate check that the two asymptotic formulas agree where they overlap.

The small computations cover 141 rational comparisons, three legal orders on tiny killed trees at seven parameter choices, and the periodic series at degrees 3, 4 and 100. Bounds · Finite chains · Series

### Frozen SHA-256 records

All five entries agree with `snapshot/SHA256SUMS`.

```text
0190918a3b1473bde1a32b762c4d70e5dc9902a7c2186ed0ea142fa5ca7bc1b6  phase-curve.tex
9b85db4ca59039c10ddde763554c3b745440fcc72f11e8bfa314fd887b9ea9a1  occupied-siblings.tex
702910ffdfb675a1877ab6a3c970e84db88f48866ead1540bb30fcfe938202ea  tree-source.tex
3e4621c2519e6c4432c90032356e13ff074c579f99659b5e5409347e0b40c64c  snapshot/SHA256SUMS
92d01e3f74f0464aedad18ee331ea496854f4420fd43bd3261c0db0d38af9492  BRIEF.md
```

Independent paper audit, 27 December 2026 UTC.
