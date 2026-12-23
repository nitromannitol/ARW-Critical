# cone-stabilizability: report of a reader

This report is by Claude Opus 5.6, an AI model that did not write the text. No person has checked the proof.

[cone-stabilizability.tex](cone-stabilizability.tex): source read by the reader `5a3e14865f5faa10c8e06ba8d4d3226511596051b91bb5a202bbd5d6d761eba4`, file here `14d0982baf9e0bcc17548399005c67a6e4d20744ce5c41a24ffc1695d364f214`. Line numbers in the report refer to the source. The section of the report on a Lean formalization is left out; nothing else in it is changed.

The file here differs from that source by three comment lines at the top, the label at the top of each page, the notice on page 1, the section "Provenance of this text" and the document data, and by the changes listed below.

**What was done after the report.**

- Findings 3 to 8 are made in the file here with the words of the reader. The sentence of finding 4 stands before the word "Write", so that this word is not separated from its formula.
- Finding 1: the statements about Levine, Murugan, Peres and Ugurcan were compared with arXiv:1501.07258v2 and agree with it. Their cone is $\{x\ge0,\ |y|\le bx\}$ with $b\in(0,1]$, which a rotation by $90^\circ$ turns into $C_a$ with $a=1/b$; Lemma 6.3 gives stabilization if $2mb/(1+b^2)\le1$, Conjecture 6.4 asserts the converse and also has a line-source assertion, and Proposition 2.5 is the least action principle for the same Laplacian and the same notion of stabilization. The volume, pages and DOI agree with the publisher's record. The journal version itself was not compared. So those sentences of the text are unchanged.
- Finding 2: the script is not available, so the numerical section (lines 716 to 754 of the source) is removed.
- A search of arXiv and hexagonmath.org on 23 December 2026 found no other proof of the necessity direction.
- The section "Provenance of this text" said that there is no Lean proof of the text. It now says that Theorem 1 has a Lean proof by another route, in `lean/cone-stabilizability`. The reader has not seen that proof.

---

**Verdict of the reader: CORRECT**

All eight numbered statements are true and their proofs are complete. I recomputed every step by hand. This verdict covers the mathematics only. Nobody has compared the text's claims about Levine, Murugan, Peres and Ugurcan (LMPU) with their paper, so settle findings 1 and 2 before publishing. No proof uses a cited theorem, so a wrong citation cannot break a proof.

### Findings, most serious first

1. **Lines 25–26 and 83–92: unchecked attribution.** I found no copy of the paper in the project folders, and the folder's README still lists this comparison as to do.
   - **Risk:** "after rotating their cone" is only harmless for symmetries of Z², meaning rotations by multiples of 90° and lattice reflections. If their cone has another axis, Theorem 1 does not settle their conjecture as stated.
   - **Repair until someone compares:** delete the sentence in lines 25–26. Replace the words after the display (lines 87–92) by: "is equivalent to $a\geq m+\sqrt{m^2-1}$. Section 6 of \cite{LMPU} studies the same question. This text takes sufficiency to be their Lemma 6.3 and necessity to be part of their Conjecture 6.4; that attribution has not been compared with the paper. Both directions are proved below." In line 83, "the sufficient condition" becomes "the condition".
   - README lines 6–7 make the same claim and need the same change.
2. **Lines 718–748: the script `check_cone.py` is missing.** It is not in this folder or elsewhere in the results folder, so the residuals and the table cannot be reproduced. Add it and rerun it, or delete lines 718–754. By hand I confirmed only two things:
   - The predicted limits 0.12732 and −0.14691 are right.
   - The values reported at t = 2000 fit them. With the next-order term m(a²−1)/(√π(1+a²)^{3/2}√t) I get 0.13371 and −0.14234.
3. **Line 419 (Lemma 3): "with equality replaced by" has no meaning.** Write: `and the left side equals $-(m-1)/2$ when $|n|\leq r-1$.`
4. **Line 59 (before Theorem 2): "supersolution" is never defined.** Add after line 42: `Such a function $u$ is called a supersolution for $\sigma$.`
5. **Lines 609–610 (Lemma 5): false for arc length when |v| is large, true for the angle.** The proof uses the angle. Write: `occupies a set of angles of total measure at most`.
6. **Lines 361–363 (Theorem 3): (12) is proved later, and only for m·1_{C_a}.** There is no circle. Add: `The derivation of \eqref{eq:dynkin} uses only that $\sigma$ is bounded and $u\geq0$ is a supersolution, so it holds with $\sigma(X_s)$ in place of $m\1_{C_a}(X_s)$.`
7. **Lines 233–234: the signs are announced but not given.** Write: `the four images are $e_y,-e_y$ with sign $+$ and $e_x,-e_x$ with sign $-$.` Formula (8) is right.
8. **Two missing qualifiers.**
   - Line 273: add `(for $w\notin D$, $H_t(w)$ denotes the right side of \eqref{eq:fourier})`.
   - Lines 559–560: write "unique nonnegative, compactly supported Lipschitz solution with bounded Laplacian". Without "nonnegative" uniqueness fails: for f = 0, small negative bumps also qualify.

Findings 3–8 change no claim and no step. With exactly these words, my check covers the changed text.

### Attempts to break Theorem 1

- **Equality:** the barrier then has β = π/4 and still satisfies Δ ≤ 1 at every lattice site, including the row x = 0. The limit in Lemma 2 is exactly 0, so the two directions do not collide.
- **m near 1:** the threshold tends to 1 from above. For a ≤ 1 the limit in Lemma 2 is (2/π)(m−1) > 0, so those cones are never stabilizable when m > 1.
- **Cone boundary, lattice against continuum:** boundary sites contribute only O(t^{−1/2}) in Lemma 2. The open and closed cones have the same threshold.
- **Meaning of stabilizable:** it agrees with a finite toppling odometer. Parallel toppling gives σ_n = σ + Δu_n, and u_n ≤ u for every supersolution u by induction. Conversely, a finite limit satisfies σ + Δu_∞ ≤ 1.
- **Obstacle problem:** uniqueness needs only the listed properties, with equality almost everywhere on {U > 0}. No free-boundary regularity is used.
- **Second proof of necessity:** Theorem 2 gives it again, since every supersolution has u(0) ≥ u_R(0) = cR² + o(R²).

### Claims somebody must compare with LMPU

- **Lines 25–26 and 83–88:** Lemma 6.3 is exactly "m sin 2α ≤ 1 implies stabilizable". Check each of these:
  - half or full aperture, and the restriction α ≤ π/4, which is essential (a = 0.2, m = 2 gives m sin 2α = 0.77 but is not stabilizable);
  - every m > 1 or one value, and ≤ or <;
  - mass 0 outside the cone, the cone's axis and vertex, and the normalization.
- **Lines 88–90:** Conjecture 6.4 asserts necessity for the same m, apertures and cones.
- **Lines 91–92:** Conjecture 6.4 also has a separate line-source assertion.
- **Lines 464–465:** Proposition 2.5 is the least action principle for this notion of odometer.
- **Lines 757–762:** volume, pages, DOI and section number.

### Numbered statements

| Statement | Verdict | Wording to repair |
|---|---|---|
| Theorem 1 | correct | – |
| Theorem 2 | correct | finding 4 |
| Lemma 1 | correct | – |
| Lemma 2 | correct | findings 7, 8 |
| Theorem 3 | correct | finding 6 |
| Lemma 3 | correct | finding 3 |
| Lemma 4 | correct | – |
| Lemma 5 | correct | finding 5 |

Formulas (19) and (20) and the remark in lines 556–560 (with finding 8) are also correct.

### Not checked

- I did not see LMPU itself.
- I do not know whether anyone has proved necessity since 2016, and I found no record of a search.
- The script and the table are unchecked beyond finding 2.
- Nothing was run, numerically or in Lean.
