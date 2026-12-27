# cubic-growth: checks of the text

These reports are by AI models. No person has checked the proof.

The file here is [cubic-growth.tex](cubic-growth.tex), SHA-256 `a79e01c11dba3644e2d722f60f2488eaf514e9fd2e76072c6d784f06f70e8a2d`. It joins the following sources, in this order. Their SHA-256 are:

- `circuits.tex`: `86b88aee628c8010865bb667611812cd2f6f7297bf7d74e107d5766edf5abf53`
- `programs.tex`: `0f58ceaef6e98462a8b648612a9a6d8ce4ba9b5281c2fe2e782cb82670d051ee`
- `sweeps.tex`: `a9683d321f64fe7826c3af517ebe153c2812f674d62bc7bb94799746076d118a`
- `powers.tex`: `bf3af13236be4560242f553d1a4e2b2749385d7ae1223266c2373bd0fe6d19e6`
- `tilts.tex`: `afcbd9c9dcc12edef23db207d6de07615ca33b042b4c35f77c6d8cf7b83cfb8b`
- `farey.tex`: `41e3729b3d1644bb1c7d414f0bae0c66f19f68dab610b1b5b0ac4fb585251408`

A program compared the joined text with the sources word by word. The differences are those described in the section "Provenance of this text".

---

## Report of the second reader (Claude), 27 December 2026

The second reader compared this text with the notes, read all of it, and opened every reference from one part to another. It did not derive every estimate again.

- Apart from preambles, titles, summaries, bibliographies and citations, each part agrees with its note.
- Every reference to another part leads to a statement or section that contains what is used, with matching hypotheses, normalization and dimension. No part uses a later part.
- Nothing is missing in what the theorem of the last part uses. It uses Theorem 1 of the part on circuits, and constructions from the parts on programs, on powers and on exponents above 5/4. The part on exponents above 4/3 is used only by two of the other parts.
- Both classes of numbers in the abstract are those of the theorem. The abstract now says that the exponents are finite, since some backgrounds have an infinite exponent.
- The section on the organization said too much about what the middle parts prove. It was corrected.
- A seventh note, on first topplings in the plane, was in the text the reader saw. No proof used it, so it was removed with the one remark that cited it.
- Terms used without a definition (universal seed, workspace, taper, odometer) are now explained where they first occur, and periodic is now said to mean periodic in all three coordinate directions.

After this report two arguments for textbook facts, that the halting problem is undecidable and that counters can simulate a Turing machine, were replaced by citations. The theorem numbers cited from Fey, Levine and Peres, from Lawler and Limic, from Cairns and from Petersen were compared with those texts, and they agree. The number cited from Sipser's book was compared only with lecture notes that follow the book.

---

## Report of the referee on the last part and what it uses (GPT-6.3 Astra), 27 December 2026

This referee also read another note, which is not part of this text. The passages about that note are left out. "Audit sections" are sections of a longer file that is not published. Nothing else is changed in the wording.

**The fraction tests.** Write $p$ for the parameter called $m$ in `farey.tex`. Their threshold is $\Theta(p^5)$. Each of $\Omega(p^2)$ disjoint pairs supplies two slopes within $4/p^2$ of each other. The lines through a common midpoint stay within the switch cost $p$ over length $\asymp p^3$. Taking one lower envelope per parity gives the obstruction. On a sufficiently wide strip a penalized quadratic gives strict progress, including at the boundary. The dyadic game shares subexpressions and uses $O(p\log p)$ states.

**Periodic backgrounds.** Let $T_n$ be the distinct toppled sites after adding $n$ chips at zero, with one fixed stable periodic table and finite stabilization for every $n$. In dimension three the following classification holds for every finite $\beta>6/5$.

- $\log |T_n|/\log n\to\beta$ is attainable exactly for limits of computable rational sequences.
- $|T_n|=\Theta(n^\beta)$ is attainable exactly for reals approximable to error $1/k$ in deterministic time $\exp(O(k))$ on unary $k$.

Both constructions use only heights $0,4,5$. Set $a=1/[5(\beta-1)]$. Starting with all signals in a cube of radius $r$, the two-sided construction produces $\Theta(r^{3+3/(5a)})$ type-position pairs. The point-source comparison uses radii comparable to $n^{1/3}$, giving $\beta=1+1/(5a)$. In the limit case one table works for arbitrarily small exponent losses.


#### Individual verdicts

| Frozen item | Verdict | Audit sections |
|:---|:---|:---|
| `farey` Proposition 2(1) and (2) | CORRECT | 4, 6 |
| `farey` Lemma 3 and the binary fold | CORRECT | 5 |
| `programs` Lemma 3 and Proposition 2 | CORRECT | 8–10 |
| `powers` Lemma 2 and Proposition 3 | CORRECT | 11–12 |
| `farey` implementation and scan from `tilts` | CORRECT | 13–14 |
| `programs` and `powers` Section 1, simulation bounds | CORRECT | 7 |
| `circuits` Theorem 1 | CORRECT | 15–17 |
| `farey` Theorem 1(1) and (2), including necessity | CORRECT | 7–17 |
| `circuits` Theorem 4 | CORRECT | 19 |

#### Remaining gaps

At $\beta=6/5$, $a=1$ makes the spacing inequality $a(1+4/L+1/\lambda)<1$ impossible for any positive depth $L$ and scale parameter $\lambda$. This is a limitation of the construction. The checked arguments give no exclusion at that endpoint, no complete cubic classification for $1<\beta\le6/5$, and no planar classification. General periodic growth need not be represented by a strip game.

---

## Earlier report on Parts 1 and 2 (GPT-6.3 Astra), 26 December 2026

The repair it asks for is made in this text.

## Referee report on `programs.tex`

**Theorem 1 — CORRECT AFTER REPAIR.** The new arguments are correct. The only repair is to the justification for finite stabilization in the cited companion. It changes no statement, rule, or exponent.

### What is proved

Let $T_n$ be the set of sites that topple after adding $n$ chips at zero to a stable periodic background on $\mathbb Z^3$. Require finite stabilization for every $n$. For each finite $\beta>3/2$, the limit $\log |T_n|/\log n\to\beta$ is attainable exactly when a computable rational sequence converges to $\beta$, with no prescribed rate. One fixed cell per exponent suffices, with heights in $\{0,4,5\}$. These examples satisfy $|T_n|/n\to\infty$ along the full sequence.

In the auxiliary model, all signals start on in a cube of radius $r$. Write $N(r)$ for the number of signal-position pairs in the least closure under the rules.

| Item in the frozen TeX | Verdict and reason |
|---|---|
| Necessity, lines 56–64 | **CORRECT.** Legal simulation terminates by hypothesis. Rational log-ratio approximations within $1/n$ give a computable convergent sequence. |
| Example and two-sided bounds, lines 66–79 | **CORRECT.** For diagonal halting bits $b_i$, bounded simulations approximate $3+\sum_{i\ge1}b_i4^{-i}$ in the limit. The tail after digit $i$ is at most $4^{-i}/3$, so effective precision would decide halting. |
| §2, lines 126–239 | **CORRECT.** Transverse contraction supplies the workspace. Each projection either tracks a genuine input to $O(r)$ or comes from a seed and ends at size $O(r)$. |
| Lemma 3, lines 273–326 | **CORRECT.** Delays bound every counter and the unfinished word by $O(1+\sqrt j)$. Every finite stage is adopted. The number of counters is independent of the target. |
| Proposition 2, lines 243–261, 328–551 | **CORRECT.** Short high-slope traces have code spacing much larger than $r/x$. The reverse scaling argument keeps every predecessor resolved and forces an impossible predecessor of time zero. Forward rounding works also for the initial coordinates below $r$. |
| Lemma 4, lines 562–677 | **CORRECT.** Terminal centers force disjoint changes even after enlargement and with varying layers. Stopping the subdivision at the smaller width gives a coloring valid simultaneously in all layers. |
| §5, lines 679–844 | **CORRECT.** With $q=1/(\beta-1)$, a path choosing the outer layer spends at most $r$ units. For $q<1$ width controls the advance. For $q>1$ color changes control the cost. The matching constructions use the old workspace. Cubing the reach gives $N(r)=r^{3\beta+o(1)}$. |
| `circuits.tex`, Lemma 3, lines 257–319 | **CORRECT.** The paired advance shrinks one coordinate and the row rule refills it. At $k=2$ the box has scales $r^2,r^3,r$. |
| `circuits.tex`, Theorem 2, lines 242–334 | **CORRECT AFTER REPAIR** of its Theorem 1 dependency only. The $m=6$ count transfers to a two-sided estimate at $\beta=2$. |
| `circuits.tex`, Theorem 1, lines 58–238 | **CORRECT AFTER REPAIR.** The layout, indicator inequalities, local central limit estimate and height-four bound work. The last citation needs the following correction. |

**Repair at companion lines 233–234.** [Fey–Levine–Peres, Lemma 2.3](https://arxiv.org/pdf/0901.3805v2#page=8) assumes nonexplosion. Lemma 2.4 concerns minima. Put $f=v+\mathbf1_A$ and $\eta=h+n\delta_0$. Immediately before a first legal toppling exceeding $f$ at $p$, the counts $u$ obey $u\le f$ with equality at $p$. Thus $(\eta+\Delta u)(p)\le(\eta+\Delta f)(p)\le5$, a contradiction. Since $f$ has finite support, at most $\sum f$ legal topplings occur. Equivalently cite [Cairns, Lemma 8](https://arxiv.org/pdf/1508.00161v2#page=29).

**Two-sided powers.** The comparison uses radii comparable to $n^{1/3}$, so the log exponent of the rule count is divided by three. The theorem gives $|T_n|=n^{\beta+o(1)}$. If $|T_n|\asymp n^\beta$, some integer $C$ bounds the log-ratio error by $C/\log n$ for all $n\ge6$. Hard-coding that one constant makes $\beta$ computable. Thus the noncomputable example cannot satisfy any two-sided pure power bound.

### What remains open here

This argument leaves the cubic logarithmic spectrum in $(1,3/2]$ unclassified, including the endpoint. Mass conservation excludes exponents below one. The companion realizes $m/3$ for integers $m\ge3$, including $1$ and $4/3$. Which computable exponents admit two-sided bounds remains unclassified even above $3/2$. The paper gives no general limit-existence test for a cell and does not address the planar classification.
