# random-routing: check of the text

This report is by an AI model. No person has checked the proof.

[random-routing.tex](random-routing.tex): source that was reviewed `1b7fe727d4a079bafdf7af8029e9fc5467df17ceda68065fd10aebda0986034c`, file here `b03280ed45c1488c12a1096782f21f36e445218ed0515d7329a9680ed4061d64`. Line numbers in the report refer to the source.

The file here differs from that source as described in its section "Provenance of this text". No theorem and no step of a proof is changed.

Links in the report to files that are not in this repository are removed. Nothing else is changed in its wording.

---

## Report of the referee (GPT-6.3 Astra), 27 December 2026

## Independent referee report on B2

**Overall verdict — CORRECT.** Theorem 1 and Lemmas 2–9 prove all the
single-avalanche exponent tests in the supplied B2 for the stated product
background and centered step sets. The bounds are by positive constant
multiples. **Required mathematical repairs — none. Remaining mathematical
gap — none** for these tests. No assumption on compactness of the cluster,
independence of different descendant fields or continuous-noise limit is
needed.

**Reviewed on 27 December 2026** against `BRIEF.md`, lines 5–22.
The frozen source is `snapshot/avalanche.tex`, lines 1–639. Its SHA-256
matches `snapshot/SHA256SUMS`.

`1b7fe727d4a079bafdf7af8029e9fc5467df17ceda68065fd10aebda0986034c`

The full proof audit includes a self-contained check of
the external mathematical input, detailed stopping and moment calculations,
and exact finite cases. PDF · TeX ·
hashes

### Decisions by source location

The source uses a common counter for the theorem and lemmas.

| Claim and lines | Verdict | Decisive check |
|---|---|---|
| Model and invariance, 50–91, 165–171 | CORRECT | Layerwise modular translations preserve fresh product heights. The initial event has probability $1/b$. |
| Lemma 2, One layer, 173–209 | CORRECT | The routed conditional means sum exactly to $Z_j$. A selected batch can send zero or one grain. Overlapping parent sets have bounded degree. |
| Lemma 3, Successive inputs, 211–248 | CORRECT | For each label the shifted fresh heights are independent uniforms across children. Marginal path laws suffice for survival, support and duration mass monotonicity. |
| Lemma 4, Walk estimates, 252–292 | CORRECT | Meetings are at equal times and include time zero. The direct proof in the audit handles both periods and the spatial tail. |
| Lemma 5, Spatial moments and support, 294–381 | CORRECT | The preliminary bound on $\mathbb E Q_n$ is $O(G_n)$. The routing variance telescopes. For rounding, a pointwise variance bound and exact routed mass control the mixed cube term. |
| Lemma 6, Survival and duration, 385–434 | CORRECT | Bound the overshoot by $bu$, stop at bounded horizons, then restart on an event measurable at the intermediate time. The duration masses are nonincreasing. |
| Lemma 7, Moments and total size, 436–494 | CORRECT | Disjoint first visits control high occupations by truncated terminal mass. Integration works for every real $q>2$. A time block supplies both lower bounds. |
| Lemma 8, Maximum displacement, 498–541 | CORRECT | Far inputs still have to survive. Both shorter intervals improve the exponential bound by a factor of at least $361/350$ in its argument. |
| Lemma 9, Conditional orders, 543–584 | CORRECT | The short extinction window controls small positive mass. Prove the odd-count estimate first on survival to $n-1$, then transfer it. |
| Theorem 1 and abstract, 33–45, 94–124, 586–598 | CORRECT | Interpolation in the size threshold and inversion of the dimension-three logarithm give both tables. |
| Choice of vertical, 600–609 | CORRECT | The reference axis matters. Fixed nonzero drift changes the fixed-axis radius power on the line. |

### Coverage of B2

Here $d=m+1$ is total dimension. A toppling sends all $b$ grains.
Start with independent uniform stable heights and condition the added grain
to topple the origin. $T>n$ means $Z_n>0$. Size counts topplings with
multiplicity, $S_H$ uses layers $0,\ldots,H-1$, and $R$ maximizes transverse
distance over **all toppled sites at all depths**. All claims below concern
unbounded transverse space. $Z_n$ counts topplings in layer $n$, $A_n$
counts distinct toppled sites there, and $O_n$ counts odd arrival sites. The finite-cylinder assertion is stationarity.

| Two-sided order | $d=2$ | $d=3$ | $d\ge4$ |
|---|---|---|---|
| $\mathbb P(T>n)$ | $n^{-3/4}$ | $n^{-1}\sqrt{\log n}$ | $n^{-1}$ |
| $\mathbb P(S>s)$ | $s^{-3/7}$ | $s^{-1/2}(\log s)^{1/4}$ | $s^{-1/2}$ |
| $\mathbb P(R>r)$ | $r^{-3/2}$ | $r^{-2}\sqrt{\log r}$ | $r^{-2}$ |
| $\mathbb E S_H^q$ | $H^{(7q-3)/4}$ | $H^{2q-1}(\log H)^{-(q-1)/2}$ | $H^{2q-1}$ |
| $Z_n$ on survival | $n^{3/4}$ | $n/\sqrt{\log n}$ | $n$ |
| $A_n,\ O_n$ on survival | $n^{1/2}$ | $n/\log n$ | $n$ |
| $Z_n/A_n$ on survival | $n^{1/4}$ | $\sqrt{\log n}$ | $1$ |

- **Diagonal law.** Independent fair choices of $\pm1$ at $b=2$ use the
  correct parity class. The four conditional powers are $3/4,1/2,1/2,1/4$.
  The conditional bounds hold with probability at least $1-\epsilon$
  between positive multiples depending on $\epsilon$. $O_n$ includes sites
  with odd arrivals that fail to topple.
- **Three children.** Both independent uniform choices from $\{-1,0,1\}$
  and a uniform distinct pair per batch satisfy the entire $d=2$ column.
  For offsets translated by an integer $v$, the count laws persist and
  the radius column holds about $x=jv$ at depth $j$. With $v\ne0$ and an
  unchanged vertical, the radius tail has order $r^{-3/4}$.
- **Higher dimensions.** For each fixed $m\ge2$ the proof covers $b=2$
  and, separately, $b=2m$ independent uniform draws from the $2m$ nearest
  transverse neighbors. At $m=2$ the logarithms above apply to both.
  The size threshold in the tail comparison is of order $n^2/\sqrt{\log n}$ there, giving power
  two when counting transverse dimensions as in the question.
- **Moments and normalization.** Every fixed real $q\ge1$ is included,
  with $\mathbb E S_H=H$. Removing initial conditioning multiplies the
  positive tails and raw moments by $1/b$ and preserves the conditional
  statements. Counting outgoing grains multiplies toppling mass by $b$.
- **Noise and duration.** For $b=2$ the increment of $2Z$ is a sum of
  independent fair signs given the past and incoming routing, before
  conditioning on survival of the receiving layer. The discrete
  first-passage tail is proved, along with
  $\mathbb P(T=n)\asymp\mathbb P(T>n)/n$. In $d=2$ the mass power is $7/4$.
  The rule that can retain one grain and its reported effective density
  exponent near $1.78$ are outside the theorem. B2 needs no continuous
  noise limit, scaling function or pointwise equivalent. None is inferred,
  nor is there a claim about B3.

### Evidence and limits

Exact rational enumeration gives $\mathbb P(T>2)=25/32$ and
$\mathbb E\sum_x U_2(x)^3=73/64$ on the diagonal. At depth three the cube
splits as $7/64+279/512+315/512=325/256$ in the order initial, routing,
heights. The transition checks and
conditional checks include both
three-child laws, both batch conventions in sample dimensions and stopped
identities. They are finite checks. The proofs supply the asymptotics.
The two transition and
conditional scripts use only the Python
standard library. The PDF build uses Pandoc and pdfLaTeX.

**Source limitation.** The frozen folder contains just this TeX and its
manifest. The full surrounding problem file, other TeX, the cited book and
the cited papers are absent. I used the B2 text in the brief and the local
paper-audit restriction. Exact external page, equation and figure
attributions are **UNDECIDED** as bibliographic facts. The historical
statements agree in scope with the supplied B2 where it describes them.
No mathematical step relies on those attributions. The audit proves the
walk facts directly and rederives the calculation credited to the heat
paper. A self-contained editorial option is to use the audit's proof of
Lemma 4 in place of the book invocation at lines 283–287.
