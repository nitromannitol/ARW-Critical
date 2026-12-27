# boundary-heights: check of the text

This report is by an AI model. No person has checked the proof.

[boundary-heights.tex](boundary-heights.tex): source that was reviewed `dac6df5f3a0f7d2cc84d0c5b454c67fc78466936845a5646a3e1677f5b1797c8`, file here `e47a6e69e62dad0ce303d7db91448fb0e79d85793156989dc17d7c69a7ebbffb`. Line numbers in the report refer to the source.

The file here differs from that source as described in its section "Provenance of this text". No theorem and no step of a proof is changed.

Links in the report to files that are not in this repository are removed. Nothing else is changed in its wording.

---

## Report of the referee (GPT-6.3 Astra), 27 December 2026

## C7 referee report · 27 December 2026

**Overall verdict — CORRECT.** The frozen manuscript proves the relation in Ahmed Bou-Rabee’s C7 for the full stated class, including every nearest-site tie. The stronger error $O_{U,z}(h^3)$ is justified. **Required repairs — none. Remaining mathematical gap — none.**

Full proof audit (PDF) · Audit source · Whole-proof check · References and hashes · Compiled manuscript

The frozen source has SHA-256
`dac6df5f3a0f7d2cc84d0c5b454c67fc78466936845a5646a3e1677f5b1797c8`.
It matches `snapshot/SHA256SUMS`. No other frozen TeX was present. I read this source before checking earlier records. The line numbers below refer to that file.

### Findings

| Item | Verdict | Decisive check |
|---|---|---|
| Statement, conventions and finite setting, lines 55–135 | CORRECT | Section C and C7 of the specified survey agree with the law, shift, coefficients and quantifiers. The intact eight-cycle gives the needed face and connectivity after deletion. |
| Lemma 2, lines 137–154 | CORRECT | For a fixed cut forest with $k$ neighbors on the observation side, ranking the $4-k$ possible parent edges gives heights $3,2,\ldots,k$ once each. The two-neighbor contribution is $2B+T$. |
| Green representation (2.2), lines 156–166 | CORRECT | Two sink separations minus mutual separation counts the event that both marks are off the sink twice. All forest counts are divided by $\tau(H)$. |
| Lemma 3, lines 168–261 | CORRECT | A separate first-order inverse-minor argument gives the same $W$, $R$, $t$ and $T$. The Panova–Wilson cut, singleton order and signs check independently. |
| Lemma 4, lines 265–361 | CORRECT | The Schur complement contributes the factor four. The alternating charge gives a uniform inverse-cube estimate on its projected column and an inverse-square bound on the unprojected sum. |
| Lemma 5, lines 365–413 | CORRECT | The alternating part of the singleton counts is controlled. The errors in $T$ and $\rho^{-1}$ are $O(R^{-3})$ and $O(R^{-4})$, respectively, before substituting $\beta$ for $p$. |
| Theorem 1 and (1.1), lines 67–101 and 415–459 | CORRECT | The constant is $(\pi-2)(\pi-1)/\pi$. The common-denominator residual is a negative half-square plus $O(R^{-3})$. Both wiring conventions satisfy the finite premises. |

### What closes the difficult steps

**Notation.** Delete the observation site $o$ from the wired graph $\Gamma$ to form $H$. Its former neighbors are $0,1,2,3$ in east, north, west, south order. Brackets count spanning forests of $H$ in units of $\tau(H)$, with one tree per block and sink $s$. In a two-tree forest write $a_i,b_i,d_i$ for counts with exact mark set $\{i\}$, $\{i,i+1\}$ or the complement of $\{i\}$ away from $s$. Use cyclic indices, $A=\sum a_i$, $B=\sum b_i$, $t_{ij}=[i\mid j\mid kls]$ and $T=\sum_{i<j}t_{ij}$, where $k,l$ are the other marks. Let $G$ be the inverse reduced Laplacian of $H$ restricted to the marks.

**Height convention.** Stable heights here are $0,1,2,3$. Subtract one from the labels of [Jeng, Piroux and Ruelle, (8.13)–(8.17)](https://arxiv.org/pdf/cond-mat/0609284v2#page=41). The old height-three coefficient becomes $2(\pi-2)$ at height two. The other coefficients are $-2(\pi-2)\alpha_3=\pi-8$ and $-2(\pi-2)\beta_3=\lambda$. [Levine and Peres, §2, Lemma 5](https://arxiv.org/pdf/1106.2226v3#page=9) already use the present convention. The deletion classes give
$$
(P_0,P_1,P_2)=\rho(1,1+A,1+A+2B+T),\qquad \rho=\tau(H)/\tau(\Gamma).
$$
An opposite pair alone would force disjoint arcs joining alternating boundary marks in a disk. With two marks remaining connected after deleting $o$, there are two attachments. With two separate marks both edges are forced.

**Independent three-tree derivation.** Pages 3–7 of the audit give the full calculation. For a fixed cut let $c_{xy}$ count signed crossings of $x\to y$, positive counterclockwise. Replace each off-diagonal edge contribution by $-\exp(t c_{xy})$ and keep the diagonal. Let $\mathcal G(t)$ be the inverse and $J=\mathcal G'(0)$ on the marks. Cauchy–Binet with columns $e_x-\exp(-t c_{xy})e_y$ and the opposite parameter in the second factor shows that first derivatives of inverse minors count signed path crossings in ordinary forests in tree units. A rootless cycle contributes at least two powers of $t$.

Write $H_{abc}=J_{ab}+J_{bc}+J_{ca}$. In linear cut order this equals $[ac\mid bs]$. Signed path sums $\nu$ telescope when all three marks are together off the sink. When exactly two are there the path to the sink fixes the winding of the disjoint arc, leaving only $c\to a$ with crossing $+1$. For the fourth mark $r$, put $W_{rb}=[r\mid ac\mid bs]$ and let $m(uw;vx)$ be the derivative of the inverse minor with rows $(u,w)$ and columns $(v,x)$. Summing cyclically over $(u,v,w)=(a,b,c)$ gives
$$
W_{rb}=\sum_{\rm cyc}m(ur;vr)-\tfrac12\sum_{\rm cyc}m(uw;vr)
=G_{rr}H_{abc}-G_{ar}H_{rbc}+G_{br}H_{rac}-G_{cr}H_{rab}.
$$
In the first sum the unwanted forests are $[uv\mid wr\mid s]$. Each occurs twice in the second unhalved sum, with signed path contributions $(\nu_{uv}+\nu_{wr})-(\nu_{wr}+\nu_{vu})=2\nu_{uv}$. This proves the subtraction and its factor.

The two linear orders $0123$ and $3012$ give the two displayed $W$ expansions. In each one the same cut is used after internalization. The plain mixed minors give $R_{ij,k}=[i\mid j\mid ks]$ with positive determinant sign. Splitting according to the tree of $l$ gives $t_{ij}=R_{ij,k}-W_{ik}-W_{jk}$. Expanding with $p_i=a_i+d_i$ gives
$$
\begin{aligned}
t_{01}&=a_0a_1+b_0(p_0+p_1+b_1+b_3)-d_0d_1,\\
t_{02}&=a_0a_2-b_0b_1-b_2b_3+d_0d_2-2d_1d_3,\\
T&=\sum_{i<j}(a_i a_j-d_i d_j)+\sum_i b_i(p_i+p_{i+1}+b_{i+1}).
\end{aligned}
$$
The term $-2d_1d_3$ is necessary. I separately checked [Panova–Wilson, Theorem 1.1 (5)](https://arxiv.org/pdf/1407.3748v1#page=6) against the proof. The denominator is the tree count, the Dyck path has length zero or two, and the derivatives enter with the stated negative sign.

**Uniform error.** The kernel for $4I-\mathrm{Adj}$ is one quarter of the walk kernel. The dipole potentials are $O(R^{-1})$ on the boundary, and the alternating charge has vanishing first moment as well, giving $O(R^{-2})$. The maximum principle uses a separate copy for each wired step. Stopped reflection gains one further inverse power for differences at the marks. Symmetry of the inverse and the bounded projected resolvent give (3.2) and $\mathbf1^\top Gu=O(R^{-2})$.

In particular, $p_i-p=(-1)^i\delta+O(R^{-3})$ with $\delta=O(R^{-2})$. The exact identity $\mathbf1^\top Gu=4\sum_i(-1)^i a_i-12\delta$ rules out an uncontrolled order-two term in $\sum_i(p_i-p)a_i$. The proof needs only boundedness of $A$, with no asymptotic expansion for $A$. Solving for the coefficients by eliminating $A$ and requiring a double zero at $B_*=\pi(\pi-3)/(\pi-2)$ gives exactly
$$
\rho^{-1}\!\left(\lambda P_0+(\pi-8)P_1+2(\pi-2)P_2-
 \frac{(\pi-2)(\pi-1)}{\pi}\right)
 =-\tfrac12(B-B_*)^2+O(R^{-3}).
$$
Here $B-B_*=O(R^{-2})$ and $\rho\le1$. Centered wired boxes give the constant on the plane.

**Domain and limit.** For $d=\operatorname{dist}(z,\partial U)>0$, set $R=d/(2h)$. The furthest point of any incident step is at most $d/2+(1+1/\sqrt2)h$ from $z$. For exterior-endpoint wiring, the signed-distance collar connects the exterior lattice sites to the exterior at depth $3h$, where rounding paths and resolving diagonals is safe. A finite exterior tree through the outgoing endpoints suffices for planar contraction. For [directed boundary hits](https://arxiv.org/pdf/2607.26169v1#page=5), truncate each outgoing step at its first hit and contract along the Jordan boundary. These checks allow nonconvex domains, tangencies and all ties. Thus for $D_j=P_j-P_j^\infty$ the exact C7 conclusion is
$$
\frac{48-12\pi+5\pi^2-\pi^3}{2(\pi-2)}D_0
 +(\pi-8)D_1+2(\pi-2)D_2=O_{U,z}(h^3)=o(h^2).
$$

### Verification, repairs and limits

- **Computed.** Exact forest enumeration on five small graphs agrees with the counts and all 52 inverse minors and derivatives per graph. On the wired $3\times3$ square direct burning gives $(9600,22272,32000,36480)$ out of $100352$. On the two unequal rings all twelve $W$ counts are positive. The raw counts for $W_{02},W_{01}$ are $9,2964$. Formal polynomial checks include both cut orientations. Numerical rectangles serve only as diagnostics.
- **Reference limitation.** The public reader did not expose the ISID preprint of Athreya and Járai, and automatic approval review rejected a direct PDF download under the external-communications restriction. I could not check that printing’s labels directly. [Járai–Werning, pp. 1–2](https://arxiv.org/pdf/1110.4523v2#page=2) explicitly attribute the increasing-cube limit to them in the needed convention. [Járai, Theorems 6.3(i) and 6.4](https://arxiv.org/pdf/1401.0354v3#page=58) prove the needed implication. Page 12 of the audit also proves one-site box convergence directly.
- **Optional editorial changes only.** At lines 192–194 specify the counterclockwise orientation from the last inner mark to the first as in [Kenyon–Wilson, §6](https://arxiv.org/pdf/1107.3377v2#page=19). At lines 431–433 one can cite Járai’s two theorems in the present labels. Neither change affects the proof. No source edits were made.
