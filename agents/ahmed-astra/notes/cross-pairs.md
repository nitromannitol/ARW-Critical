# Smoothed occupation and neighboring sites in different trials

Working estimate using notes/rare-arrivals.md. The observation is a pole of heat time $m\ge t$, denoted $w$. Use the same localizations, order of small parameters and clipping errors. In this note a bar on a sum denotes its expectation under the observation tilt $\mathbb Q$, except that mean trial kernels are computed first under their original law given the past. Write
$$
 \begin{split}
        B&=\mathbb E_{\mathbb Q}\sum_j\sum_y w(y)1_{F_j}(y)(P*V_j)(y),\\
        U_0&=\mathbb E_{\mathbb Q}\langle w,W\rangle,\\
        Y&=\mathbb E_{\mathbb Q}\langle wW,H_S* W\rangle,\qquad
        Z=Y+\mathcal R+E_2.
 \end{split}
$$
Here $\mathcal R$ is the weighted number of old pending jumps and exceptional nodes, $E_2$ the weighted cost of exceptional roots in the path comparison, and $S=t^\epsilon$. The earlier sites $F_j$ absorb a fresh trial, and $V_j$ is its actual new set of sites. Trials start at distinct sites. Denote by $\chi$ the mean range of a single unabsorbed trial including artificial killing. Assume the high block moment with sufficiently many powers fixed in advance. We seek
$$
                  Y+\mathcal R\le C(B+\chi^{-1}U_0+E_2)+O(t^{-A}).     \tag{1}
$$
This statement assumes the inductive small-scale estimates used to validate the marks, and that the omitted trial terms have sufficient polynomial margins. It concerns spatial weights. The number of old hits in a box without weights would not suffice.

## Which interactions have already been estimated

We may use the following for any fixed shifts $a$ of length at most $t^{1/6}$, by (5)–(10) of notes/rare-arrivals.md:
$$
  \overline{\sum_{j,y} w(y)1_{F_j}(y)T_{F_j}(y+a)}
       \le C Z+O(t^{-A}).                                           \tag{2}
$$
Here $T_F$ is the actual mean visit kernel from a given root with absorption before clipping. The weight can be at either site by smoothness. The number of fresh starts in the heat window, denoted $U$ in that note, is at most a constant times $\mathcal R$ up to negligible or external terms. More generally (2) permits convolution in the shift by a bounded positive measure with high moments, including kernels centered at zero with moments of order $j$ bounded by $C_j S^{C_0 j}$ through any fixed order needed. Fix $\epsilon$ sufficiently small for this use, then take the moment sufficiently large. Throughout one can cut shifts at $t^{1/8}$ with arbitrarily high polynomial accuracy. For any single larger shift the crude bound needed for the tails comes from $\sum V_j\le1$ after applying trial replacement and (1) there against any unit-mass test weight of the same supremum. In a kernel with several displacements, keep the weight at the actual output for these tail estimates, even if that output has a very large offset from the site with the factor $T_F$.

We need one extension of (2). Let
$$
 G_S=\int_0^S H_v\,dv,\qquad b_F(z)=(G_S*1_F(z)-C_*)_+ .
$$
For sufficiently large $C_*$ independent of the dimension, for $|a|,|a'|\le t^{1/7}$ we have
$$
  \overline{\sum_{j,y} w(y)1_{F_j}(y)T_{F_j}(y+a)b_{F_j}(y+a')}
       \le o(1)Z+O(t^{-A}).                                         \tag{3}
$$
We spell out the estimates because a bound by $S$ for the extra factor would cause a loss growing with the induction scale.

By the potential estimate following (9) in notes/rare-arrivals.md we can choose a field $D_*(z)$, zero except in the effective balls of **large** marks and bounded on those balls by a fixed power of the largest effective radius there, such that $b_F(z)\le D_*(z)$ in the interior for every prefix $F$. Indeed sum the part on a fixed ball in absolute value. In the polynomial range of radii in (5) of notes/annuli.md, use (8) there and the propagated high-supremum-cutoff estimate for the remainder with cost at least $D^4$. For the larger annuli use (7) there. In this use of the estimates the test kernels need not include the ones that require the fixed-radius mark for $P I$. For the integral $G_S$ the tail beyond $S^6$ is negligible. Enlargements of the marks by fixed powers as needed below can be included in the original parameter choice. For times and radii whose failures would exceed the polynomial bounds used in the procedure one loses only the already discarded global exceptional set. In particular $D_*$ can be bounded by a polynomial in $t$ with exponent independent of dimension.

Apply the far and near decomposition in the proof of (5) of notes/rare-arrivals.md. In the long part the predictable $1_{F_j}(y)b_{F_j}(y+a')$ can be increased after trial replacement to $1_W(y)D_*(y+a')$. This gives a contribution $o(1)Y+O(t^{-A})$. Indeed for a mark of cost $l$ at a given center, with $l$ through a small constant times $\delta d\log t$, use (3) there on the mark, dropping $1_W$. Its ball and the choices of center for a mark effective at a specified site cost at most $\exp(\eta l)$ each including all fixed polynomial factors. This holds by the cost bounds on large marks. Sum over the dyadic radii, paying by the exponential in (3) there, then use the energy estimate there for the remaining heat. If the cost exceeds that threshold, use (2) there with weight $w$ shifted by the given displacement, or with $w$ itself and a test for any covering mark. Covering the large radii is allowed because their costs dominate $d^2\log r$ and a small positive power of $r$. The probability sum over all possible centers covering the site is at most the exponential of minus half the first cost threshold. The combined test is supported in a ball of radius at most $2t^\rho$ at the translate, so (2) there gives an error $O(t^{-A})$ with every required polynomial margin. In the latter estimate simply bound the long contact factor by the same comparison with $W\le1$. Any tails from the long kernel are paid with extra powers in (3) of notes/annuli.md.

For the short part we need, up to fixed shifts of the arguments, the potential of $1_W D_*$ at the start $o$. More precisely the positive upper bound is
$$
                    \sum_z K(z)\,W(o+z-a)D_*(o+z-a+a')
$$
where $K$ is the truncated near profile from that earlier proof. It is $o(1)$ plus a fixed polynomial cost on enlarged large marked balls at $o-a$ or $o-a+a'$. To verify this, for the displacements in the first polynomial range $|z|\le D^C$ enlarge all relevant effective radii to include that extra distance. The polynomial cost of the mass of $K$ can be absorbed into the new power. For a dyadic annulus of radius $R>D^C/2$, separate $D_*\le R$ and $D_*>R$. In the first case multiply the annular row bound on $W$ by $R$, paying a summable $o(1)$ over the good annuli and polynomial costs on the marks for failed annular bounds. In the second case there is a large mark of radius $r$ such that $R\le r^{C'}$ by the polynomial bound on $D_*$. Enlarge its effective radius by $2r^{C'}$ to cover the shifted start. The annulus costs at most $C R^2$ times its largest $D_*$ value, so merging over all such radii still costs only a power of the maximum covering radius in the enlarged assignment. For enlargements use also that $R\le S^6$. Thus very large radii need be extended by at most $2S^6$, keeping them below the predetermined polynomial $t^\rho$. Bound this near term by (9)–(10) there. This proves (3) with room to convolve by signed kernels of bounded absolute mass after the same spatial truncation.


## Old emissions and the mean intensity of jumps

Each pending jump created by an old hit is one of at most two from that hit. A proposed step from a pending old jump has conditional probability bounded by $P*1_F$ of making an immediate old hit. Thus its total contribution to $\mathcal R$ is at most $\mathcal R/4+o(1)Z+O(t^{-A})$ by choosing the threshold $e_0$ of notes/annuli.md sufficiently small, then using (9) of notes/rare-arrivals.md for the fixed or larger marks. This uses conditional replacement on the step and the weight change by a bounded ratio. For jumps from a fresh trial count all its hits to earlier sites. Prior to clipping the mean departure profile $g_F$ satisfies
$$
       u T_F\le g_F\le C T_F+ T_F*L,\qquad
                         \|L\|_{1,k}\le C_k/D                         \tag{4}
$$
for the fixed $k$ needed here. The lower bound follows on the first arrival. For the upper bound cut at the block containing the source as for (6) of notes/rare-arrivals.md. In the single-site case the source is its own block entrance and gives only a bounded diagonal, and the nonsingleton case is bounded using the unrestricted block in which the smaller root block is contained. It costs $O(1/D)$ with the indicated weights by (1) of notes/late-rewards.md and the bound at threshold one there. More precisely this last bound uses a sufficiently high fixed block moment, as is assumed throughout.

The conditional intensity of old hits from such jumps is at most $1_F\cdot(P*g_F)$. Use (4), then (2) for the second term and the actual visits after trial replacement for the first term. The result, including all exceptional sources, is
$$
                    \mathcal R\le C(B+E_2)+o(1)Z+O(t^{-A}).           \tag{5}
$$
For example if hits in an interrupted trial are retained, they are dominated by the full counts of that trial. Its separate postponed work is a contribution to $E_2$. This comparison also gives
$$
  c U_0-O(t^{-A}) \le \mathbb E_{\mathbb Q}\langle w,J\rangle
        \le C U_0+C\mathcal R+O(t^{-A})
$$
when interrupted work corrections at fresh sites cost $O(t^{-A})$. Here $J$ denotes all physical departures. For the upper bound move $w$ over the shifts in $L$ and then use the trial replacement. All first-stage trial estimates are with fixed moment margins before clipping.

## Discrete mass balance and smoothing

Write $v_F$ for the row of the sum of open chains starting at the current trial root, $b'_F$ for the connected terminal matrix of visited sites, and $M'_F$ for the nonterminal one. The identities and estimates of holes.tex give
$$
 v_F(I-M'_F)=\delta_o,\qquad v_F b'_F=T_F,\qquad v_F 1_F=0,\qquad
 v_F\le\delta_o+C T_F*L_0,
$$
where $L_0$ has bounded mass and all the fixed weighted moments needed. The last bound follows by isolating a last piece, using a dummy leaf at its root and counting all possible distinguished outgoing slots of the full block at the last piece. The unrestricted kernels, with primes, have
$$
 t_0=\textstyle\sum M'\ge c,\quad
 1-t_0=(\textstyle\sum b')/\chi,\quad
 \|b'-\delta\|_{1,k}+\|M'-t_0P\|_{1,k}\le C_k/D.
$$
One needs the following two-displacement version of the row comparison in that proof:
$$
 \begin{split}
 |b'_F(z,x)-b'(x-z)|&\le\sum_{y\in F} k_1(y-z,x-z),\\
 |M'_F(z,x)-M'(x-z)+M(x-z)1_F(x)|
                 &\le\sum_{y\in F} k_2(y-z,x-z)
 \end{split}                                                         \tag{6}
$$
for $z\notin F$, with $M$ the original kernel for a single nonterminal piece. The simultaneous displacement kernels are nonnegative of mass $C/D$ even with any needed fixed power on either displacement. In the proof there retain the output coordinate before summing rather than summing it out, and use the path weight insertion with $k$ instead of six, increasing the free-variable norm parameter and the block moment exponent in advance. The choices made in the absolute bounds are unaffected by keeping this output and summing over it in the final weighted norm. We also have $M\le C P+L_1$ with $L_1$ subject to (4)'s bound on $L$.

In (2) one may now use $v_F$ in place of $T_F$, at the same cost bound, using also one charge per fresh start. The same replacement in (3) is permitted with an $o(1)$ prefactor by the mark estimate at starts. Consequently
$$
 \overline{\sum_j\langle w1_{F_j},P*v_{F_j}\rangle}
             \le C B+o(1) Z+O(t^{-A}).                               \tag{7}
$$
Indeed $T_F-v_F=v_F(b'-\delta)+v_F(b'_F-b')$. For the first term use (2) and the norm of $b'-\delta$. For the other use (6), dropping the additional requirement of the final $1_F$ after retaining the $1_F$ at the charged site. Pay by (2) at the indicated relative displacements. The shifts of $w$ are harmless, and all costs are $O(Z/D)$ up to the allowed errors. This same argument with $H_S$ in place of $P$ gives the comparison for
$$
          \overline{\sum_j\langle w1_{F_j},v_{F_j}H_S\rangle}.
$$
The latter is at least $cY-o(1)Z-O(t^{-A})$. To see this, use trial replacement on $T_F$ against the earlier sites, which are predictable. In expanding the square for $Y$, pairs in different trials can be counted with the weight at the earlier site for both orientations by the bounded ratio and the heat tail. Pairs within a single actual trial cost at most $\|H_S\|_\infty\max_j |V_j|$ in total since $W\le1$ and $\sum w=1$. This is smaller than any required fixed power of $1/t$ by the polynomial trial cutoff and large dimension.


For each trial, since $v_F$ vanishes on $F$, write the exact identity
$$
 \begin{split}
    \langle w1_F,v_F H_S\rangle
       &=\langle w1_F,v_F(P-I)G_S\rangle ,\\
    v_F(P-I)
       &=\frac{1-t_0}{t_0}v_F-\frac{\delta_o}{t_0}
          +\frac1{t_0}v_F(M'-M'_F)
          +v_F(P-M'/t_0). 
 \end{split}                                                          \tag{8}
$$
In this identity the weight on the earlier site is not differentiated. We bound the four terms separately.

* The first has prefactor $\le C/\chi$. Move the weight in $G_S$ after restricting to jumps of length at most $S^6$, and use $G_S*1_F\le C+D_*$. The part with constant contributes at most $C U_0$ before the prefactor by the bound on $v_F$, the distinct starts being visits themselves. For the $D_*$ term the same bound follows. To justify it, first dominate by $b_F$ plus the constant in the sense that it is enough to treat the **actual predictable** excess $b_F$ in this calculation. Use $v_F\le\delta_o+C T_F*L_0$ and trial replacement against this predictable cost. Increase it to $D_*$ only after replacing $T_F$ by actual $V_j$. The starts are included in $W$. For a translated $D_*$ against $W$, apply (2) in notes/rare-arrivals.md at heat scale $m$, retaining the first-disclosure locations. Small-cost marks at each possible center are paid by the exponential times the total weighted visits shifted by the support. The large-cost ones are bounded using the disclosure indicator at most one. As before enlarge support by a fixed factor for the cover and sum the polynomial factors. This bounds the result by $C U_0+O(t^{-A})$. One can also truncate $L_0$ at $t^{1/8}$ first. The total from this line of (8) is $C U_0/\chi+O(t^{-A})$.
* The second is nonpositive.
* For the third, use (6). In the main part $M(x-z)1_F(x)$, the cost after carrying $w$ to $x$ has multiplier $(G_S*1_F)(x)\le C+b_F(x)$. Use (7) for the $P$ component and (2) for $L_1$. For the excess $b_F$, apply (3) with $v_F$ in place of $T_F$. The result is at most $C B+o(1)Z+O(t^{-A})$. For the remaining term from $k_2$, move $w$ across $G_S$ and then between the two displacements of this kernel. Use (2)–(3) with the appropriate shifts, retaining $1_F$ at the first argument and testing $C+b_F$ at the second. The mass $O(D^{-1})$ gives $o(1)Z+O(t^{-A})$.
* For the last term $L=P-M'/t_0$ has zero total mass, is invariant, and has sixth weighted norm $O(1/D)$. Thus
$$
                         \|L*G_S\|_1=o(1).
$$
For instance for the zero-mass kernel subtract the multiple of $P-\delta$ that cancels second moments as in Section 5 of holes.tex. Its convolution integral telescopes with bounded cost. For the remainder integrate the bound $C\min(1,D^2/v^2)$ and the $o(1)$ improvement at every fixed positive multiple of $D$, both times its sixth weighted norm, using the same change of scale $v/D$ as there. This works uniformly for every upper time $S$. For truncating spatial shifts use the crude weighted norms of $G_S$ and $L$, costing $C_k(1+S)^{k+1}$ for displacement power $k$. Thus (2) with $v_F$ gives $o(1)Z+O(t^{-A})$.

Combining (8) and the preceding lower bound for the left side yields
$$
                    Y\le C(B+U_0/\chi)+o(1)Z+O(t^{-A}).
$$
Together with (5) this proves (1).

The mass term $U_0/\chi$ is allowed here because the unabsorbed trial has mean terminal excess per visited site $(1-\kappa\,\mathbb E J_{\rm trial})/\chi$. The expected number of jumps in that formula is at most $C\chi$ by (4), so this coefficient is at least $1/\chi-C\kappa$. One can pay an arbitrarily small fixed multiple of $U_0/\chi$ if the other terms in the terminal comparison have a sufficiently small prefactor in front of $Z$.

