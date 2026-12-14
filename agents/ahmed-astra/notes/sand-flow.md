# A sufficient bound for the stochastic sandpile via descendants of additions

Work on any finite set with substochastic kernel $P$ of spectral radius less than one, with missing mass sent to the sink. Denote the stable states by $\eta\in\{0,1\}^V$, and write probability measures as columns. Write $A_i$ for one addition and stabilization at $i$, $B_i=\sum_jP_{ij}A_j+(1-\sum_j P_{ij})I$. In this notation $A_i^2=B_i^2$ for the terminal distribution. When counting jumps the former side additionally gives two jumps at $i$. All means and higher moments used at fixed volume are finite. Each particle can be given a walk continued until exit.

Let $L_i\delta_\eta$ be zero for $\eta_i=0$ and otherwise the point mass at $\eta-e_i$. Set $R_i=(I+B_i)L_i$, a nonnegative operator of column sums zero or two. Fix the target $x$, and denote the mean jumps at $x$ from an additional particle at $i$ by $h_i(\eta)$, extended linearly to measures. It vanishes for $\eta_i=0$, and is increasing as a function of the bits by monotonicity of the odometer. Stabilize the two children of a toppling in order, waiting to deliver the second until the first has finished. For every measure $\nu$ this gives
\[
 h_i(\nu)=2\mathbf1_{\{i=x\}}\|L_i\nu\|+\sum_j P_{ij} h_j(R_i\nu). \tag{1}
\]
Here $\|\cdot\|$ denotes total mass. Indeed the two starting states at the children have unnormalized laws $L_i\nu$ and $B_i L_i\nu$ when the respective destinations are independent.

Use homogeneous Poisson input of density $p$, and let $\mu=\mu_p$ be its stabilized distribution and $g_i=h_i(\mu)$. With one extra particle at $k$, let $w_i^k$ be the expected counting measure on states just before its delivery or the delivery of a descendant at $i$, excluding the particles held back. Use the order of descent above, so that every such state is stable. Then
\[
 w_i^k=\mathbf1_{\{i=k\}}\mu+\sum_j P_{ji} R_j w_j^k,\qquad 
 W_i=\sum_k w_i^k.
\]
This formula is also obtained by summing over tree depths. It does not require independence of different visits. The sum of all the masses for one source is bounded by one plus the expected total number of jumps after this addition. The matrix of this recursion has spectral radius less than one, since the sum of its nonnegative powers has finite column sums, as can be seen by taking every possible starting state. In particular,
\[
 2\|L_iW_i\|=\partial_p\,\mathbb E_p u_V(i).
\]
For this formula differentiate independent Poisson inputs by the addition identity and stabilize the additional particle last.

## A weighted estimate

Put $F^k_{ij}=P_{ij}h_j(R_iw_i^k)$, a nonnegative flow. By (1) its outgoing minus incoming sum at $i$ is $\mathbf1_{\{i=k\}}g_k-2\mathbf1_{\{i=x\}}\|L_iw_i^k\|$. The sink term has mass $g_k$. On a subgraph of the nearest-neighbor lattice write $r_i=1+|i-x|_\infty$. For every real $m\ge1$, multiply by $r_i^m-1$ and sum over $k,i$. This gives
\[
 \sum_i(r_i^m-1)g_i
 =\sum_{k,i,j}(r_i^m-r_j^m)F^k_{ij}
 \le m\sum_i r_i^{m-1} h_i(W_i). \tag{2}
\]
Only edges for which $r_i>r_j$ are used for the upper bound. In particular there is no factor counting the source sites.

The same estimate applies if $w_i^k$ is replaced by any collection of **nonnegative** measures $v_i^k$ satisfying
\[
 (A_i-B_i)v_i^k=0,\qquad L_i\left(\mathbf1_{\{i=k\}}\mu+\sum_jP_{ji}v_j^k-v_i^k\right)=0.
\]
In fact $h_i(v_i^k)=\mathbf1_{\{i=x\}}\|v_i^k\|+\sum_j P_{ij}h_j(v_i^k)$ by expected mass balance and the first condition. To see this, the two sides of the first condition have identical mean occupation vectors. The processes differ in the initial distribution of one particle, and that particle reaching the same destination by a forced initial jump gives the right side of the identity. Invert $I-P$ in the balance law. Use the second condition for the incoming flow and use $P_{ij}h_j(v_i^k)$ in place of $F^k_{ij}$. Existence of these nonnegative measures for Poisson inputs is **not** established.

## Quantitative sufficiency

Take $V$ to be arbitrary cubes with killing, and $0<p<\rho_c$. Suppose the following estimate holds with constants independent of $V,i,x$ for some $m>2d$ and $0<\epsilon<1/(m+d)$,
\[
 h_i(W_i)\le C_\epsilon g_i^{1-\epsilon}. \tag{3}
\]
It suffices to assume this for $i$ beyond a fixed distance of $x$, provided the contribution of the remaining sites on the right of (2) is uniformly bounded. Then $\sum_i r_i^m g_i\le C_m$. Indeed $g_i$ is uniformly bounded by the subcritical one-site moment estimates from the Poisson likelihood ratio for one extra particle. Absorb $\sum_i g_i$ into $\tfrac14\sum_i r_i^m g_i$ plus a bounded term. Apply Young's inequality
\[
 m C_\epsilon r_i^{m-1}g_i^{1-\epsilon}
 \le \tfrac14 r_i^m g_i+C r_i^{m-1/\epsilon}
\]
and use summability of the second term.

Another sufficient estimate, on a compact subcritical interval $[p,b]$ with $b>p$, is
\[
 h_i(W_i)\le C_\epsilon(g_i^{1-\epsilon}+\partial_t g_i),\qquad p\le t\le b, \tag{4}
\]
where all measures use density $t$, $m$ is an integer greater than $2d+1$, and $0<\epsilon<1/(m+d)$. Write $G_j=\sum_i r_i^j g_i$. For $1\le j\le m$ the same absorption gives $G_j\le C_j+C_j'\partial_tG_{j-1}$ with positive $C'_j$. Now $\int_p^b G_0(t)\,dt$ is uniformly bounded since $G_0$ differentiates the target mean. Successive integration on slightly shorter intervals gives $\int_p^a G_m(t)\,dt\le C$ for some $a>p$. At each step choose the upper endpoint in a discarded interval where $G_{j-1}$ is at most its average there. For the pointwise conclusion at $p$, use $g_i'\ge-g_i^{1-\epsilon}$ and Young's inequality to get $G_{m-1}'\ge-C(1+G_m)$. Integrate to an upper endpoint with bounded $G_{m-1}$ in $(p,a)$.

Either hypothesis thus gives a moment of order $j>2d$ for the spatial profile $g$ in infinite volume. Use the common stacks and apply Fatou to the nonnegative increments on increasing cubes. The extra jump at $x$ from the source $i$ with common stacks has the same expectation as the corresponding experiment on the terminal bits with fresh stacks, by delaying this particle. Write $D_i(x)$ for the increment in the common stacks. Translation and the moment estimate give
\[
 \sum_x (1+|x|_\infty)^j\mathbb E D_0(x)<\infty.
\]
Since $\sup_x\mathbb E|D_0(x)|^s<\infty$ for every finite $s$, interpolation and Hölder summation give $\sum_x\|D_0(x)\|_{2+\gamma}<\infty$ for some $\gamma>0$. In detail one can choose the interpolation exponent $\alpha$ on the first moment as near to $1/2$ from below as desired. The summation needs $j\alpha/(1-\alpha)>d$. Therefore the total response has a moment strictly higher than two. This suffices for the central limit theorem via the martingale proof in results/influence.tex.

The estimate (3) would follow if for some sufficiently large finite $a$, uniformly in the cube and $i$,
\[
 W_i(U)\le C \mu(U)^{1-1/a}
\]
for increasing events $U$ requiring occupancy at $i$. Integrate over $U=\{h_i>t\}$ and use Jensen's inequality for the jump process under $\mu$, which has arbitrarily high moments by the subcritical bound and the add-one likelihood. For instance integrate $\min(g_i/t,C_s/t^s)^{1-1/a}$, splitting at $t=g_i^{-1/(s-1)}$ when $0<g_i<1$. This gives power $1-1/a-1/(a(s-1))$. Taking $U=\{\eta_i=1\}$ shows that this assumption itself would imply uniform boundedness of the density derivative of the one-site mean. At present the assumptions are unproved.

