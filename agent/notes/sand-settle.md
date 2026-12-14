# Local modifications of a paired sandpile in the subcritical regime

All statements here concern nearest-neighbor cubes with killing in dimension $d\ge2$, homogeneous initial Poisson intensity $0<p<\rho_c$. Constants may depend on $p,d$, uniformly on a compact interval by the upper endpoint for tail bounds. Use column notation. In particular $A_i$ is an addition and stabilization, $B_i=\sum P_{ij}A_j+(1-\sum P_{ij})I$ and $A_i^2=B_i^2$ on terminal laws. Write $\mu$ for the stable law at $p$. For target $x$ let $h_a$ be the expected jump count at $x$ caused by one input at $a$ on stable states and $g_a=h_a(\mu)$.

## Tail improvement

In the proof in spread.tex take any $1<\gamma<2$. Then uniformly in the cube and site
$$
 \Pr\{u_i>R^2\}\le C \exp(-cR^\gamma). \tag{1}
$$
Here is the verification of the changes in the proof.

* For the discrete Green function take $a=2d/\gamma>d$, $a'=a/(a-1)$. Interpolate exactly as in Section 3. The time exponent before integration is $-1/2-d/(2a)>-1$ and there is the cutoff $\exp(-ct/s^2)$. The spatial $\ell^{a'}$ norm of the gradient is at most $Cs^{1-d/a}$.
* The $j$th largest of the squared stack errors $F_y^2$ is bounded by $C(\log(en/j)+R^\gamma/j)$ in a box of $n=O(R^d)$ sites, except with probability $C\exp(-c R^\gamma)$. This follows from independence, a union bound over subsets and the maximal subgaussian tail. Raising to $a/2>1$ and summing costs $O(R^d)$ since $\gamma a/2=d$. Thus the local direction potential is bounded by $C R^{1+d/a}s^{1-d/a}$. This gives the same equicontinuity, with small power $1-d/a$ instead of $1/2$.
* A Green row on the observation box has maximum $O(\log(2R))$ and squared norm $O(R^2\log(2R))$ from the lifetime bound. Exponential Markov with parameter $c_\delta/\log(2R)$ gives the required potential bound for centered Poisson input to any fixed tolerance $\delta R^2$ with failure probability $C_\delta\exp(-c_\delta R^2/\log(2R))$. The weak direction tests already have volume exponential rates.
* Use $m=\lfloor R^{\gamma/d}\rfloor$ in the high-departure tests on subcubes. These have $m/R\to0$ and $m^2+g_m m^d=o(R^2)$ since $g_m=O(\log(2m))$. The phase estimate and stationary concentration cost $C e^{-c R^\gamma}$ for each test. The entropy of possible external inputs is $O(m^{d-1}\log(2R))=o(R^\gamma)$. There are only polynomially many subcubes. As before one can condition on the Poisson counts alone, independently of the stacks.

Consequently the diagonal compactness argument, limiting Poisson equation and maximum principle on the positive set all work at this rate. The sum over the larger scales is $O(e^{-cR^\gamma})$. This proves (1) using the earlier concentration and density results. It also gives the same bound with an arbitrary fixed finite number of added particles at prescribed positions by the Poisson likelihood ratio and Cauchy–Schwarz, with changed constants.

## The law at a deleted pair

For an integer slot $k\ge1$ let $E_k=\{u_i\ge2k\}$. On this event, stop just before the $k$th toppling at $i$ (it is legal). Take the two particles out and stabilize the remainder. Call the law with this event included $K_{i,k}$, and set $K_i=\sum_k K_{i,k}$. Equivalently one can withhold the two independent destinations and later restore them. The choice of prefix can be fixed by any deterministic legal rule. It is also possible to regard the $k$th toppling as having two arrows to the sink. Thus abelianness applies to each deletion. The event $E_k$ does not depend on the two arrows, and
$$
 A_i^2 K_i=B_i^2 K_i=\mathbb E[(u_i/2)\delta_\eta],
$$
where $\eta$ is the actual stable state. One can also receive one of the two particles at $i$ without a jump, which gives $A_i K_i$. The counts in any of $K_i,A_iK_i,B_iK_i$ up to the partial stabilization are bounded by the full counts in a coupling. To see this, freeze the two particles on the prefix, delay zero, one or two of the arrivals in a full continuation, and restore them later, or use the pair initially without jumps. The remaining lists are fresh in the delayed construction. When $A_iK_i$ is used, reserve one of the particles where it is and use the other as ordinary input at $i$. Restoring the reserved particle recovers precisely the legal count of the original experiment.

For each $\nu\in\{K_i,A_i K_i,B_i K_i\}$ and finite $s\ge1$ one has
$$
 \nu(h_a^s)\le C_s. \tag{2}
$$
In fact include the extra particle at $a$ immediately after the partial stabilization, then restore the remaining one or two. By abelianness the full count agrees in law on the event $E_k$ with the one for Poisson plus that extra input, with the input delayed at least until the prefix has been completed. Thus Jensen and Cauchy–Schwarz bound the contribution of slot $k$ by $C_s\Pr(E_k)^{1/2}$, summable by (1).

## Near-full boxes

For $\nu$ as above, whenever $B_{r+1}(z)$ is inside the cube,
$$
 \nu\{B_r(z)\text{ has fewer than three vacancies}\}\le C e^{-cr^\gamma}. \tag{3}
$$
Here and below $B_r$ uses maximum norm. To see this choose a nonnegative smooth function supported in the interior of $[-1,1]^d$ with positive integral, rescaled to the box so its sampled version $\phi$ has sum $m\ge c r^d$ for large $r$. Then $\|\nabla\phi\|_\infty\le C/r$ and $\|(P-I)\phi\|_\infty\le C/r^2$. The mass against $\phi$ after partial stabilization is at most
$$
 \sum_y\phi(y)Z_y+\sum_y u_y^{\rm part}((P-I)\phi)(y)+M,
$$
where $u^{\rm part}$ counts the individual jumps actually used, and $M$ is the sum of their centered increments of $\phi$. Deletion at the prefix can only reduce the mass. On $E_k^c$ ignore deletion and use the ordinary trajectory for this estimate, with the decision to delete made only when the slot is reached. This schedule is adapted, including the single independent jump when required. Off an event of probability at most $Ce^{-cr^\gamma}$, $u^{\rm part}\le\delta r^2$ everywhere on $B_{r+1}$ by (1) and the delayed coupling at fixed $k$. Hence the absolute value of the drift term is at most $C\delta r^d$. The martingale, sampled only on jumps from this box and stopped after $\lceil C_d\delta r^{d+2}\rceil$ such jumps or termination, exceeds $\delta r^d$ with probability $C_\delta e^{-c_\delta r^d}$ by the bounded increment inequality. The initial term exceeds $pm+\delta r^d$ with the same bound by the Poisson transform. Choose $\delta$ small in terms of $1-p$. Fewer than three vacancies would give mass at least $m-2\|\phi\|_\infty$, impossible for large $r$. The probability at slot $k$ with $E_k$ imposed is also at most $\Pr(E_k)$. Taking the geometric mean of the two bounds and summing over $k$ proves (3).

## Restoring a pair

A pair at $z$ can be settled leaving every originally occupied site occupied, with probability at least $\exp(-C(r+1))$ whenever $B_{r+1}(z)$ extends outside the cube or $B_r(z)$ has three vacancies. For the boundary case send the pair intact along a shortest path to exit. Otherwise choose two vacant sites of the same lattice parity and a shortest path between them in $B_r(z)$. Route the pair intact to the second vertex along this path, then split, sending one particle to the first vertex and one to the third. If the third vertex is occupied, topple its two particles to the next vertex, then send one back and the other one step farther forward. This leaves both intermediate bits unchanged and advances the excess particle two steps. Repeat until a vacancy is filled, at the latest at the other endpoint. Only $O_d(r+1)$ arrow choices have been prescribed.

For any $\epsilon>0$ we obtain
$$
 h_a(K_i)+h_a(A_i K_i)+h_a(B_i K_i)\ \le\ C_\epsilon g_a^{1-\epsilon}. \tag{4}
$$
For $K_i$ restore both at $i$. For $A_iK_i$ restore one at $i$ and supply a further particle there. For $B_iK_i$ restore the second destination and supply one more input at a fixed neighbor $z$ of $i$ in the cube, requiring the restored destination to be $z$ (probability $1/(2d)$). Thus the measures after restoration are $A_i^2 K_i$ with at most one further input. On their construction the original bits can all be retained with the probability just given, except on the event of (3). Since $h_a$ is increasing on stable states, this and (2) give
$$
 h_a(\nu)\le e^{C(r+1)} h_a(A_z^\ell A_i^2 K_i)+C e^{-cr^\gamma},\quad 0\le\ell\le1.
$$
Here $z=i$ in the first two cases. On a singleton domain $B_i=I$, so use the first case in place of the third. For $\ell=0,1$, the right-hand response before the exponential is bounded by
$$
 \tfrac12\mathbb E_{p}\big[u_i\,h_a(\eta)\,(1+Z_z/p)\big]\le C_b g_a^{1-1/b}
$$
for any fixed $b>1$. Indeed add the further input last and bound the pre-addition count by the final one using the same lists, then change the Poisson law. For the inequality use Hölder on $h_a^{1-1/b}$ and use (1) and moments of $h_a(\eta)$ of all orders for the other factor. Take $1/b<\epsilon/2$ and $r\asymp(\log(2+1/g_a))^{1/\gamma}$ with sufficiently large constant. Since $\gamma>1$ this proves (4), by taking $r\to\infty$ when $g_a=0$.

## Remaining problem

One has $p\mu=L_i\mu+2A_iK_i-\sum_j 2P_{ji}B_j K_j$ by differentiating the polynomial reduction. For completeness the unreduced probability generating function of an input monomial equals its reduced terminal polynomial plus a sum of the factors $z_j^2-B_j(z)^2$ times the expected pre-toppling monomials after removing the pair, summed over topplings at $j$. Telescope the conditional expectations of the current monomial on a legal schedule. Differentiate at $z_i$ and reduce, so those factors drop out and the remaining coefficient reduces to the deleted-pair law. Averaging Poisson data gives the identity. Here $B_j(z)=\sum_m P_{jm}z_m+1-\sum_mP_{jm}$.

Consequently with $F_{ij}=2P_{ij}h_j(B_iK_i)$ and $h_{P_i}=\sum_j P_{ij}h_j$,
$$
 p g_i=\sum_j(F_{ij}-F_{ji})+2(h_{P_i}-h_i)(K_i)+4{\bf 1}_{i=x}\operatorname{mass}(K_i).
$$
This uses $h_i(L_i\mu)=0$ and the two-particle identity on $K_i$. Estimate (4) now controls the flux. The local term still needs a bound. For instance it would suffice to have $2(h_{P_i}-h_i)(K_i)\le(p-c)g_i$ outside a fixed box for some $c>0$, by weighting with powers of the distance as in notes/sand-flow.md. Indeed the gradient on either orientation of an edge is controlled by $C_m r_j^{m-1}$ with $r_j=1+|j-x|_\infty$ and one can absorb the lower powers by Young's inequality.
