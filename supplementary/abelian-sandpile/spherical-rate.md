# Logarithmic control of all toppled sites

AI-generated text, unverified. It is a refinement of [spherical.tex](spherical.tex): a uniform estimate in the original cell units, with a logarithmic error.

**Theorem.** Fix any of the graphs in Section 1 of [spherical.tex](spherical.tex) and place the source at any vertex of cell zero. With $R_N=(N/(DK\omega_d))^{1/d}$, every vertex of a cell $|x|<R_N-C\log(2+R_N)$ topples, and none of any cell $|x|>R_N+C\log(2+R_N)$ topples. Here $C$ depends only on $d$.

We give the details of the boundary estimate since the set on which a particle moves can be irregular. The Green function input is [Levine and Peres, §2, (1)–(4)](https://arxiv.org/pdf/0704.0688#page=7), in the normalization (8) of [spherical.tex](spherical.tex).

## A killed Green function estimate

Let $U\subset\{y\in\mathbb Z^d:|y|<L\}$ be finite, $L\ge2$, and $x\in U$. Write $G(y)=G_U(x,y)$ for the unique solution of $-\mathcal LG=\delta_x$ in $U$, extended by zero outside. Existence follows by invertibility of the finite Dirichlet matrix, whose null space is trivial by the maximum principle. The matrix is symmetric, so the kernel is symmetric. Also $G\ge0$. Put $t=1+L-|x|$. We claim
$$
 \sum_{y\in\mathbb Z^d}\sum_{i\in I}|G(y+e_i)-G(y)|
 \ \le\ C t\log(2+L/t).                                    \tag{1}
$$
In particular a sum of bounded first differences, inverted with zero boundary data in $U$, costs only this much at $x$.

Choose a unit vector $\nu$ pointing from zero to $x$ (arbitrary at zero), fix a large dimension-dependent constant $A$, set $a=At$, and put $p=x+a\nu$. For $|y|\le L+1$ and $r=|y-x|$, $r'=|y-p|$, we have
$$
 (r')^2-r^2=a^2-2a(y-x)\cdot\nu\ge a^2/2 .
$$
Choose weights $\lambda_j\ge0$ on the corners $p_j$ of a unit lattice cube containing $p$ with $\sum\lambda_j=1$ and $\sum\lambda_j p_j=p$. All corners lie outside $U$. We show that
$$
 H(y)=g(y-x)-\sum_j\lambda_j g(y-p_j)\ge0
 \qquad (|y|\le L+1).                                      \tag{2}
$$

Let $g_0$ denote the radial main term in (8), including the additive constant. It satisfies $g_0'(r)=-(2/\omega_d) r^{1-d}$. Taylor expansion in the cube gives $\sum\lambda_jg(y-p_j)=g_0(r')+O((r')^{-d})$. The linear terms cancel and the Hessian of the radial main term is $O((r')^{-d})$ on this cube, for $A$ large enough. For $r\ge r_0$ the resulting error in $H$ is $O(r^{-d})$. If $r'\le2r$, then $g_0(r)-g_0(r')\ge c a^2 r^{-d}$ by the squared distance gap. If $r'>2r$, the difference is at least $c r^{2-d}$ by integrating out to $2r$, including a positive constant for $d=2$. Choose $r_0$ large and then $A$ large to dominate the errors. For $r<r_0$ there are finitely many lattice displacements. When $d=2$, the image term tends uniformly to minus infinity as $A$ increases. For $d\ge3$, it tends to zero and $g$ is strictly positive at all finite displacements, by (8) and the minimum principle. This proves (2).

The functions $H$ and $G$ have the same Laplacian in $U$. Thus $G\le H$ there. Using also $r'\le r+a$ gives the bounds
$$
 G(y)\le C\begin{cases}
 t r^{1-d} & r\ge t,\\
 (1+r)^{2-d} & r<t,\ d\ge3,\\
 1+\log(2t/(1+r)) & r<t,\ d=2 .
 \end{cases}                                                 \tag{3}
$$
The first follows by integrating the derivative from $r$ to $r'$ and absorbing the $O(r^{-d})$ term. The others follow directly from (8), allowing bounded arguments. These bounds hold everywhere since $G$ vanishes outside $U$.

To sum the differences on $s\le |y-x|<2s$, take dyadic $s\ge8$ and a cutoff $\chi$ that equals one on $[s-1,2s+1]$ in radius about $x$, vanishes outside $[s/2,4s]$, and is $C/s$-Lipschitz. On unordered lattice edges $yz$ we have
$$
 \sum_{yz}(\chi(y)G(y)-\chi(z)G(z))^2
   =\sum_{yz}(\chi(y)-\chi(z))^2 G(y)G(z).
$$
Indeed the difference is $k\sum_y\chi(y)^2G(y)(-\mathcal LG(y))=0$. This uses $G=0$ off $U$ and $\chi(x)=0$. The right side is at most $Cs^{d-2}$ times the squared supremum of $G$ on $s/4\le r\le5s$. By Cauchy–Schwarz the total absolute differences in the indicated shell are at most $Cs^{d-1}$ times that supremum.

Using (3), scales up to $t$ contribute $O(t)$ in total. In dimension two one sums $Cs(1+\log(t/s))$ dyadically. Scales within a fixed factor of $t$ contribute $O(t)$, and every larger scale contributes $O(t)$ until $2L+1$, beyond which all differences vanish. The bounded number of innermost sites costs $O(1+\log(2+t))$. This proves (1).

## Application to the cyclic counts

Use the notation of Sections 2–4 of [spherical.tex](spherical.tex), with $S=\{F>0\}$. We allow the inputs $n\delta_0+p$ of the comparison for an arbitrary source vertex (Section 5 of [spherical.tex](spherical.tex)), including $p=0$. Thus $|p|\le D+1$ on a ball of radius $l=O(\log n)$ and $p=0$ elsewhere. Put $R=(n/(K\omega_d))^{1/d}$ and $w=kq/K-\gamma$. By (7),
$$
 \mathcal Lw=(h-K)/K+(E-p)/K.
$$
On any such $U$ the function $w+G_U(E-p)/K$ is superharmonic, with equality wherever $F>0$. Here $G_U f(x)=\sum_yG_U(x,y)f(y)$. By summation by parts and (1),
$$
 |G_U E(x)|\le C t\log(2+L/t).
$$
In the domains below we use $L\le C R$, which is already known from the square-root estimate. By (3), for $|x|\ge R/2$,
$$
 |G_U p(x)|\le C(1+l)^d t R^{1-d}=o(t).
$$
Indeed every relevant distance is comparable to $R$, and if $r<t$ then $t$ is comparable to $R$. At $|x|<R/2$ we may use the cruder $O((1+l)^d\log(2+R))=o(R^2)$.

For the lower bound choose $U=\{|x|<R\}$ and $L=R$. On the exterior neighbors $w\ge-C$ by (10). The minimum principle gives
$$
 kq(x)/K\ge\gamma(x)-C-Ct\log(2+R/t)-|G_U p(x)|/K.
$$
Thus $q\ge cR^2$ in $|x|<R/2$. For $R/2\le |x|<R$, (10) gives $q>0$ if $R-|x|>C'\log(2+R)$.

For the upper bound let $T=\max_{x\in S}(|x|-R)_+$ for large $n$ and take $U=S$, $L=R+T+1$. On the exterior neighbors $w=-\gamma\le C$. The maximum principle now gives $q\le C(2+T)\log(2+R)$ in the shell $\big||x|-R\big|\le1$, since $t\le3+T$ there. The same bound holds farther out by subharmonicity of $q$ outside the central input region. If $T>2$, the strict subharmonicity argument at the end of Section 4, applied at an outermost sender, gives
$$
 T^2\le C(2+T)\log(2+R).
$$
It follows that $T=O(\log(2+R))$. This includes partial cycles.

The hub result follows by interpolation in $N$. For other vertices the two comparisons in the proof for an arbitrary source vertex (Section 5 of [spherical.tex](spherical.tex)) require only the estimate $q\ge cR^2$ near the source and the inner and outer inclusions for the auxiliary inputs. Their exceptional cells lie at distance $O(\log n)$ from the source and all topple. Substitution of the new bounds proves the theorem. $\square$
