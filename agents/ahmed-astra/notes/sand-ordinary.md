# Reversing the complete ordinary routing

Let $P$ be a transition matrix with sink on a finite $V$, spectral radius below one, zero diagonal. Each site's forward arrows are iid with this transition. The initial numbers $Z_i$ are iid Poisson of mean $p$. Route all particles individually to the sink. Write $N_i$ for the numbers of departures. For the paired sandpile from the same input in the same lists, with jump counts $u_i$, one has $N_i\ge u_i$. Indeed do the paired jumps first and route the terminal particles individually thereafter.

## A change of variables

Read the first $N_i$ arrows in reverse order from each site $i$, appending fresh iid arrows below this list. Write $C(n)$ for the internal arrivals from the first $n$ of those reverse arrows. Write $A(n)$ for the event that the first arrows on $\{n_i>0\}$ have no directed cycle. The joint law of the reversed lists and $N$ has the following density with respect to independent ordinary lists and counting measure on $n\ge0$:
\[
 {\bf1}_{A(n)}\prod_i\pi_p(n_i-C_i(n)),\qquad
 \pi_p(l)=e^{-p}p^l/l!\quad(l\ge0)
\]
with $\pi_p(l)=0$ at negative $l$. For fixed $n$ reverse the first $n_i$ entries of independent lists. This preserves product measure. The proposed $n$ is the ordinary count exactly when the original input is the indicated nonnegative vector and $A(n)$ holds. Necessity follows from the strictly increasing times of last departures along arrows to ordinary sites. For sufficiency, the actual ordinary odometer is at most this balanced vector by least action. If any unused arrows remain, their count vector equals their internal arrivals, so every such arrow ends in their support. This forces a cycle among the final arrows.

For each $n$ in the support the vector
\[
 T=N-u
\]
is the greatest $t$ such that $0\le t\le n$, $t_i\equiv n_i\pmod 2$ and $t_i\le C_i(t)+1$. Indeed those inequalities exactly say that $n-t$ is an even departure vector leaving at most one particle everywhere. The vector from stabilization is feasible. Least action gives $u\le n-t$ and hence $T\ge t$ for every feasible $t$.
 
## Changing one coordinate of the cap

Fix the reversed lists and $n_{-i}$. The possible $n_i$ in the support form an interval of integers, possibly empty. Nonnegativity at $i$ gives the lower constraint $n_i\ge C_i(n)$ with the latter constant. Elsewhere nonnegativity only gives upper constraints as $n_i$ increases. The forest constraint is unchanged at positive $n_i$ and can only be relaxed at zero.

On this interval the ratio of the weights for $n+e_i$ to $n$ is
\[
 \frac{Z_j}{Z_i+1}
\]
when the next reverse arrow goes to $j$, and $p/(Z_i+1)$ if it goes to the sink. This follows from the product of factorials. If both $n$ and $n+2e_i$ are possible then $u(n+2e_i)=u(n)+2e_i$. The additional forward pair, which is available at the start, restores exactly the old inputs and lists. Thus $u_x$, $x\ne i$, takes only two possible values as the cap at $i$ varies, according to parity. The same is true of $T_i$.

When both $n,n+e_i$ are possible, their $T$ vectors are ordered. To see it, take the coordinatewise maximum of the two candidates. Its $i$-coordinate is that of one of them and hence obeys that one's parity and cap. Elsewhere the parities and caps are the same. By monotonicity the inequalities hold for the maximum, and it must equal that candidate. If the terminal bit at $i$ at $n$ is zero, then $T(n)+e_i$ is admissible at $n+e_i$, so $u_y(n+e_i)\le u_y(n)$ for all $y$. This is a conditional comparison for some pairs of histories. It does not yet give an averaged sign at uniform input.
