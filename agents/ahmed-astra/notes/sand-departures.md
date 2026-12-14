# Counting the two possible parities of the departures at a fixed site

Let $i$ be a site of a finite sandpile with paired topplings and target $x\ne i$. Hold all data except the Poisson count $n$ at $i$ fixed. Keep $i$ frozen and run the stabilization outside $i$, collecting all returns to $i$. Also consider sending $l$ particles one at a time along its prescribed arrows into this same exterior and stabilizing each time. Write $t_l$ for the nondecreasing count collected (including the initial external stabilization) and $f_l$ for the corresponding cumulative jumps at $x$. Put $b_l=l-t_l$ and $M_l=\max_{0\le 2j\le l}b_{2j}$. Of course $b_{l+1}\le b_l+1$. The number of actual jumps at $i$ equals the first even $l$ with $b_l\ge n-1$. Write $\pi(k)$ for the Poisson mass at $k$ of mean $p$, extended by zero at negative integers. For the jump response $g_i$ at $x$ to one extra at $i$, and the second difference $T_{ii}$, this gives
$$
 g_i=\sum_{l\ge0}\mathbb E[(f_{l+1}-f_l)\pi(M_l+1)],\qquad
 T_{ii}=\sum_{l\ge0}\mathbb E[(f_{l+1}-f_l)(\pi(M_l)-\pi(M_l+1))].
$$
Indeed the increment $f_{l+1}-f_l$ occurs in the original stabilization iff $M_l\le n-2$.

Let $K_i$ be the counting measure averaged over initial Poisson data and stacks on the final stable state after deleting a pair at $i$ in place of a toppling, summed over possible slots (it has mass $\mathbb E u_i/2$). In each experiment use the chosen pair slot to delete the two available particles instead of emitting them. Define $h_i$ as in notes/sand-flow.md, and $h_P=\sum_j P_{ij}h_j$. Then $(h_P-h_i)(K_i)$ is the difference between two expected counts summed over these slots. In the first, replace the pair by a single initial departure, in the second replace it by one particle staying at $i$. The first replacement, at slot after $s=2j$ jumps from $i$, gives the count at the first odd $l\ge s+1$ with $b_l\ge n-2$. The second gives it at the first even $l\ge s$ with $b_l\ge n-2$. In the first take the prescribed next unused arrow for the extra jump, and in the second for the first subsequent jump. Unused arrows including those of the exterior are independent in each of the two experiments. In either case the remaining mass at the frozen site after $l$ departures is $n-1-b_l$. The slot is eligible precisely if $M_s\le n-2$.

For the weight of $f_{l+1}-f_l$ put $a=n-2$, $M=M_l$. The difference for a given eligible $s\le l$ equals
$$
 {\bf 1}\{b_t<a\text{ for every odd }s<t\le l\}-
 {\bf 1}\{b_t<a\text{ for every even }s\le t\le l\}.
$$
If $M>a$ this is zero, since there is a later even term greater than $a$ and the preceding odd one is at least $a$. For $M\le a$, all the slots up to $l$ are eligible. Set
$$
 E=\max\{j:2j\le l,\ b_{2j}=M\},\quad
 O=\max\{j:2j+1\le l,\ b_{2j+1}\ge M\},\quad
 O'=\max\{j:2j+1\le l,\ b_{2j+1}>M\},
$$
using $-1$ for an empty maximum. The sum over slots is $E-O$ if $a=M$, $-(O'+1)$ if $a=M+1$, and zero thereafter. Consequently
$$
 (h_P-h_i)(K_i)=\sum_{l\ge0}\mathbb E[(f_{l+1}-f_l)
   \{\pi(M_l+2)(E-O)-\pi(M_l+3)(O'+1)\}].
$$
The sums before taking the difference have finite expectation, by the finite-volume lifetime bound and second moments of the input. Conditional on the first $l$ destinations as an unordered multiset, on the outside data and on destination $l+1$, the factor $f_{l+1}-f_l$ is unchanged under permutations of the first $l$ destinations. The bracket still depends on their order.

A useful estimate would be $2(h_P-h_i)(K_i)\le (p-c)g_i$ with $c>0$ uniformly outside a neighborhood of $x$. For the divergence identity one also needs control of $h_j(B_i K_i)$. The same argument gives
$$
 h_P(B_i K_i)=\sum_l\mathbb E[(f_{l+1}-f_l)
  \{\pi(M_l+2)(O+1)+\pi(M_l+3)(O'+1)\}],\quad
 h_i(A_i K_i)=\sum_l\mathbb E[(f_{l+1}-f_l)\pi(M_l+2)(E+1)].
$$
Indeed for $M_l>a$ neither of the earlier stopping rules contributes a jump increment. At $M_l\le a$ subtract each indicator in the difference above from one. In this calculation the stabilized count after restoring both particles is precisely the unmodified one. The terms with $M_l\ge-1$ are controlled by $C_\epsilon g_i^{1-\epsilon}$ by Hölder using the subcritical count estimates with two extra particles (for those terms $M_l+1\ge0$ so $\pi(M_l+2)+\pi(M_l+3)\le C\pi(M_l+1)$, and $l+1$ is bounded by the jump count at $i$ with one extra particle when $n=M_l+1$). This leaves $M_l=-2,-3$. No estimate of the indicated type is claimed here.
