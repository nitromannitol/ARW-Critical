# Bounding the cost of paths between visits to earlier trials

Working deterministic estimate. The hypotheses on the transition weights and on the exceptional events are to be verified separately. The purpose of this step is to use probability estimates only on **fixed** collections of separated marked regions. The order in which the avalanche reaches them need not be specified.

## Data and parameters

Use the torus of dimension $d$, degree $D=2d$, graph metric. A chronological forest of arrivals has positions at sites and integer ranks in order of occurrence at a site. Its roots are specified. In the application roots include arrivals at earlier sites after long paths in one trial. Give each ordinary parent-child edge $e$ a strictly positive multiplier $b_e$. The displacement is $z_e$. At each site the following possible marks are available, with costs $\mu$ (negative log probability bounds).

* A fixed radius $r_0\ge1$ can carry a mark of cost $\mu_0=c_0 d\log D$ with $c_0>0$ fixed.
* Further dyadic radii $r\ge D$ can carry marks of costs $\mu_r\ge \max(\mu_0,r^\alpha)$ for some $\alpha>0$, with $\inf_r\mu_r/(d^2\log r)\to\infty$ as $D$ increases. Multiple tests at one scale can be joined by a union bound with a reduction of cost. All radii are at most $t^\rho$ for a fixed small $\rho>0$, where $t\ge D^H$ and $H$ is sufficiently large.

The mark is effective in its ball of radius $r$. The associated test uses only disclosures in this ball, in the sense that it has a nonnegative supermartingale starting at one, changing only at such disclosures, and reaching $\exp(\mu_r)$ on the mark. Use a stopped version. The product over disjoint balls then has the same property with costs added, if each disclosure belongs to one site. This includes tests of the original independent data on a ball by their conditional probabilities in the actual order of exposure.

Here are sufficient deterministic assumptions on the ordinary edges.

* For an unmarked source, write $g_e=\log b_e$. Then $g_e\ge1$ and if $|z_e|>D^{1/4}$ require $g_e\ge L\log(2+|z_e|)$ for a sufficiently large fixed $L$.
* The same alternatives are available at marked sources. Otherwise select the largest radius of an effective mark at the source. For the fixed radius allow $|z_e|\le D^{1/4}$ and $g_e\ge-C_0\log D$. For a larger radius $r$ allow $|z_e|\le r^{C_0}$ and $g_e\ge-C_0\log r$.
* Ranks at a site are at most $D^{C_0}$ unless a larger radius $r$ is effective there, in which case they are at most $r^{C_0}$ for the largest such radius. If a terminal site has a high rank, regard it also as a marked position, even if no edge out of it is followed.

Here $C_0$ is fixed in advance of $L$ in the fixed-radius alternatives. In the alternatives involving large marks one can replace $C_0$ by a larger fixed exponent chosen even after $L$.

In addition to ordinary edges give each pair of chronologically ordered arrivals a possible transfer from the earlier to the later one. Use multiplier
$$
 a(z,j)=\frac{c_*}{(1+j)^2}
 \left(\frac{\mathbf1_{\{|z|\le 8r_0\}}}{|B(0,8r_0)|}
       +\sum_{r\ \mathrm{dyadic},\,r\ge D}
        \frac{r^{-2}\mathbf1_{\{|z|\le 8r\}}}{|B(0,8r)|}\right)
$$
where $j$ is the later rank. The constant $c_*>0$ can be taken arbitrarily small. Thus outward mass in all these transfers is small, even in a deterministic count. This rule can be cut off after the largest possible radius.

At chronological arrival $v$ give it weight $q_v$ equal to the maximum of $t^{-\delta}$, one if a root, its parent's weight times the ordinary multiplier if present, and each earlier weight times its transfer multiplier. Cap the maximum at $t^\delta$. The positive number $\delta$ may be taken arbitrarily small after all the other exponents except $H$ and $d$ are chosen. The choice of $\rho$ may be made small after $L$ and the exponents in the large-radius alternatives. The weights are computed without seeing the marks.

## The deterministic alternative

Fix a requested endpoint factor $f(x)\ge1$ at a site $x$. The simplest choice is one. We also allow a factor equal to one outside marked balls at a fixed translate $x+z_*$, at most $D^{C_1}$ there for fixed-radius marks and at most $r^{C_1}$ for larger ones, using the largest applicable radius. Constants $C_1$ are fixed in advance of $L$ for the small marks. A bounded sum of such costs can be handled by choosing a mark that gives the maximum and increasing the exponents. A high-rank terminal point also counts its own mark, when needed for the rank bound.

The following description uses any sufficiently small fixed $\eta>0$, independent of $C_0,c_0,C_1$, with $L$ chosen sufficiently large depending on these and $\eta$. For $D,H$ sufficiently large, if
$$
                           q_v<f(x_v),
$$
then one of the following occurs.

1. There is a test at the endpoint of cost at least $c\delta d\log t$, for a fixed $c>0$, supported in the union of two balls, at the endpoint and its translate, of radii at most $t^{C\delta+C\rho}$. One may combine all tests of this kind into one nonnegative supermartingale. The constant $C$ can depend on the prescribed exponents.
2. At its root $w$ there is a test of cost at least $m/2$, for some dyadic multiple $m$ of $\mu_0$ up to $C\delta d\log t$. There are at most $\exp(\eta m)$ possible displacements from that root to the endpoint and at most $\exp(\eta m)$ possible ranks per displacement. These choices need not be made before exposure, but the **set of possibilities** is deterministic. The support of the test is in two balls about the root and its translate. It consists of a deterministic set of at most $\exp(\eta m)$ sites. The radii are at most $t^{C\delta}$.

A test at an anchor site is defined on the original exposure process, whether or not this anchor is ever used. All these bounds hold for each fixed $z_*$ separately, with no cost for its magnitude. When $f=1$ only the first ball is needed. In this statement $C$ in the radii can change when $\eta$ is changed. A root of the ordinary forest has its own position and is counted with its own multiplicity.

## Compression and counting

Take the path from $w$ to $v$. Call an edge needing the second alternative on multipliers bad. At every source of a bad edge select a largest effective mark. Add the terminal rank mark if the rank exceeds $D^{C_0}$. Among the selected marks take a disjoint family by decreasing radius, breaking ties arbitrarily, and assign each encountered marked position to an intersecting selected ball of at least the same radius. Each assigned position is within three radii of the chosen center. The endpoint factor at the translate is handled separately below.

Follow the path in order. At a bad source skip directly to the last bad source assigned to that ball, also allowing the endpoint if assigned to it for the high rank. This is a transfer unless the two occurrences agree. Use the ordinary edge there if not at the end. No assigned ball used this way is used twice. If the high-rank endpoint has not yet been charged, charge its ball at the end. Ignore any of the disjoint family no longer needed. Group each transfer with its single ensuing bad edge when present. For each group charge the selected ball once. The negative logarithm of the product of its multipliers is at most
$$
             C_2\log D\quad\hbox{or}\quad C_3 d\log r                 \tag{1}
$$
for a small or large ball, respectively. Indeed the transfer length is at most $6r$, and the target rank is bounded using the largest effective radius at the target. Even if the target has no larger mark than the fixed one the bound uses $D^{C_0}$. The volume at fixed radius is at most $C D^{8r_0}$, at other radii at most $(16r+1)^d$. If a ball is only charged at the endpoint it gives no multiplier. Ordinary edges outside these groups have the positive logarithms in the first alternative. At a position serving as the first site of a group a cap on the preceding weight need not be counted as part of this group.

The additional translated factor, when greater than one, can be assigned its own mark. If it overlaps a used ball, keep the more expensive of the following two tests for the **probability estimate**: the disjoint family already selected, or the single translated mark. More precisely even without overlap the larger of the two total costs suffices, and it is at least half the sum. Their product is used only for disjoint supports. Retain the other information for enumerating positions. In the proof below write $M$ for the sum including the translated cost. We shall account for a further factor in the cost when binning, so one may use cost at least $m/3$ instead of $m/2$ in assertion 2 when there is a translated mark, or define $m$ there by the larger cost before binning.

Fix a constant $C_4$, depending on $C_2,c_0$ and the fixed-radius endpoint exponent. By the assumptions on the large marks, the total losses in (1) and $\log f$ for any portion using cost $M$ are at most $C_4 M/d$. This also covers an individual part of a split group, using that group's cost. We use this with suffixes ending at $v$. Put $m_*=\delta d\log t/(10(1+C_4))$. First suppose $M<m_*$. No cap has been active on the compressed path: from any cap, subsequent losses and the terminal logarithm are strictly less than $\delta\log t$, contradicting the deficit. Here “active” means the weight at the position is $t^\delta$. Thus the total positive gains on this path are at most $C_4 M/d$, since the initial weight is at least one. In particular there is at least one mark.


For clarity the counting bound is given here also for suffixes whose gains are at most $C_5 M/d$ for any fixed $C_5$ (we choose it in advance). Fix a dyadic bin $m\le M<2m$. There are at most $2m/\mu_0$ groups and at most $2C_5m/d$ positive-gain edges. Use either endpoint of the portion as a given anchor, and enumerate from it. For a positive-gain edge of displacement at most $D^{1/4}$, the number of choices is at most $\exp(C D^{1/4}\log D)$. The log cost of all such choices is $o(m)$. For a longer good edge the log cost in a dyadic length bin of upper radius $a$ is at most $d\log(3a)$, so all these choices cost log at most $C C_5m/L$. The number of ways of distributing the dyadic length budgets among the edges is $\exp(O((1+C_5)m/d))$ by compositions, since $\sum\log(2+a)\le C C_5m/d$ over the long edges. This includes choosing the sequence of good and bad groups.

For the fixed-radius groups, the possible centers, transfer displacements and final bad displacements cost at most $\exp(C D^{1/4}\log D)$ per group. For the large groups this bound is $\exp(C d\log r)$, with constants allowed to depend on the large-mark alternatives. The total log of these counts is $o(m)$ by the cost assumptions. Choices of dyadic radii cost $\exp(o(m))$ by the same composition argument ($\sum_{\rm large}\log r=o(m)/d^2$). The translated site is determined by the endpoint, and its possible center has the same positional bound. Inserting the rank at the endpoint costs $\exp(o(m))$. Chronological times or intermediate ranks are not enumerated. Only positions, mark tests and the terminal rank matter for the alternative. After choosing $L$ then $D$ sufficiently large, all logs together are below any prescribed small constant times $m$.

Moreover the union of the supports over this enumeration has size $\le\exp(\eta m)$ by taking the constant small enough, since the log of the volume of each marked ball is $o(m)$ and there are $O(1+m)$ such balls in a pattern. Their distance from the anchor, or from the anchor shifted by $z_*$, is at most $\exp(C m/d)$ in the range $m\ge\mu_0/2$. This follows by adding the allowed lengths, using $D^{1/4}\le\exp(C m/d)$ and the bounds on log lengths and log radii. For any pattern use the nonnegative supermartingale for its retained disjoint tests. Summing over the patterns with uniform initial weights, or giving them equal weights with leftover mass put on a constant, gives the claimed cost after the arbitrarily small log loss of enumeration. To get exactly $m/2$ in assertion 2, bin the larger cost as specified above, so $m\le M<4m$, and absorb a fixed factor in the choices of $L,D$. This proves assertion 2 in the case $M<m_*$.

If $M\ge m_*$ take the shortest terminal sequence of charged groups (including a translated mark first in the backward order) with cost at least $m_*$. Suppose first its total is at most $4m_*$. After the **first** of these groups in forward order there can be no cap, since the remaining groups and the terminal factor would have insufficient total losses to account for the deficit. Thus the gains after this first group are at most
$$
             \delta\log t+C_4m_*/d
$$
by the floor after that group. This uses no information about what preceded the group or the root. If the entire sequence consists of a terminal mark there are no such gains. Count as above from the endpoint with $C_5$ chosen larger than $20(1+C_4)$. This gives a test at the endpoint with cost $\ge c m_*$, supported within the two radii $t^{C\delta}$. If the first group itself has cost greater than $3m_*$, keep just that single test for probability. Enumerate the positions of the later suffix using the same gain allowance, now with total subsequent mark budget at most $m_*$. This part costs at most $\eta m_*$ in log, up to an absolute factor. The position of the very large mark relative to the start of that suffix costs at most $C d\log r$ in log (or $O(D^{1/4}\log D)$ for the fixed mark), negligible compared to its own cost. It lies within the required radius $t^{C\delta+C\rho}$. Dyadic choices for this very large cost can be combined by giving each successive dyadic cost bin half the remaining initial weight. The factor lost is negligible in the cost bound. This covers also the case in which the translated mark itself already reaches the threshold and the terminal cap could be insufficient. It proves assertion 1 and completes the alternative.

In this counting argument parameters in $C_4,C_5$ need only involve $c_0$ and the fixed-radius choices. Increasing fixed exponents associated with large marks after choosing $L$ is allowed by taking the dimension large. For the first alternative $H$ can always be chosen to make $m_*\ge \mu_0$ throughout the range in question. The support bounds concern locations of disclosures, including at a possible translate. They do not require the exploration times of tests on these sites to be predetermined.

