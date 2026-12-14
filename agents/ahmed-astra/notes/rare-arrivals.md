# Charges at entries to the old set

This is a working argument for using the deterministic estimate of notes/arrival-paths.md. It pays for exceptional visits even if a test uses data from the trial that generates the old arrival being counted. The estimate requires (3)–(6) of notes/annuli.md and the short-scale local heat bound used in that note. It does not assume a bound at $t$ itself.

## Notation and localization

Take $S=t^\epsilon$ and $w=H_m(\cdot-y_0)$ at a fixed pole, with $t\le m\le t^C$ for a fixed power. All estimates use a box of polynomial radius and a fixed polynomial upper bound on per-site counts. Near its external boundary we can ignore weights, choosing the radius sufficiently large for the full heat-time interval. Let $\mathbb Q$ have density at most $\exp(t^c)$ relative to the original probability, with $c>0$ small. Work with the original law for conditional distributions. Use $O(t^{-A})$ for errors for any fixed preassigned $A$. Moment cutoffs and dimension can depend on the requested error. We can make the errors from averaging and from heat tails smaller than $t^{-c'\epsilon d}$ for an absolute $c'>0$. This stronger error can be needed before multiplying by counts of size $\exp(\eta m_1)$ for $m_1\le C_1\delta d\log t$. Here $\delta$ is taken small relative to $\epsilon$.

We recall a few localization details. With $D$ and the threshold $H$ in $t\ge D^H$ sufficiently large, a translation of the heat weight by any vector of graph length at most $t^{1/4}$ changes it by a factor in $[1/2,2]$ up to tails of total mass $\exp(-t^{c_2})$ for fixed $c_2>0$. The assertion holds also with bounds uniform over all these translations and over unions of $t^{C_3d}$ such choices. For example on the lattice restrict the coordinates at time $m$ to absolute values $\le m^{1/2+1/16}$. The Poisson exponential bound gives the stated tail and the ratio bound in Section 4 of fuel.tex gives relative log error $O(D m^{-1/2+1/16})$ per unit translation. Apply the bound on a slightly enlarged region before summing. Periodize, and take $N$ sufficiently large compared with the selected time range. Analogous assertions hold with $t$ replaced by $S$ and translations through $S^{1/4}$. Fourier inversion in every coordinate gives $\sup H_v\le v^{-d/3}$ in the range $v\ge S/10$, $v\le t^C$ under consideration. Unions over polynomially many choices to the power $O(d)$ of the poles and tests are harmless when a tail has fixed stretched exponential decay with exponent independent of $D$, taking $H$ sufficiently large depending on that exponent. The same applies to union bounds after an exponential martingale estimate when the failure probability has the form $\exp(-t^{c_3\epsilon d})$. One may restrict to a polynomial number of sites to the power $O(d)$ around the observation region irrespective of the ambient torus size. Alternatively for a fixed pole only enclose it and the supports being tested.

Write $V_j$ for the newly visited sites of an absorbed trial, $F_j$ for earlier sites, $W=\sum V_j\le1$. The prior set can be enlarged by the fixed exterior for truncating a box, dropping any occurrences of that exterior in the interior by the displacement restrictions and tails. Treat a completed trial under artificial killing with mean field $T_{F_j}$. Actual trials may have a further size cutoff. Use only the following comparison:
$$
       \mathbb E_{j-1} V_j\le T_{F_j}\le
                 \mathbb E_{j-1} V_j+E(\cdot-o_j),\qquad
       \|E\|_1\le t^{-A_0},                                          \tag{1}
$$
for $A_0$ as large as needed, where $o_j$ are the distinct fresh trial starts. All quantities can be extended by zero for trials that never occur. Truncation by any polynomial size well above the usual scale under artificial killing gives (1) by the fixed moment bounds and monotonicity under absorption. The filtration here includes the selection of the fresh start, before processing it. Old arrivals from a trial are assigned to that trial also when their pending jumps are processed later.

Use the energy
$$
              Y=\mathbb E_{\mathbb Q}\langle w W,H_S W\rangle .
$$
In particular any sum of the form $\mathbb E_{\mathbb Q}\langle w W,H_{2S}*L*W\rangle$ for a nonnegative measure $L$ of mass one supported in the ball of radius $t^{1/5}$ is $\le C Y+O(t^{-A})$. Indeed pass the weight across one heat kernel of time $S/2$ by the ratio bound, and use Cauchy–Schwarz on the two smoothed fields, Jensen for the remaining heat and translation averages, and the weight comparison again. Heat tails in these comparisons may be cut at length $t^{1/8}$ since $\epsilon$ is small. This also proves the corresponding assertion for any heat time between $S$ and $4S$.

Let $R$ denote the $\mathbb Q$ expectation of the $w$-weighted number of pending jumps created by arrivals to old sites. Let $U$ be the corresponding count of fresh starts. Jumps due to extra external inputs, cutoff errors or extra killing may instead be accounted as separate inputs. The estimates below include $U$ for the cost of such starts, and a measured error $E_{\rm ext}$ for the contribution of exceptional roots and any prescribed sources to the quantities under study. In particular a local bound $t^{C_4}$ on an exceptional root charge is sufficient if its weighted count is $O(t^{-A-C_4})$. One should treat artificial postponements by their own rate, not by this crude polynomial bound. All weighted counts here concern the same fixed pole.

## Exponential tests and first disclosures

We use nonnegative supermartingales as tests as in notes/arrival-paths.md. For a family indexed by $y$, a test uses only disclosures in $y+Z$ for some fixed finite $Z$. It can depend on the entire past when choosing the next stake. Suppose its event requires reaching $e^l$. In particular assume the test starts at one and is stopped on reaching that value. Write $E_y$ for its success. For deterministic weights $0\le w'_y\le m'$ with sum at most one, the following bound is available with a failure probability at most $\exp(-u)$ per color under the unmodified law:
$$
      \sum_y w'_y 1_{E_y}\le
      C e^{-l}\sum_y w'_y 1_{\{\text{a disclosure in }y+Z\}}
      +C(1+|Z|^2)m'u.                                               \tag{2}
$$
Color by at most $1+|Z|^2$ colors so that the supports of one color are disjoint. At the first disclosure, just before it occurs, start a factor $(1+e^{-l}M_y)/(1+e^{-l})$ raised to $w'_y/m'$, where $M_y$ is the test. This is a nonnegative supermartingale by concavity, and the product over a color is again one in the inequality sense, since a single disclosure updates at most one factor. At success its log is at least $(\log2-e^{-l})w'_y/m'$, and otherwise at least $-e^{-l}w'_y/m'$. This gives (2) by the exponential bound (use $l\ge2$). Every disclosure of actual site data is at a visited site. Random tie breaking or tags can be exposed separately, and unused site data are never revealed merely to decide whether a test holds.

For $w'=H_{S/2}(\cdot-z)$, $|Z|\le e^{\eta l}$ and $l\le C_1\delta d\log t$, this gives, simultaneously for the relevant poles,
$$
 H_{S/2}1_E\le C e^{-l} \sum_{a\in Z} H_{S/2} W(\cdot+a)
                          +t^{-c'\epsilon d}                         \tag{3}
$$
except for a set negligible under $\mathbb Q$. Choose $u$ e.g. $t^{\epsilon d/30}$ and $\delta$ sufficiently small. Constants in the exponents can be reduced. If the success is already known by a specified trial, its indicator can be bounded by the same final success indicator. For tests supported on two balls of radii $t^{C_5(\rho+\delta)}$, including perhaps a translate, and of cost at least $c_6\delta d\log t$, one can use $w'=w$ instead and **bound the disclosure indicator by one**. Provided $C_5(\rho+\delta)$ is sufficiently small and $D$ sufficiently large, the resulting weighted count is $\le t^{-A}$ including any fixed polynomial multipliers. This is the appropriate estimate for the endpoint alternative of notes/arrival-paths.md. The radius there need not be small relative to $S^{1/2}$.


A variant of (2) counts repeated attempts to use a local test. Each attempt for $y$ begins predictably while $M_y\le e^{l/2}$, with no earlier success, and then tracks the test until the end. Conditional on starting, success has probability $\le e^{-l/2}$. If at most $B$ attempts are used per point, separate them by rank for this bound and use (2) with each new process started on the attempt, normalized by its value then. With a zero current value the test cannot later succeed under the original law. The activity on each attempt before starting is just the constant one. This gives
$$
 \sum_y w_y n_y 1_{E_y}
 \le C e^{-l/2}\sum_y w_y n_y+C(1+|Z|^2) B\|w\|_\infty u,             \tag{4}
$$
where $n_y$ is the number started, under the same convention on failure probability per color and rank. It suffices that $B\le t^{C_7}(1+|Z|)$, as in the application. The predictable starts at a given step can be simultaneous, since at most one test per color sees the actual site draw of that step. An attempt need not lead to any further disclosure. For $l\le C_1\delta d\log t$ the last error in (4) is again smaller than $t^{-c'\epsilon d}$.

We will also use replacement of actual trial sums by conditional means and conversely, even multiplied by bounded predictable costs depending on $F_j$. One direct form applies to $0\le Z_j\le t^{C_8}\|w\|_\infty$:
$$
 \mathbb E_{\mathbb Q}\sum Z_j
 \le 2\mathbb E_{\mathbb Q}\sum\mathbb E_{j-1}Z_j
        +C t^{c+C_8}\|w\|_\infty ,
$$
and conversely. The products of $\exp((Z_j-2\mathbb E_{j-1}Z_j)/a)$ for $a=2t^{C_8}\|w\|_\infty$, or of $\exp((\mathbb E_{j-1}Z_j/2-Z_j)/a)$, prove this by the entropy inequality. A relative error $t^{-A}$ is available at an additional polynomial cost by taking a smaller exponential parameter. The polynomial per-trial bound holds for the applications with clipped trials. For the comparisons with untruncated means the deterministic omitted error in (1) summed over distinct roots costs at most $t^{-A_0}$ against a unit mass weight. This error must retain any small prefactor multiplying (1).

## Interactions at bounded spatial shifts

Introduce the quantity
$$
     C(a)=\mathbb E_{\mathbb Q}\sum_j\sum_z w(z)T_{F_j}(z)
                                    1_{F_j}(z+a)
$$
for a deterministic shift $|a|\le t^{1/6}$. We describe a common upper bound in terms of $Y$ and the near potential at trial starts. The bound will also be used with actual visits and actual jumps in place of the conditional mean. For actual counts one first uses the trial replacement above. By (3) of notes/annuli.md, on displacements exceeding $S^6$ one pays at most $C Y+O(t^{-A})$. Indeed move the weight by the last smoothing kernel to the $T_{F_j}$ site, replace $T_{F_j}$ by $V_j$ against the predictable smoothed $1_{F_j}$, then increase the latter field to $W$, sum, and apply the energy estimate. The term $E_*$ is paid using distinct starts. No comparison between the weight at a far endpoint and the weight at the **start** is needed. For a truncated comparison near the exterior all shifts lie within the allowed buffer.

For displacements at most $S^6$ the visit, departure and proposed destination kernels are bounded by the corresponding unabsorbed kernels. Add these truncated kernels together, with $\delta$ for convenience, calling the result $K$. It has mass at most $C S^{12}$, and outside the near ball it is zero. The near contribution is at most
$$
          C\mathbb E_{\mathbb Q}\sum_j w(o_j)
                             (K*W)(o_j+a)+O(t^{-A}),                 \tag{5}
$$
since $W$ contains all earlier sites and the weights are comparable. For a crossing to an old external site the observation is outside the interior and can be discarded by its weight. For an auxiliary shift or convolution of (5) use the corresponding translate. Shifts up to any specified fixed multiple of $t^{1/6}$ can be included by increasing the buffer. Let $Z_0$ be $Y+U$ plus the supremum of (5) over the required shifts, with its constant omitted. It follows that the interactions are bounded by $C Z_0+O(t^{-A})$. The same is true for a fixed finite moment of the **number of hits at a given old site in one trial**, summed over old sites and trials with the weights. In fact for a fixed power $l$ the one-site expectation is at most
$$
                 C (T_{F_j}*L_l)(y) \,1_{F_j}(y),
 \qquad \|L_l\|_{1,M}\le C_{l,M}.                                    \tag{6}
$$
To see this, let $X$ count proposals to $y$ and $D_0$ be the number of departures from its neighbors divided by $D$. Expand the successive increments of $X^l$, replacing each next proposal indicator by its conditional mean. Since earlier partial counts are at most the final count one obtains
$$
          \mathbb E X^l\le C_l\mathbb E[(1+X^{l-1})D_0]
                    \le \tfrac12\mathbb E X^l+C_l'\mathbb E[D_0+D_0^l].
$$
Use finite prefixes first. By convexity $D_0^l$ is at most the average of the $l$-th powers of the departure counts there. Cut at the entrance to the block containing the departure site as for (1) in notes/annuli.md, retaining the actual prefix visit probabilities. The last block and all departure counts at its sites are bounded by the unrestricted trial on common stacks. This proves (6). Truncate $L_l$ to a small power of $t$ with arbitrary polynomial accuracy from its moments. For the tails one can sum the $T_{F_j}$ against unit-mass test weights shifted by arbitrary displacements, paying at most a constant by (1), predictability and $\sum V_j\le1$. Thus (6) gives the bound $C_l Z_0+O(t^{-A})$.

## Long hits at a rare event

Among old hits at displacement larger than $S^6$, use the conditional mixture of (3) of notes/annuli.md to label hits. Concretely for any such trial and location, let $g$ be the upper bound $C(T_{F_j}*H_{2S}*L_*)(y)$ and $e$ the error bound $E_*(y-o_j)$. Label each of these hits independently given the trial with probability $g/(g+e)$, with arbitrary choice if the denominator is zero. Thus conditional expected **labeled** counts satisfy the heat bound with no additive error. The complementary count has a translation invariant error majorant summed from distinct starts, so can be paid with a sufficiently high polynomial margin. A displacement measured from the previous emitting site instead of the trial root changes the radius in this statement by one, harmless in the proof of (3). Use the labeled arrivals, or their associated at most two pending jumps, as roots of the forest. Write $H_j(y)$ here for the labeled count, including the requirement $y\in F_j$.

Take a local test as in (2) with $l\in[c_0 d\log D,C_1\delta d\log t]$, allowing any fixed positive decrease of $c_0$. Suppose $|Z|\le e^{\eta l}$ and its shifts are in the allowable comparison range, e.g. within $t^{1/8}$ of zero, or of a fixed translate of that magnitude. For $\eta,\delta$ small enough,
$$
       \mathbb E_{\mathbb Q}\sum_{j,y} w(y)H_j(y)1_{E_y}
                \le C e^{-l/10}(Z_0+t^{-A})+t^{-c'\epsilon d}.         \tag{7}
$$

For the contribution from tests having already reached $e^{l/2}$ before the trial, require this flag predictably together with $1_{F_j}$. Use trial replacement on the labeled hit count, then the exact conditional upper bound by $g$. Move the weight across the smoothing kernel as above and use (1) to replace $T_{F_j}$ by actual $V_j$. The error from this latter replacement should retain the predictable flag. For precision, it is bounded at the mean by the actual sum (up to a constant) plus
$$
 C\mathbb E_{\mathbb Q}\sum_{j,x} w(x) E(x-o_j)
               (H_{2S}*L_* *1_{E^-})(x)
$$
where $E^-$ is the **final** event of having reached $e^{l/2}$. The sum over starts is at most $t^{-A_0}$ pointwise. Use (3) on $E^-$ to make this error $\le C e^{-l/4} t^{-A}+t^{-c'\epsilon d}$. The main term is bounded by
$$
 C\mathbb E_{\mathbb Q}\langle w W,H_{2S}*L_* *1_{E^-}\rangle ,
$$
which is $\le C e^{-l/4}Y+t^{-c'\epsilon d}$ by (3) at level $l/2$ and the energy inequality. This uses that the remaining smoothing time after extracting $S/2$ is still at least $S$.

For trials starting with no previous crossing of $e^{l/2}$, use Cauchy–Schwarz on the weighted probability space indexed by $(j,y)$. The first squared factor counts $H_j(y)^2$, already bounded in (6). For the second factor we need only count pairs with positive labeled count and $E_y$. If the trial makes any disclosure in $y+Z$, start an attempt for (4) just before its first such disclosure, requiring $y\in F_j$. The marker has not changed since the start. If it makes none, start the attempt just after the trial whenever $H_j(y)>0$, still before any further site data have been exposed on this support. To make the first rule include disclosures when the old hits are themselves processed, either include these in that trial or begin the second attempt immediately before processing them. The total number of attempts at $y$ is bounded by a fixed polynomial times $1+|Z|$ by the local departure and arrival bounds. In particular one may count at most a constant times all the local visits, jumps and inputs on the support and hits to $y$ (including their repetitions). If $E_y$ occurs, every pair we require has an attempt. By (4) the second squared factor is bounded by $C e^{-l/2}$ times the expected weighted count of attempts plus $t^{-c'\epsilon d}$. This count is at most $C(1+|Z|)(Z_0+t^{-A})$. Indeed a first contact with the support in a fresh trial requires a visit or jump there, and the other attempts require an old hit at $y$. Apply the shift estimate and (6), moving weights by bounded ratios. This proves (7), with room to reduce $c'$.

The supermartingale argument only asks that a test update at a disclosure in its support. It is not necessary to decide which sites were exceptional before selecting the order of the trials. In (7) a specified shift of the test by a displacement $a$ is permitted, replacing $Z$ by $Z+a$. This does not require a sum over all possible shifts unless different shifts are to be tested simultaneously.


## Applying these estimates to the forest

Form the chronological forest of **pending outgoing jumps** at old sites, with one node per such jump and position its source. When the pending jump enters another old site, count the resulting at most two pending jumps as ordinary children. When it generates a fresh trial, old hits from that trial generate ordinary children up to displacement $S^6$, measured from the pending jump's source. Initiate new weight-one roots at jumps produced by the labeled long hits in (7). For the long-hit error, use roots of weight $t^\delta$ (the cap). Origins of fresh trials that were not themselves produced by a node can likewise be treated as a separate type of root with cap weight when needed. It is convenient to give each exceptional pending jump (an artificially postponed step or interrupted trial work) a node at its source with cap weight. Their outgoing steps then use the same ordinary law. When postponing for artificial killing do so **before** drawing the physical direction. The original extra inputs and external inputs can be included separately, since the contribution from the single interior input or the external layer and all its possible children at near displacement are negligible in these weights. A transition from outside the region in which the multiplier tests are validated can be made a cap root if of near displacement. It is then still far from the observation and costs a negligible amount. Such conventions prevent a path of near transitions starting outside from having to use estimates on marks near the external boundary. A cap root cannot have a deficit of the second kind in the deterministic lemma, since that proof assumes total losses less than $\delta\log t$ and a positive initial cap. The requisite ranks for the transfers are among the ordinary departure slots with a deterministic fixed factor if necessary.

Let $\mathcal R$ now count all nodes with the weights $w$ in $\mathbb Q$ expectation, and let
$$
                  Q_2=\mathbb E_{\mathbb Q}\sum_v w(x_v) q_v^2.
$$
The additional cap roots cost
$$
         E_2=t^{2\delta}\mathbb E_{\mathbb Q}
                   \sum_{\text{cap roots}}w(x_v).
$$
Use the larger of (5), over all shifts up to $a_0$, and zero, and add $Y,\mathcal R,U$ and $E_2$ to this supremum to define $Z(a_0)$. Take $t^{1/7}\le a_0\le 2t^{1/6}$, retaining provision for enlarging it a little. Then
$$
       Q_2\le C(Y+E_2+t^{-2\delta}\mathcal R)+O(t^{-A}).             \tag{8}
$$
Indeed the $w$-weighted mean number of labeled roots is $\le CY+O(t^{-A})$ by the first part of the long hit proof without a mark. Squaring the maximum in the definition of $q$ costs at most the sum of individual squares. For ordinary children, the weight of their parent is predictable at their creation. Apply (6) of notes/annuli.md with a trial replacement bound for the actual sums, including parent $q^2$, and the bounded-ratio estimate between parent and child positions. The bound is at most $4 Q_2/20$ plus a negligible error since the per-trial quantities are polynomial times the weight supremum. For transfers the sum of squares over later ranks and displacements is bounded irrespective of the realized sites, so this costs $< Q_2/10$ by the small choice of $c_*$. The floor costs $t^{-2\delta}\mathcal R$, and the cap only reduces the sum. This proves (8).

At a site $x$ let $B(x)$ vanish off the effective marked balls, be at most $D^{C_9}$ for only fixed marks, and be at most $r^{C_{10}}$ when the largest effective radius there is $r\ge D$, choosing the exponents fixed. The fixed-radius exponent needs to be set before $L$. Apply notes/arrival-paths.md with terminal factor $\max(1,D B(x_v+a))$ for any $|a|\le a_0$. The first alternative costs $O(t^{-A})$ including the polynomial bounds on ranks, $B$, and other multipliers. For the second, the test at the weight-one root permits (7) after reducing the cost by the constant factor in the deterministic lemma. The test support includes locations within $t^{C\delta}$ of the translate. The same proof of (7) works for these shifts by taking the near potential supremum up to $a_0+t^{1/8}$, choosing $\delta$ small. Each displacement and rank leads to at most one endpoint per root. On the second alternative $B(x_v+a)$ is at most $\exp(\eta m_1)$ for sufficiently large $D$, where $m_1$ denotes the lower endpoint of the cost bin. Indeed its logarithm is bounded by $C m_1/d$ for the included translated mark. Pay both of the similar factors for endpoint positions and ranks, and compare weights at root and endpoint. By choosing $\eta$ sufficiently small the products are summable with the exponential in (7), with sum below any desired fixed power of $1/D$. The strong last error of (7) pays the whole remaining sum of these factors. Thus, off these alternatives, use $D B\le q_v$ and (8) to obtain
$$
 \sup_{|a|\le a_0}\mathbb E_{\mathbb Q}\sum_v w(x_v) B(x_v+a)
              \le o(1) Z(a_0+t^{1/8})+O(t^{-A}).                     \tag{9}
$$
In this inequality $o(1)$ may be replaced by any fixed inverse power in $D$ by requiring a corresponding higher terminal factor in the path lemma (and choosing the parameter order anew). In the displayed version $\sum w q_v$ is bounded by $(Q_2\mathcal R)^{1/2}$. All uses of (9) with translated arguments mean the supremum **of expectations**, not the expectation of a supremum.


The near potential $K*W$ in (5) is bounded by $C+B$ for a choice of such $B$. To check this apply the intermediate- and large-radius parts of notes/annuli.md to each of the three profiles defining $K$. On a fixed ball simply use the bounded total mass. Through the polynomial switch $D^C$, at all other sites use the small-supremum test and (8) there, choosing a sufficiently large fixed cutoff for the supremum as needed for the whole polynomial range. Beyond that switch use (2) there with an arbitrary required power on the annular contributions. The cost on a failed large annulus is bounded by a polynomial in its radius, and every mark for that failure covers the region at that scale. On a polynomial-range test failure one may use the polynomial upper bound in $D$ for that entire range. This proves the claim without using a large fixed-radius exponent. It also applies to the truncated kernel $\int_0^S H_v\,dv$ and to sums of these profiles multiplied by fixed sufficiently small powers of $1+|z|$ relative to the exponent used in the local heat induction. For the integral of the heat kernel use the projection estimate of notes/late-rewards.md with $j=1$ for mass, and the walk argument splitting off bounded times for the fixed-power supremum (or use $\sum_{j\ge0}P^j$ up to a polynomial cutoff with the Poisson tail). For smoothing an annulus, times below $R^{1/4}$ have a negligible Poisson displacement tail. The terms above time $R^3$ are negligible by the group projection estimate, and the intermediate ones have the required heat part. We only use these variants with a fixed power in advance of $b$.

Every fresh start, except for external inputs, lies at distance one from a node of the forest, with at most one such start per node. The position may be random. For using (9), the event that $B$ is large somewhere within distance one is included by enlarging the effective mark regions by one, with the same polynomial costs. This just enlarges the constants in the path counting lemma or may be imposed when first defining the balls. Hence
$$
 Z(a_0)\le C(Y+\mathcal R+E_2)+o(1)Z(a_0+2t^{1/8})+O(t^{-A}).       \tag{10}
$$
Here external starts with negligible weight are harmless since all the kernels and counts are polynomially bounded. All constants in front of $Y+\mathcal R+E_2$ are independent of dimension in sufficiently high dimension. Iterating (10) for $C_A\log t$ terms absorbs the remainder for $a_0\le (3/2)t^{1/6}$. Indeed $\mathcal R$, $U$, $E_2$ and the expression in (5) have elementary fixed polynomial upper bounds, and the total shift enlargement is less than $t^{1/6}/4$. It follows that for all the shifts through $t^{1/6}$ the right sides of the basic interaction estimates may use $C(Y+\mathcal R+E_2)+O(t^{-A})$ in place of $C Z_0+O(t^{-A})$, and (9) has this same replacement with the small prefactor retained. This removes the dependence on the near-potential supremum.


## Counting old hits with zero output

For charging changes of terminal bits add one node without children whenever an old arrival gives **no** emission. Now every hit is represented and the number of nodes per arrival is still at most two. Use this convention also in $\mathcal R$ in notes/cross-pairs.md. The same conditional upper bounds count these nodes, and they generate no actual trials. Their ranks at a site are bounded by twice the number of inputs there plus the number of genuine additional roots there. This is at most a fixed multiple of the local departures and the neighboring departures plus one in the interior, even with budgets (interior drive at most one). Thus increase the fixed rank exponent to $204$ and enlarge the effective high-departure marks by one step. The path lemma uses no other property of ranks besides the upper bounds and their uniqueness at the position. In particular (8)–(10) and (1) of notes/cross-pairs.md hold with these added nodes.

