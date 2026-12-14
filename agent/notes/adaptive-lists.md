# Adaptive placement of disjoint lists

Working proof under the assumptions of packing.tex. The remaining problem of summing graphs is separate.

## Statement

In the finite torus test assume χ≤N^.1, E B^200≤A and s/2≤r≤r_+. A list is sampled with the nonterminal measure of lace.tex, filtered for disjoint supports internally. The displacement from the start to the next absent root has kernel U_h for h pieces. Thus U = Σ U_h, with U_0=δ. Before sampling a list choose its anchor x and which end to pin there. This choice can depend on all earlier lists. The last end is the position of the absent root, which need not be disjoint from the support. When this end is fixed we translate the list after sampling the relative configuration, without imposing any other restriction.

Fix 0<δ₀<1. In sufficiently high dimension depending on δ₀, λ, A, take h₀≤h≤χ, h₀ a fixed integer, and m≥C D h. Use H_m=exp(m(P−I)). Among n sequential lists of h pieces, except for mass at most exp(−c n) of the unnormalized iterated measure, if all supports are disjoint then one can retain at least (1−δ₀)n anchors, with multiplicities, for which the counting measure μ satisfies

    <μ,H_m μ> ≤ C n/h⁴.

Here and below C,c are allowed to depend on δ₀,λ,A. The same proof works for list lengths chosen predictably in [h,2h]. Arbitrary additional randomization by probability kernels before choosing anchors is allowed. If h>χ, the unrestricted mass of an n-tuple is instead at most exp(−c n h/χ) for large D, by submultiplicativity and the level estimate below.

## Spatial estimates

Write u_j=ΣU_j. The length-marked recursion of intrinsic.tex, with terminal mass series replaced by 1, gives

    u_j=t^j+O(1/D),    1−t=(1+O(1/D))/χ,     t≥c.

Thus u_j≤1+C/D for all j, and u_j≥c for j≤2χ. Also u_{i+j}≤u_i u_j by discarding disjointness at a cut. At j=ceil(χ) the mass is at most a fixed constant below one, proving the asserted exponential bound for h>χ after absorbing the remainder of length less than j.

In shortest Euclidean distance we have Σ_z |z|² U_j(z)≤C j. Indeed let U(k,z) and M'(k,z) be the series with spatial Fourier transform at k, with z marking length. The formal identity

    U(0,z)−U(k,z) = U(0,z) U(k,z) [M'(0,z)−M'(k,z)]

follows by subtracting the two renewal equations. At each of the d fundamental frequencies (2π/N)e_l, take the coefficient of z^j and sum, multiplying by N². The right side in absolute value is at most C j Σ_{a≥1} ||M'_a||_{1,2}≤C j by summing the absolute grouped bounds in lace.tex and the uniform bounds for u_i. In this estimate symmetry of each M'_a allows using 1−cos, controlled by the squared displacement in the coordinate. The left side dominates a constant times the desired second moment.

In the following bounds Λ denotes a nonnegative measure of bounded mass, varying between estimates. The marginal measure of a marked site anywhere in the support relative to either end of a length-j list is bounded by

    C Λ*U*T.

For a mark relative to the start, split at its piece, sum the preceding list over lengths with U, and use u_l≤2 for the complementary length. In the piece the mark comes from a slot h' in the list of its root block, different from its distinguished position b. For a site in the block use δ≤T, and for an outgoing branch cut there and use T, as in formula (3.2) of packing.tex. For a mark relative to the other end sum the suffix with U and use u_l≤2 for the prefix. The remaining shift is h'−b ≠0. In particular the mass of lists where the last end lies in the support is o(1), since ||U T−δ||_∞=o(1). Every convolution of ≤16 factors from U,T,G (also at any lower tested r) has bounded supremum, by Young and the ℓ^(48/47) bounds. With an independent P step the supremum is o(1).

For a piece count all sites of the root block and of side subtrees whose bridge depth from the root block is ≤a, excluding its dummy leaf. Let Z_a sum these counts over a list of length j∈[h,2h]. For a≤C₁ h,

    E_list Z_a² ≤ C(C₁) h⁴.

Here E_list denotes integration against the list measure. In one piece the total masses with one and two such marks are bounded by C(1+a) and C(1+a)³, using root slots as above and intrinsic.tex on each detached subtree. In the second estimate two marks in one subtree use its second moment and two subtrees use independent first moments. The root slots, including the distinguished one, require at most the third moment of B. Split at the one or two marked pieces, bound all fixed-length gaps by 2, and count at most 2h or 4h² choices. This proves the estimate.

Let F_a be the indicator of this same set of sites. At any lower admissible density use the walk resolvent G' of packing.tex for that test. We also have

    E_list <F_a,(G')² F_a> ≤ C(C₁) h².

In distinct pieces use at most 4h² choices of positions and the bounds from the two slots in each marked piece. The displacement between sites uses two T kernels, the gap of fixed length between pieces, and bounded joint shift measures. All fixed gaps have mass ≤2 and ||T*T*(G')²||_∞≤C. In the same piece but in different slots one has the same bound without a gap. For both marks in one outgoing subtree use the two-mark last-common-ancestor bound there with the first T kernel restricted to a site at depth ≤a and thus of total mass ≤C(1+a). The final two T kernels still leave bounded supremum after including (G')². There are at most 2h choices of piece. This covers repeated marks too.


## A trial with a target set and obstacles

Suppose that h≥h₀, h≤χ. By continuity take density r' in [s/2,r] with χ'=h, using the uniform bound on χ(s/2). Use q'_y and G' there. Fix any set S and an anchor x at either end of a list of j∈[h,2h] pieces. Fix any deterministic set L which contains at least one of x+b,x−b for every displacement |b|≤C₂√h. For C₂ large enough the following dichotomy holds. Either mass at least c of the lists touch S with their support, or mass at least c of them contain a group A of between c h² and C h² sites in their support and in L for which

    q'_y(S) ≤ ε₀,      ((G')² 1_A)(y) ≤ C,       y∈A.

Here ε₀ is the constant in packing.tex.

To see this, count side leaves built in the following way. Choose i in {0,…,j−1} and k in {0,…,h−1}. Take an open list of i pieces to w, a split at w, and from two retained independent P jumps take respectively a list of k pieces ending in an artificial vacant leaf y with immediate sleep, and the remaining j−1−i trunk pieces. Thus the split has two retained jumps, the first into the side branch and the second toward the next trunk piece. Its weight, including the side leaf, is r u (1−κ)²(1−r)s. The last trunk destination is the absent endpoint if i=j−1. Require the three list supports and the singletons w,y to be mutually disjoint. If the second jump is directly to the absent endpoint, it must miss its own piece support (the split site, the side list and y). There is no need to avoid earlier supports at this absent endpoint. With these restrictions one obtains a marked list counted by its ordinary mass. The marked leaf determines its unique side path and split. In particular, we count distinct y, all among F_h, without any multiplicity of schedules.

Ignoring restrictions gives mass bounded above and below by positive constants for each i,k. Prior to discarding conflicts the displacement of y relative to the specified anchor is symmetric and has second moment ≤C h by the spatial estimates. Thus a fixed positive mass has y in L. Conflicts cost o(1) per i,k uniformly. Here are details. Center the prefix at its last end w. The other two lists use independent P steps at w. A conflict within the prefix with w or within the side list with its endpoint costs o(1) by the endpoint estimate. Between the independent groups (prefix plus w, side list plus y, continuing list) each marginal is bounded by CΛ*(δ+U*T), with an extra P step for each non-prefix group. This includes a specified endpoint since U_k≤U. Thus the sum for one common position costs o(1). For the empty final list add its starting site temporarily to the third group to impose the absent-endpoint restriction. Dropping the unnecessary restriction on hitting the prefix is harmless for the lower bound. Therefore the marked mass with y in L is at least c₁ h².

Suppose this mass includes at least c₁ h²/2 marks with q'_y(S)>ε₀. Replace the artificial leaf at y by an independent r trial marked at a site z of depth ≤a₀=ceil(C₃ h), requiring its range to meet S. Before imposing compatibility this has mass at least c h per such mark, counting choices of z. Indeed at r' the contribution from marks deeper than a₀ is at most ε₀ h/2 by the level estimate summed through a₀ and subtracted from χ'=h. Take C₃ large and then D large. At r, both the depth-truncated count and the hit event are increasing under the same stacks. Old nonbridges persist, and depth can only decrease on adding edges.

The inserted range must miss the previous supports after y has been removed. The cost in marked mass for a conflict is o(h³). To check this at fixed i,k drop all other restrictions. The marginal of a contact in the inserted trial relative to y, with z as above, is bounded by

    C h Λ*T*T.

Use the ordinary two-visit diagram with the last leg to z restricted in depth to ≤a₀, since cutting at its ancestor preserves that bound in the detached trial. Summation on this leg costs ≤C h. A contact with the prefix, w or the continuing list has an independent P displacement on the way to y and hence costs o(h) by Young. For a contact with the side list itself express that list relative to its last end y. For the contact displaced by zero from y use the o(1) endpoint coverage estimate for the list and mass ≤C h in the inserted trial. For a nonzero displacement the two marginals, after dividing the inserted marginal by h, are invariant and bounded in ℓ². To obtain a vanishing overlap use the stronger ℓ^(48/46) bounds for both from their two factors. More explicitly each off-zero marginal has supremum o(1) from invariance and orbit size at least D, hence ℓ² norm o(1) by interpolation. This proves the claimed cost.

After concatenation the result is an ordinary open list whose support meets S, with a marked site z among F_{h+a₀}. The side path of z now identifies the split, and at most h choices of its ancestor entrance identify y. Cutting there reconstructs the side list, with the dummy data paid by their probability. The absent trunk endpoint is allowed to overlap the insertion unless its last jump is the split itself. In the latter case also exclude that endpoint in the preceding contact bound, using the independent P from the second jump. Thus the resulting marked mass is at most
       
    C h E_list [Z_{h+a₀} 1_{support hits S}]
      ≤ C h³ sqrt(mass of lists hitting S).

The lower bound c h³ after removing conflicts proves the first case of the dichotomy.

Otherwise the good leaves in L have mean at least c h². Their second moment is ≤C h⁴ by the bound on Z_h. Hence a fixed positive mass has ≥c h² good leaves. Exclude lists on which <F_h,(G')² F_h> exceeds C₄ h², with C₄ large. A positive mass remains. A further deletion of at most half the good leaves bounds the internal potential on them by a constant by positivity and Markov. Retain a deterministic subset of cardinality between c h² and C h². This proves the second case.


## Greedy selection of the anchors

We give the two heat estimates needed here. For any finite nonnegative μ and displacements b,

    (H_m μ)(x+b) (H_m μ)(x−b) ≥ exp(−C D |b|²/m) (H_m μ)(x)².

In one lifted coordinate the displacement is U−V for independent Poisson variables of mean a=m/D≫1. Write p(k)=P(U−V=k). For k≥0 the conditional mean M of U given this difference is ≥c a. Indeed the conditional law relative to that at k=0 has increasing likelihood proportional to the falling factorial (U)_k. At zero the weights a^{2l}/(l!)² increase by a factor ≥4 up to floor(a/2), proving the bound. Now p(k−1)/p(k)=M/a, and p(k+1)/p(k)≥E[a/(U+1) | U−V=k] by increasing U. Jensen gives the product of the two ratios at least M/(M+1)≥exp(−C/a). Reflect for k<0. Adding the quadratic C k²/(2a) to log p(k) thus gives a convex sequence, which implies the displayed bound for arbitrary displacements upon taking products in all coordinates. Periodization and convolution by μ preserve it by Cauchy–Schwarz.

Also H_m(0)≤C h^−6. Indeed the first twelve independent coordinates have largest mass ≤C((D/m)^.5+1/N), by the elementary Fourier sum for a circle with multiplier exp(2a(cos θ−1)). Here h≤N^.1. The estimate in terms only of (D/m)^6 uses m≤D N². For larger m use C N^−12 directly. Finally, for any f,

    <f,H_m f> ≤ C h^−2 ||G'f||₂²,

by the walk symbol comparison for density r', since m≥h.

Start with μ=0. Accept each proposed anchor x when H_m μ(x)≤L₀/h⁴ and add it to μ. Otherwise reject it. Take L₀ a large fixed constant. Whether or not the support constraint holds, the final μ has

    <μ,H_m μ> ≤ 3 n L₀/h⁴

by the incremental energy identity and H_m(0)≤C h^−6. At each rejection use the dichotomy with S the union of all previous supports and L the current set where H_m μ≥L₀/(2h⁴). It has the required paired property since m≥C D h with a sufficiently large constant. Call a rejection a success if the new support touches S or if it provides the group in the dichotomy. In the latter case save such a group by a deterministic rule. The mass of success conditional on the past at a rejection is ≥c.

If supports are disjoint, let f be the indicator of all saved groups. They obey the hypotheses of packing.tex at density r', by monotonicity in the target S for q'. In particular ||G'f||₂²≤C||f||₁≤C n h². If b rejections were successes then

    c b L₀/h² ≤ <f,H_m μ> ≤ C n sqrt(L₀)/h²,

where the first inequality uses pointwise growth of the potential and the second uses Cauchy–Schwarz for H_m. Consequently b≤C n/sqrt(L₀).

Let a be the number of rejections. For the unrestricted sequential measure the integral of exp(c₀ a−b) is at most (1+C/D)^n when c₀>0 is sufficiently small. This follows by integrating one step conditionally, since a rejected step gives ≤exp(c₀)(1+C/D−c(1−exp(−1))) and an accepted one gives ≤1+C/D. Choose L₀ large enough that C/sqrt(L₀)<c₀δ₀/4 and D sufficiently large. Then disjointness with a≥δ₀ n costs at most exp(−c₀δ₀ n/2). This proves the assertion.

## Limits

The adaptive estimate concerns disjoint open lists in an iterated product measure. Additional conditioning such as a closing jump must be paid for separately. It does not yet prove an estimate for the full collection of links in an arbitrary rooted block.
