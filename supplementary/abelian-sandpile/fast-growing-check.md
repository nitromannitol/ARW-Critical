# fast-growing: checks of the text

These reports are by AI models. No person has checked the proof.

The file here is [fast-growing.tex](fast-growing.tex), SHA-256 `1a462c55506a5500949ed5fda46e67076b2086b98a66827f47683d034fcec90f`. It joins the following sources, in this order. Their SHA-256 are:

- `fronts.tex`: `6f4164f3ac76cc18f445dafb74e4eb88a198a27fb9bc36426dba87c0b99afa33`
- `slopes.tex`: `32aec395d6309c6dcc35449a430f1f4596b93eaf2f5d2597d86b5421d65cab56`
- `grid.tex`: `6ab9335819c8581befb1e93418207a68a3caa1d4dd33d6532a244c3ec13c4ffb`
- `construction.tex`: `25538f8faed3149439099b869d87fc1b6a2c53b8822b92121df9da6b5d459688`
- `quadratic.tex`: `f871492e066d52a85126ddad90a95fac4bb4c8fe65f1b4dc37b2ef1f23c63d55`
- `exponential.tex`: `d2bb3b27e123e1c3aed2c250b2239b4c4a2ea21e434035fe7a2eaee5c74cc85b`
- `octagons.tex`: `3652a4103754c0c6aa9adb65d2ae7be05bdb9923460f0d85226c927241b47d41`
- `planar.tex`: `61b6e3c2d8e711b1fcf3f5c7209900e7dd9252c46644430cb3b7abd63ff9dc43`

A program compared the joined text with the sources word by word. The differences are those described in the section "Provenance of this text".

---

## Report of the second reader (Claude), 27 December 2026

The second reader compared this text with the eight notes, read all of it, and opened every reference from one part to another. It did not derive the long estimates again.

- Apart from preambles, summaries, labels and references, each part agrees with its note.
- Every reference to another part leads to a statement that contains what is used, with the same dimension, signs and definitions. One reference, in Part 8 to the test after Lemma 2 of Part 1, needed the remark that this test does not use condition 1 of the theorem there. The remark is now in the text.
- No part uses a later part. The proof of the classification in Part 8 does not use Parts 4 to 7. They serve as examples, and the statement that the listed exponents occur rests on them.
- The growth orders in the abstract are those of the theorems, and $|T_n|$ counts distinct sites in every part. The abstract now also names the equation on the circle of directions that enters the number $s$.
- The main printed tables of Parts 4 to 7 and of Section 7 of Part 3 were computed again and are correct. The sizes of the removal rounds in Part 5 and Lemma 4 of Part 7 were not computed again.
- The three-dimensional table in Part 6 did not say how its digits are ordered. With rows $[y]$ the inequality holds with slack sum 25. With rows $[x]$ it fails. The text now states the order.
- Terms used without a definition (accessible, elementary segment, affine profile, odometer) are now explained where they first occur.

After this report two sentences in Part 2 were made more precise, as the referee of `exponential.tex` suggests below. The other small clarifications suggested by the referees of `quadratic.tex` and `octagons.tex`, which they say are not needed for the proofs, were not made. The theorem numbers cited from Fey, Levine and Peres, from Lawler and Limic, from Armstrong, Sirakov and Smart, and from Colcombet, Jurdziński, Lazić and Schmitz were then compared with those papers, and they agree.

---

## Report of the referee on the classification and what it uses (GPT-6.3 Astra), 27 December 2026

The referee checked `planar.tex`, Part 8 here, as an input to another note, which is not published, and with it `fronts.tex`, `grid.tex` and `slopes.tex`. Two passages on other notes, on linear growth and on rational exponents, are left out. Line numbers are those of the separate notes. Nothing else is changed in the wording.

### 1. Binary tests and slopes — CORRECT

**Fronts, Theorem 1 and Lemma 2** (fronts.tex 20–291). A site in a vacant fort can have at most $b$ occupied neighbors. Existence of a confining fort with a threshold for each residue in a given direction is exactly the finite difference inequalities of lines 66–83, by infimizing projections and choosing a recurring set of supporting steps. Simple cycle displacements give finitely many rational cones. Incidences count separately at small periods. The primitive candidate normal bound follows from cycle length $\le m^2$ and displacement in $m\mathbb Z^2$. Positive spanning gives a finite cap of any integer height $k$ by translating the closed half-plane indicators so only one transition occurs per stencil in each sum, then taking the minimum over directions. The support is $O(r+k)$ in radius for a prescribed ball of radius $r$. Height one gives finite binary closure for finite seeds.

For necessity, assume all finite seeds give finite binary closure. Remove the sites in finite forts. The remaining set $U$ has at least $1+b$ remaining neighbors per site by the finite attachment argument. If $U$ is empty, bounded translates of finite forts stop every direction. Otherwise an unstopped integer half-plane has an eventual periodic tail, since lowering by a period of nonnegative projection preserves occupation. Components of a periodic set have finite quotients under their preserving periods, by comparing sites of the same residue. An unbounded rank-one component in the outward direction could reproduce its forward occupation from a finite cross-section, by tracing the bounded increments back to that section. Bounded-projection components have uniformly bounded projection diameters and cannot carry arbitrarily long connected histories. Hence an unstopped tail has a rank-two component. Its repeated paths wind around any fixed site of its complement, whose components are therefore finite by planar separation. The components of the complement of the whole tail are finite forts. Thus the tail contains $U$. A nonempty relative fort in $U$ bounded below in projection, after bounded attachments and period translation, would block such a site. This proves Lemma 2, which here assumes finite binary closure.

The relative-fort test uses the same rational cones on subsets of the remaining types. Thus an open semicircle with no stopped integer normals consists entirely of normals whose half-planes fill $U$. A finite derivation of each type from seeds at any fixed strictly earlier projected distance follows by translation and is uniform for a compact set of such directions by a finite cover. This also proves the segment lower bound by recursion from a strip of fixed width, taking height $\le s/(8L)$ from a middle half of length comparable to $s$. For the two limiting tangents, the finite-stage thresholds $r_i(k)$ of lines 213–225 increase to positive values. Maximizing $r_i(k)-\eta k$ at a positive stage yields a strict negative projection on each cycle of chosen predecessor steps. Let the normals approach each tangent from inside the semicircle, fixing the finite choices on a subsequence. The resulting cycle inequalities are lexicographic, hence the two sets of shortest-path offsets in lines 242–252 exist. At the strip edges the time $v\cdot x+c_i^\sigma+BT^2/R$ decreases strictly along the chosen predecessors for $B$ large then $R$ large. In the middle, bounded derivations for the compact set of gradients of the unshifted time give a strict decrease after allowing the bounded offset and the quadratic Taylor error. A bounded time slice of the strip then generates the infinite forward strip. This contradicts the finite-seed assumption. The stated equivalence is about the binary closure. It gives only a necessary initial test for full robustness. The inner cube estimate in the dependency audit, A justifies this necessity for the point source.

**Grid, Lemma 4 and Proposition 5** (grid.tex 121–409). For $w\in\mathcal R$, $u\in\mathcal S$, a finite minimizing set for $u-w$ with strictly larger outside neighbors would be a fort by the unit gap. The class $\mathcal S$ is closed under minima. The class $\mathcal R$ is closed under maxima by restricting any putative finite fort to where a maximizing branch agrees, using the extra unit per unequal neighbor. Raising an integer function on a set of its violations $\Delta w>b$ preserves membership in $\mathcal R$ by the same fort subtraction check.

The precise bounding-game input of Grid can also be checked directly. At a type offer $|E_i|-a_i$ neighbors, with an empty offer interpreted as stopping forever when the number is nonpositive. The opposing choice of an offered neighbor gives the lattice displacement. A finite fort gives a uniformly bounded strategy for the offering player. Conversely outside the periodic union of finite forts prune a finite box as in grid.tex 175–185. Attach finite forts covering every neighbor of the survivors that belongs to the original union. The resulting finite fort would contain the survivors, a contradiction if there were any. Deletion order forces exit within the complement. Repetition forces unbounded displacement.

Here is an elementary verification of the needed positional conclusion without using the external game reference. In a finite weighted turn-based arena split the options at one vertex of the player seeking unbounded sums into two nonempty disjoint lists. If the bounding player has a uniformly bounded strategy from the start for each restricted game, the player also has one for the union. A strategy avoiding the split vertex suffices on its own. Otherwise obtain a bounded continuation at that vertex in each restricted game from one reachable history there. Play any one strategy to the first visit. From then on keep the two continuations separately, switching at each visit according to which list contains the next chosen edge. Each continuation resumes at that vertex, and total displacement is the initial displacement plus the sum of the two bounded partial displacements. This proves the claim by induction on the number of extra options. If bounding is impossible, the player seeking unbounded sums can therefore fix a single choice at each of that player's vertices while keeping bounding impossible. In that graph a reachable nonempty zero-displacement closed walk would allow bounding by eventual repetition. Conversely without such a walk every infinite play has unbounded sums, since there are only finitely many vertices and bounded integer vectors. The zero-walk test uses the finite connected supports, positive rational circulations with total displacement zero, scaling and Euler tours of grid.tex 233–241. Choosing the starting type freely at an added initial vertex gives simultaneous responses when no finite fort exists. The chosen steps meet every offer and hence contain at least $a_i+1$ distinct steps per type. This checks both decidability and the specific response selection needed from PHS.

For an upper list of integers $c_{i,e}$ with row sums $\le b(i)$ the type infima of $u-p\cdot x$ imply the ceiling inequalities, and flooring a feasible affine profile gives the converse. Normalizing offsets at their minimum and propagating upper bounds over the finite connected cell bounds lists on compact slope sets. For a lower list $d_{i,e}$ with row sums $\le h(i)$ and positive cost on every nonempty closed walk of zero displacement, the lower increment bounds force recurrence. Otherwise a finite fort has at each site an internal step with equality by the strict shortage of total excess over the lower bounds. Following such steps gives a forbidden closed walk. Rounding upward therefore excludes a full cone by the minimum property.

For a rational $p$ outside $\mathcal A$, cyclically raising offsets by $1/L$ at failing types must eventually raise every type by connectedness. The small last-raise perturbation makes the lower inequalities for $d=1-\lceil p\cdot e+s_j-s_i\rceil$ strict, since the previously tested increments were on the $1/L$ grid. For irrational slopes the relaxed ceiling argument in slopes.tex 160–186 works too. A fixed small relaxation remains infeasible by bounded offsets and lower semicontinuity. Raising by the relaxation at a failing type preserves the strict reverse test there until its next raise. This gives uniform local strictness by the finite lists of increments.

At a feasible rational slope use the tight incidences and remaining row allowance. With no finite fort, the selected steps just verified give exactly the lower list of grid.tex 313–319. Otherwise lower offsets on the periodic union of finite forts, preserving the upper bounds, since only tight outgoing steps can cost one extra. Recurrence up to constants of the bounded discrete normalized offsets would give a common decrement. Repeat to make it integral, localize backward on finite unions agreeing on the desired ball and all preceding stencils, then take the stated minimum with a constant translate. This produces a finite fort covering a cell for the corresponding integer profile. Periodic translates and separated bands give a strictly larger cone, impossible in $\mathcal D$. The same reasoning on integer representatives gives a recurrent one with **any specified compatible period** in $\mathcal C$. For real slopes the full cone test by finite forts of all types works because a strict cone attains all type minima on a finite set. Conversely the first radius of a covering fort is $|x|+O(1)$, has bounded neighbor increments, and its sublevel sets are forts. A small multiple in the rounded profile can only cost extra on the allowed tight steps. The test is a finite Boolean combination of rational linear systems on each compact rational box. A mismatch would already have a rational witness. This checks the dual description, including the real-slope extension.

**Grid, Theorems 1–3, Lemma 6 and Corollary 7** (grid.tex 411–673). At a polytope vertex the two independent active cycles repeat as crossing lattice walks. Their translates are connected, forcing integral increments across both periods on the tight edges and hence the reciprocal grid. At a common upper and lower point minimize the difference of the offset vectors. Four nonnegative integer sums have total at most three, so some outgoing incidence is tight in both lists and remains in the minimizing types. Repetition gives a common supporting line by the nonzero displacement condition. The common faces are points or segments with grid endpoints. A transverse crossing in two relative interiors contradicts the same supporting-line test on the mixed pair.

Given distinct recurrent representatives, stabilize their shifted maximum upwards. The two stated upper bounds force the result to be $g+\mathbf1_T$ for nontrivial periodic $T$. Each of the two complementary families has no finite relative fort under its stated allowance. All components are infinite and must therefore be parallel rank-one components by planar crossing. An essential simple cycle in each period cylinder lifts to a separating path. This orders the components in alternating sequence with bounded widths. The period shifts have the form $2k\,n\cdot v$ for $Lv$, with $k>0$ and $n$ primitive normal, so $n\cdot x=Lj/(2k)+O(1)$ on component $j$. Across adjacent components take the value on $T$ minus that on the complement in $\{0,1\}$. At a sink of the induced orientation on the finitely many component indices met by a putative fort, all extra allowance is used by exterior neighbors. This contradicts the relative-fort property. Taking rounded slowly varying values on the odd components and the neighboring maximum on the even ones now gives both signs of the small absolute-value perturbation and the Lipschitz variant. A transverse lift is excluded by taking the negative perturbation and using the minimum property. At off-grid rational slopes an integral-period translation with nonintegral slope increment produces distinct representatives.

A common upper list lifts each constituent slope segment by a maximum of the two floor profiles. Adjacent tails can be joined by a downward-shifted cone at a strict-cone point or an allowed multiple direction, and otherwise by localized fort removal to the unique recurrent tail. In the last case at a grid vertex the two initial endpoint profiles may use exactly period $m$ by the shortest-path offsets and integrality of $mp$. It is uniqueness for **that period** that is needed, consistent with planar.tex 91–99, 467–478. Extra periods cannot invalidate the constructed lift. Joins take place on strips wider than a stencil. This also checks the common-list and uniform translate conventions in lines 248–278.

### 2. Local geometry and comparisons — CORRECT

**Lemmas 2 and 3 and the line tests, 224–478.** First excess and the core bound are as in the main audit, §5 and dependency audit, §A. At a simple vertex work with its recurrent $g$ of error period $m$. The new background $h+\Delta g$ is still in $[0,3]$ by stability and the singleton test for recurrence. If a fort for $g$ is bounded below in projection $a$, form its periodic union $K$ and its one-sided union over nonnegative displacements. The latter agrees with $K$ sufficiently far in the positive direction since there are finitely many types. The periodic subtractions from $g-\mathbf1_K$ cannot go below $g-1$. A finite fort meeting that bottom level restricts there to a finite fort for $g$. The result must be $g-1$ by uniqueness and $K\ne\varnothing$. Localizing the finitely many subtractions in the positive tail of the one-sided prescription gives a closed complement with a bounded transition zone. Adding its indicators at separated displacements gives the ray $-a$ in $\mathcal A$ based at the vertex. Use integer $a$ first and pass to real directions via the finite closed rational cones of the fort test and finite polyhedrality of $\mathcal A$.

Hence for any $a\cdot v>0$ the half-plane fills all sites, for otherwise its vacant complement supplies just such a fort. The strip construction of §1 then applies with the whole lattice. At a local minimum of $u-g$, a list of $1+b-\Delta g$ predecessors includes an equal neighbor by integrality. Follow these derivations in reverse, restarting on strict decreases. The errors in the strip time are bounded, so each constant part stays within fixed width of its prescribed backward ray.

For the zero vertex, localize the reductions of $0$ to $g$ far outside a ball in a sufficiently large finite closed-set indicator. The result equals $g$ far away and dominates $g$ by the minimum property. Its strict excess gives a finite closed set for $h+\Delta g$ containing the seed, since $g\le0$. A mark would now give a periodic strip with no finite relative fort. Finite closure of a thick cross-section even with the outside ignored leaves two relative forts containing the two tails. Translate to overlap on a wide full central section and intersect. Each end sees just one fort and the middle is full, giving the forbidden finite fort. Thus if $0$ lies on $\mathcal C$ it is simple, with positively spanning rays by stacking the indicators for the stopped directions of $h+\Delta g$.

A dual line misses a disk and all its translates in $\mathcal U$ when such a disk exists. Otherwise there are two independent segments at zero and it cannot cross either transversely in its relative interior. The projections on a primitive integral normal have length at most one in the latter case. These tests bound the normal, and irrational directions are excluded by density of integer projections (arbitrarily small nonzero projections by pigeonhole). The primal test interchanges open regions, with the stated parallel or empty exception. Incidence and offset tests for each direction are finite. The offsets are closed since a transverse mark persists as a forbidden crossing nearby, and at a limiting dual vertex no ray can point strictly to the side of approximation. Unbounded visible segments yield a limiting ray. Density again forces rationality in the applications, and period translation extends it to a full admissible line, including the one-sided test at simple vertices. For fixed starts off all dual lines this gives the required separate bound on $\mathcal B$ chords.

**Graphs, 480–710.** Affine dependence reduces extremal balanced distributions to two opposite directions or a strict triangle. Positive spanning at unforced vertices follows from the consecutive angles in the relevant sectors. Maximal noncrossing extensions triangulate by visibility in any gap of angle at least $\pi$ and then by taking the vertex farthest from the opposite side in a putatively nonempty consecutive triangle. Bounded visibility allows exhaustion by squares. Minimizing the interpolated integral gives a convex kink on a flippable diagonal, and maximizing it gives a concave one. At a nonflippable diagonal the test is exactly the balanced inequality at the reflex or flat endpoint. The sector or designated pair gives this inequality in each application. Finite local shapes allow strict perturbations. Each last variable avoids boundedly many intervals of total length $O(c\kappa)$ while using at most $\kappa/8$ of height, with $c$ chosen small. The periodic arrangement of lines uses the linear interpolants of integer squares. Two independent positive creases give strictness at the old vertices. Lower the centers, then the side midpoints by a smaller amount to retain strictness and connect each open component by interior mesh paths.

When no step has positive projection, the available balanced steps are a perpendicular pair. Arbitrarily long such chains give a whole line by period translation and passage to a limit. Stuck maximizing and forced moves give the dual condition, minimizing and forced moves the primal one. In the absence of that line, finite shapes and compactness in direction give uniform gain in boundedly many steps with bounded deviations. Squaring distances shows that successive targets on a polygonal curve can be followed with bounded error. Repetition on a sufficiently large circle gives a closed walk of nonzero winding.

**Lemmas 4, 5 and 6, 711–904.** Normalize the two integer intercepts by a common physical period translation with nonzero projection on the slope difference and a constant shift. This leaves finitely many cases. For the left transition at a simple endpoint use a common upper list then localize the reductions to the recurrent tail, never subtracting more than the full reduction. At a parallel mark the successive strip heights from §1 have the required flat tail and increasing affine tail. At an interior cone use the complements of forts covering successive half-planes. A transverse marked endpoint needs only bounded error and domination, obtainable by raising the common-list maximum. Splice these transitions to a raised central lift with the indicated minima. The two adjacent inner affine errors can be aligned within $O(1)$ by period translations. A fixed sufficiently wide joining band lets the junction function be below both prescriptions in the middle and above both at the ends. This checks the uniformity and the exactness needed at descent edges.

In Lemma 5, on a given stencil choose an outgoing edge of large drop from each internal vertex by its balanced mean. The tilt cancels in that mean and all differences vary by bounded amounts on one step. Its cost equals the higher endpoint profile throughout the stencil. Descent ends at the root or a terminal. A path minimizing the maximum cost must have a crossing between these classes. Following descents from each end of a crossing gives a local upper support if the cost is genuine or a diagonal has a fixed maximizing branch. When a diagonal switches branches, the concave kink supplies a much lower common neighbor in an incident triangle. One edge to it crosses at no greater cost, using the extra marked allowance. This proves the stencil inequality for the path value. Its first edge gives nonnegativity. At distance $\ge C'L$ a root edge drops so far that descents cannot return to the root, giving equality with $g_0$. The stopped-normal cap then cuts off the exterior. For Lemma 6 the strict interval $\eta_0<\eta<\eta_1-d^2$ allows the integer paraboloid and the minimum on overlapping stencils. Its Laplacian is $-4$, so the empty-background odometer with Laplacian $\le3-n\mathbf1_0$ inserts the input once its support and neighboring sites fit in the smaller ball. The uniform bound needed here is verified in §A.

**Lemma 7, 905–1224.** Write $F_i=d_i+p_i\cdot z/N$, $g=u(z)/N+c_0$. For each fixed edge the change in $F_i-F_j$ on a physical step is $O(1/N)$. There is no such assumption on $u$. The short chords across angles below $\pi$ and the subdivisions with depression $a\kappa t(1-t)$ give a common lower list on each dual edge, positive pair margins at new vertices, and high connections between two rises $\ge\kappa/8$ at a weak vertex. Choose the finite subdivisions first, then $a$ and the margin fractions, then $\delta/\kappa$ small and $N\kappa$ large. The following checks separate persistence of high labels (a premise) from persistence of weak labels (a conclusion).

* At a minimizing vertex the separating plane exists by the balanced inequalities. The consecutive rays in the selected closed semicircle lead to high neighbors with one label, by incident triangles and the short chords. Adjacent projections select a common ray by positive spanning when the direction changes little. For a vector of size $O(1/N)$ all neighbors rise strongly.
* At a mark, the minimum of the two nearby interpolated slopes has a recurrent approximation with bounded error by Grid, Corollary 7. From two rises at least half their pair margin follow the no-fort path while retaining positive excess for that minimum. Unless the center becomes high both neighbors stay high, and on its first high step both remain high by the bound on the changes of the two differences. Otherwise use the extra marked condition in the collar. At new $\mathcal B$ vertices the strict reverse list reaches high level or the collar in $O(N\delta+1)$ steps. At a simple opposite pair use Lemma 2 instead. There are $O(N\delta+1)$ restarts and the same bound on transverse displacement, which controls both rises even along a long path.
* For two strong rises of a triple separated through a sector larger than $\pi$, the third ray splits the sector into two smaller angles. Follow the strip perpendicular to one ray to decrease the other rise to $\kappa/4$, then interchange them. Before the stopping event the controlled rise changes by $O(\delta+1/N)$ and the last-step overshoot is $O(1/N)$. If no earlier high center or collar has settled agreement, both rises finish in $[\kappa/8,\kappa/3]$. The third is at least $\kappa$ by the mean, giving both shortcuts.
* A full-margin neighbor still has half its margin on the next step. This proves persistence for the newly defined weak labels. Now a common lower list on a dual edge gives a recurrent approximation of the minimum with error $O(1/N)$ in these units. Following a path to the collar from tolerance $\delta/2$ retains tolerance $\delta$, so the labels agree.
* In a $\mathcal U$ fan a block of high neighbors around a large rise connects via a boundary edge or the selected semicircle. Otherwise low bounding rays at angle below $\pi$ contradict sector convexity, at $\pi$ contradict the opposite mean, and above $\pi$ must enclose a selected ray. With two almost equal endpoints the kink gives a higher third vertex and the same test applies twice. This accounts for the last tolerance loss to $\delta/4$.

Angle continuation along edges gives the same implications when the triangles avoid zero, because paths across one triangle are homotopic there. The proof uses only the stated full fans, designated moves and collar conditions.

### 3. Robustness and growth with lines — CORRECT

**Dome bound and Corollary 8, 1226–1327.** Put a periodic rational mesh on a dual line $(\mu,\sigma)$, $\mu>0$, with the common lists of §2. Completing the square in $\sigma$ gives $\min_i F_i=Q/N+O(1)$, $Q=\mu X+qt-t^2/(2N)$. If the infimum of $u-Q$ on $X\le a$ were below that on $a-2\le X\le a$ by too large a multiple of $N$, shift $g$ up or down to touch $\min_i F_i$ from above. The infimum is attained by coercivity. High vertices form two rays separated by the nonempty interval of non-high vertices. A high index cannot cross the center in one physical step because its distance from the center is at least half the minimum spacing. In the collar the gap between rays exceeds four steps even at tolerance one. Lemma 7 would join the two labels at contact. This proves the bound.

At an active site for the quadratic smoothing with curvatures $\xi,1/N$, subtract the translated $Q$ matching the value and tangent derivative. The difference at normal displacement $(p_X-\mu)/\xi$ has lower bound $(p_X-\mu)^2/(2\xi)-2\xi$ on the width-two band. Hence $p_X\le\mu+C(\sqrt{N\xi}+\xi)$, also with reflected lower bound. Two independent normals with $\xi=1/N$ would bound both active derivatives, putting a site active at the origin within a fixed distance. The contact bounds $u$ below relative to that value nearby. Propagating upper bounds one neighbor at a time by $\Delta u\le3$ would bound $-\Delta u(0)$, impossible for large $n$. For one direction the smoothed function has bounded normal Lipschitz constant and inherits a lower bound of order $R^2$ on a smaller core. This gives the lower rectangle of length $cR^2$ and width $cR$ for $u$.

**Accessibility, Lemma 9 and Proposition 10, 1328–1731.** From zero add vertices by the stated rule of positive probability of reaching an earlier vertex, for some minimizing move or every maximizing move, using the forced move where appropriate. Finite stage is equivalent to a bounded-step positive chance of hitting zero inside $I$ under a suitable strategy, by finite branching. Off the union $E$ take the full minimizing fans and one avoiding maximizing move, cutting exiting chords at strip boundaries and adjusting the probabilities by inverse lengths and renormalization. The center and midpoint construction ensures whole open components are included where required. The convex arrangement heights supply the margins after small depressions on new subdivisions. The resulting triangles and edges avoid zero.

In the plane a nonempty complement can wind around zero by §2. In the strip an unbounded complement in both tangent directions can connect the two boundaries at both ends, since an arbitrarily long chain stuck in the normal direction would give an interior dual line. This also gives a winding walk. On a large truncation of size $P$, the maximum $W$ of minimum heights on winding cycles or paths with incompatible terminal arguments satisfies
\[
 -C_0(1+|y|)\le W\le C(P)-c(P)|y|.
\]
The first bound uses the fixed walk and the second the necessary intersection with the opposite ray on a finite graph missing zero. Shift $g$ to dominate $W$ with equality. With $P,N$ fixed and large $n$, weak labels can occur only at large $|y|$ by the same propagation to zero as above. No entirely high conflict exists, so ascent to terminals gives consistent high lifts. They persist by the $O(P/N)$ changes **relative to the initial vertex** and the terminal projection bound $p_i\cdot\widehat y\ge-C_0-1$, which keeps principal arguments away from the cut.

At physical infinity the projections are at least $-o(1)$ on weak vertices, hence principal labels agree on the edges, also along the full segment between the two high neighbors at a mark. For slope truncation, $g\ge|y|$ puts weak vertices in the positive half-plane. Otherwise, near the terminal band in the plane move by strict rises to a large fixed projection, using boundedly many perpendicular pair steps between gains. The outward radial path with bounded detour then stays high and yields principal labels. In a strip with appreciable tangential component the same argument reaches the near end. With nearly normal projection it reaches the favored boundary and follows the line pair to a terminal. At the other boundary a weak interior diagonal has a strongly high opposite endpoint by the normal advantage. Use its principal label and the full fan on that side at a nonterminal boundary point, or the terminal projection bound. This checks the extra edges meeting the cut in Lemma 7. The weak conflict at equality is now impossible. Hence in the plane every vertex must be accessible. In the strip $E$ must be unbounded and every vertex on an included interior primal line is accessible, since one missing vertex there propagates in both directions by its allowed pair.

Conversely take finite derivations of a finite set $K$ of accessible slopes. Assign $1-\rho^{l_i}$ at entry stage $l_i$, zero at the root and one at terminals. A fixed lower bound on nonzero probabilities gives strict decrease for sufficiently small $\rho$. Subtracting $\epsilon|p_i|^2$ and then perturbing gives the concave triangulation including terminal inequalities. All chords needed at the finite set have bounded length. At zero tilt internal descents reach the root since terminals are higher. Positive spanning of the combined fans puts the nonterminals strictly inside the terminal convex hull. On a small ball of radius $2dM$ after scaling by $(1+\eta)M$, terminal values still exceed internal ones, so Lemma 5 gives the minimum of terminal tilts up to bounded error. Uniformly for $p\in\operatorname{conv}K$, after subtraction of $p\cdot x$, this falls from $(1+\eta)M$ by between $b_0|x|$ and $B_0|x|$ up to $O(\epsilon M+1)$. Choose $\eta=b_0d/3$, then $\epsilon$ small. This proves both joining inequalities and the radius $O(M)$ of Lemma 9.

For unbounded $E$ take $K=\{0,p\}$ with $|p|$ as large as needed. The minimum of the two normalized profiles plus $\lfloor M\rfloor$ has Laplacian at zero at most $-|p|+O(1)$, by summing the negative parts of the four slope increments. For $d$ small it is nonnegative on the joining region and Lemma 9 closes it off. This proves sufficiency for every input. Bounded $E$ is detected by eventual constancy of the stages. In a strip reaching a nonzero period translate of zero along the strip implies unboundedness by iteration. If unbounded, robustness and the winding obstruction force such a translate since otherwise the complement extends to both ends. In the plane the four signed generator translates and representatives of all types suffice. Unboundedness there already implies robustness and hence full accessibility. These are terminating complementary tests.

**Rule 2, 1732–2092.** Check first slopes.tex 275–517. In a rational cylinder the existence of a finite fort with a given type is reachability from empty layers back to empty layers, keeping the phase and the last $2\|\nu\|_\infty$ layers. A representative with no such nonempty fort obstructs two-sided linear rise by minimizing the difference over tangential periods and then on the cylinder. Otherwise periodic fort removal either reaches such a representative or repeats up to a strict constant decrease. Localization from the last subtraction backward and clipping by a constant translate give a finite fort covering any prescribed central band. This provides separated unit transitions and permits the two joins with representatives $g$ and $g+t$ for $t=\nu\cdot x$. A lift is available along the primal line by §1. For $p=0$ and both signs stopped the two separated half-spaces allow $g=0$.

With $L=10Dr$ separated transitions at $s_j\ge4r$, the side profiles relative to $g$ are sums of positive parts up to bounded error, since only one transition is active per stencil. At $|t|=r$ and $3r$ the difference from the central $-Dt^2$ profile is respectively $7Dr^2+O(r)$ and $-5Dr^2+O(r)$. This yields the strong central Laplacian, $O(r^2)$ height error and bounded tails. With $g=0$ use stopped indicators to step the tails down to zero. Taking $r\asymp R$ large enough, an accessible shifted slab joins to Lemma 9 with $M\asymp R^2$ and accepts the empty odometer, giving $O(R^4)$ volume. The zero-line stopped case gives $O(R^3)$ by its width and the cap, matching Corollary 8. An unstopped sign propagates from the long segment to area of order $R^4$ by Fronts. If the parallel line through zero fails the primal test, use a point in $\mathcal B$ or a transverse mark to obtain the recurrent comparison $-st-a|X+b't|+O(1)$, $s,a>0$. The minimum on $t\ge0$ occurs within one step of the boundary by recurrence. There the long rectangle and transverse penalty bound it below by $cR^2$. The other sign gives the full lower disk of radius $c'R^2$.

When there is no primal line in $I$, the exponential lower bound needs the stronger assertion excluding even a subsequence with $\log |T_n|=o(R)$. On such a subsequence connectedness and quadratic comparison using $-\Delta u\le n+4$ give $\log(1+\max u)=o(R)$. The smoothed $w$ has the one-sided estimates with slopes $\mu_\pm$ by the dome bound and completing the normal square. A site active at zero has bounded normal coordinate and norm $\ge cR$ by the lazy-walk estimate retaining $P^l u$, which at lower quadratic contact is at least $u-Cl$ there. Choose the sign so its tangent coordinate $a$ is positive. Thus $w(0,0)-w(0,a)\ge a^2/(2N)-C$. For
\[
 L_s(Y)=\min_{v\ge0}(w(Y,v)+sv),\qquad A(s)=w(0,0)-L_s(0)
\]
there is an interval of length comparable to $R$ with $A(s)\ge b_0 R^2\gg Ns^2$. Monotonicity and only $o(R)$ dyadic ranges give a subinterval of length $H\to\infty$ with $M\le A\le2M$. The Lipschitz bound yields $0<v\le7M/H$ for minimizers in the middle third and $|Y|\le r_0M$. The normalized $L_s$ on that scale therefore have the same subsequential limit under bounded changes of $s$.

An interior strict lower quadratic contact of that limit has slope $q\in[\mu_-,\mu_+]$ by the one-sided inequalities. Differentiating a single active quadratic at the nearby minima gives $X_s=Y_s-q_s/\xi$, $t_s=v+Ns=o(M)$ and $U_s=u(X_s,t_s)+st_s\le w(X_s,0)-M/2$. In particular $v\to\infty$ by the penalty at zero. On each fixed translated ball the lower estimate for $u+st$ has slope $q_s\to q$ with quadratic loss $O((X-X_s)^2/M)$. Remove integer tilts and pass to a lattice limit using $\Delta u\le3$ to bound neighbors from above. Bounded variations of $s$ realize all phases along the line, which is thus in $\mathcal A$.

For the larger comparison domain $t\ge0$, $|X-X_s|\le\eta M$, the same lower bound with $o(M)$ loss can be increased by $Dt$ for any fixed $D$, by using $s-D$ and the common limit. For $0\le t<Ns$ use $u+st\ge w(X,0)$. A transverse mark would give a recurrent lower-list or marked comparison with a negative transverse absolute-value term. The $Dt$ gain absorbs its tilt in $t$, the side advantage is $a_1\eta M-O(\eta^2 M)-o(M)$, and the bottom advantage comes from the $M/2$ gap. The minimum would be interior, impossible. If $q=\mu_+$, an inward segment of $\mathcal D$ gives the same contradiction with the one-sided minimum in lines 1970–1992 and the one-sided dome estimate along the remaining bottom ray. The other endpoint follows by reflection. Finite periodic polygonal geometry then gives an open band in $\mathcal U$ inside the endpoint, again a primal line. This proves the contrapositive.

For the upper estimate, concatenate $k$ period translates of a finite accessibility derivation and put $L=k|w|$, now with $w$ the period vector. Discounts at nonterminals are at least $L^4$ for $M=L^4\rho^{-C_0 k}$. These dominate $O(L^3)$ tilt errors on the comparison rectangle. Following a projection-increasing path from a minimizing end of the segment reaches a terminal within bounded distance of it, keeping its untilted height at $M+O(L)$. The lower bound uses proximity of all terminals to the segment. The rounded parabola of lines 2065–2091 lies above the comparison at the rectangle boundary ($L^2/(16D)$ gain on the long sides) and below in a small central disk, with Laplacian at most $-2D+4$. Inserting the empty odometer for $L$ a large multiple of $R$ gives volume $\le\exp(CR)$, as claimed.

**Rule 1 and Lemma 11, 2093–2269.** Balanced walks are martingales with uniformly positive expected squared displacement per move and bounded jumps. The expected time to hit zero or exit the disk is $O(P^2)$, justifying the value equation by finite horizons. The mean terminal position gives the lower value bound $r/(P+C)$. With full support at minimizing vertices off a selected primal line there is no crossing without a visit. The absence of dual lines bounds runs of purely tangential opposite pairs in one direction, giving uniformly positive expected normal variance over blocks of bounded length, charging the stopping block once. For initial normal distance $b$, stop also at normal or tangential displacement cutoff of order $L$. The nonnegative normal martingale has second moment at most $(L+C)b$, giving expected time $O(L(b+1))$ by the block bound. Thus the probability of moving distance $L$ is $O((b+1)/L)$. Summing to the disk scale, following the line to a fixed accessible point by its opposite pairs, and repeating a finite strategy there with uniformly positive success probability give the upper bound $C(r+1)\log(\mathrm e(P+1)/(r+1))/P$.

Full support without the line restriction gives the same block variance in every direction. The radial and tangential Hessian entries of $(P/r)^L$ have ratio $-(L+1)$, so for large fixed $L$ the sampled process is a submartingale on the stated annulus. A bounded block has Taylor error $O(P^{-3})$. Comparison at exit gives $1-V_i\ge a(1-r/P)-O(1/P)$. Hence $P^2V_i-\epsilon |p_i|^2$ has the strict mean decreases, and root neighbors cost $O(P\log P)$. A ray path yields a drop of order $dP^2$ at $|x|\simeq dP$, whereas all paths must meet a terminal giving the inner bound. Small $d$ and a still smaller inner fraction suffice for Lemma 6. Thus $P\asymp R$ gives volume $O(n\log^2 n)$ and, by the core, logarithmic exponent one.

### 4. No lines, the profile and rational tests — CORRECT

**Proposition 12, 2271–2414.** For the periodic finite game, a fixed point of the zero-reward undiscounted operator must be constant. Its maximum set $T$ retains all minimizing moves and one maximizing move, and its minimum set $S$ the converse. For the former, lower all nonmembers by a large fixed amount in the convex triangulation of $\mathcal U$. A flippable $T$ diagonal cannot have a nonmember as a third vertex, by the integral comparison. At a nonflippable one the reflex or forced straight pair gives the same conclusion. Reverse the use of the open regions for $S$. Thus the graphs cannot cross, since an opposite chord entering a triangle all of whose vertices belong to one set would already have passed through another such triangle. But without dual lines $T$ can wind about a point of $S$, and without primal lines $S$ can escape this winding walk. This is impossible for disjoint sets.

The discounted operator has contraction factor $\gamma<1$. On any fixed policy the resolvent $(I-\gamma P)^{-1}r(B)$ is rational in $\gamma$, linear in $B$ and has at most a simple pole at one by the stochastic sum bound. On a recurring optimal policy the leading coefficient is constant by the preceding paragraph. The next coefficient solves the additive equation. Iteration and nonexpansiveness give uniqueness of the scalar $F$. The finitely many candidate linear forms have rational positive semidefinite matrices with uniformly positive trace by the quadratic rewards and lower step length. Comparisons give continuity, monotonicity and strict increase along the identity, so solving finite linear systems on each policy gives the claimed piecewise linear operator. If $F(ww^T)=0$ at $w\ne0$, a minimum of the corrector could only use perpendicular steps and must propagate along a primal line. The opposite sign at a maximum similarly forces a dual line. This proves both strict rank-one signs. Subtracting $F(B)/\lambda$ from the discounted fixed point at $\gamma=1-\lambda$ leaves a bounded corrector by testing the additive solution in the discounted equation, with residual $O(\lambda|B|)$. The contraction bound gives the stated dependence $O(|B-B'|/\lambda+|B'||\lambda-\lambda'|/(\lambda\lambda'))$.

**Proposition 13, 2416–2586, and angular.tex 67–249, Proposition 2.** The regularized operator $M\mapsto F(-M)-\epsilon\operatorname{tr}M$ has the decreasing sign and strictly positive ellipticity constants for fixed $\epsilon>0$. In the paper's reduction an angular viscosity test extends by radial homogeneity. Strict monotonicity determines the angular second derivative, and subtracting a double primitive and testing against perturbed secants makes the equation classical. The compactness bound on normalized roots holds also at $\epsilon=0$ by the strict signs. Applied at the angular maximum and minimum it bounds $1-s$ above and below by positive constants. In the polar equation $v'=sw$ and $|w'|\le C(v+|w|)$ give uniform bounds after normalizing $\min v=1$. At the limit a zero linear piece has positive angular coefficient, since a purely radial positive coefficient would see $(s-1)v<0$. This gives uniqueness and local Lipschitz dependence of $w'$ as claimed.

Here is a separate verification of the existence input attributed there to ASS, using the finite flow already in arithmetic.tex 65–204. It also handles the logarithmic normalization. Thus the judgment on this input does not require assuming a regularity statement from an unavailable external edition. The argument applies to $F$ directly and equally to the regularized increasing operator.

For $d=(\cos\phi,\sin\phi)$ write
\[
 S(d)=\begin{pmatrix}d_1&d_2\\d_2&-d_1\end{pmatrix},\quad
 A=I+S(q),\quad r=q\cdot d,\quad
 H=\frac{S(d)-rI}{\sqrt{1-r^2}} .
\]
Here $q$ is the sector vector for a linear piece normalized to trace two, $|q|\le1$, and $J$ denotes positive right-angle rotation. Identity strictness makes the trace a continuous piecewise linear function of the trace-free part on the zero set. Thus $H$ is continuous periodic, $|r|<1$ by the rank-one signs, $\det H=-1$, and $F(H)=0$. In the unregularized rational game the sectors can be chosen with rational endpoint rays by the finite linear tests. On each sector direct differentiation gives
\[
 p'=-uH^{-1}H'p=u\,AJp/(1-r^2),\qquad 0\le u\le1.
\]
Its return $P(u)$ has determinant one. Indeed the generator is traceless. Since $(AJ)^2=-(1-|q|^2)I$, the transition for $g=\sqrt{1-|q|^2}>0$ is $\cos(u\psi)I+\sin(u\psi)AJ/g$. Here $\psi$ is the argument of $k+\mathrm i g h$, with $k=d_0\cdot d_1-(q\cdot d_0)(q\cdot d_1)$ and $h=\det(d_0,d_1)$ on successive endpoint rays. The linear distortion with metric $I-qq^T$ has angular derivative $g/(1-r^2)$, giving that angle on sectors shorter than $\pi$. For $g=0$ the limiting expression is $I+u(h/k)AJ$, since the perpendicular projections keep their sign and $k>0$.

For each starting direction the lifted angular change over one turn is strictly increasing in $u$. Its derivative is obtained by variation of constants from $\theta'=u f(\phi,\theta)$ with $f=(Je)^TAJe/(1-r^2)\ge0$ and $e$ the unit direction of $p$. The derivative at the end is positive unless all sectors give the same fixed rank-one projection aligned with $p$, impossible since some $d$ would have $r=1$. The endpoint changes are zero and $2\pi$. At $u=1$, $Hp$ is constant and $H^{-1}$ is a positive multiple of $S(d)+rI$, homotopic through invertible matrices to $S(d)$. So both extreme changes over unit initial vectors increase continuously and strictly from zero to $2\pi$. At either crossing of $\pi$, the form $\det(v,P(u)v)$ has a zero and constant weak sign. Its discriminant is $(\operatorname{tr}P(u))^2-4$, hence zero. A negative eigenvalue and determinant one imply trace $-2$ and an antiperiodic solution. Conversely trace $-2$ implies just such an extreme crossing. This produces at least one and at most two parameters.

For $B=JH$ one has $B^2=I$, $B^THB=-H$ and $H^{-1}H'=BB'=-B'B$. Thus $Bp$ solves the equation at $1-u$. At $u=1/2$ the form $p^THp$ is conserved. A solution starting on a null line at this parameter stays null and gains exactly $\pi$ in a turn, since its angle obeys $2\theta=\phi\pm\arccos r$ modulo $2\pi$ with a continuous choice of sign. An antiperiodic solution at any other parameter can never be null. Otherwise start the turn there and use strict monotonicity in $u$ to contradict its gain of $\pi$. Replace it by $Bp$ if necessary to get strictly negative square throughout.

If the crossing is at $1/2$, the two independent null lines return with negative multipliers, so trace $-2$ and determinant one give $P=-I$. The integral $\int(Hp)\cdot dp$ varies continuously over initial unit vectors. On the two null directions bounding a negative arc, $Hp=\pm Jp$ with opposite signs, since these lines are the opposite eigenspaces of $JH$. The integrals are nonzero with opposite signs as the angle is nondecreasing and gains $\pi$. An interior initial direction gives negative square and zero circulation. This supplies precisely the extra condition in the logarithmic case.

Set $\beta=1/u>1$ for the chosen negative solution. Its angular speed is bounded above and away from zero by compactness on the closed sectors, since vanishing would require a rank-one $A$ along $p$ and hence $p^THp=0$. Its antiperiodic extension over two turns meets each ray exactly once. Extend $H$ from this curve homogeneously of degree $-\beta$. Then $V=Hp/(1-\beta)$ has derivative $H$ on the curve by the differential equation and in the radial direction by scaling. The two directions are independent, and the derivatives agree across the joins by continuity. A primitive is $p\cdot V/(2-\beta)$ for $\beta\ne2$. For $\beta=2$ use the zero circulation and integrate first along the curve then radially, dividing by the positive constant $p\cdot V$ to normalize the logarithm. These primitives have positive radial derivative, locally Lipschitz Hessian and, after an additive constant, gauge form $D=L_s(t)$, $s=2-\beta$. This verifies the required existence.

Conversely, for such a profile normalize its Hessian to determinant $-1$ by selecting the radius on each ray. Its radial identity $Hp=(1-\beta)\nabla D$ gives the same differential equation and negative square on the curve. The angle of the trace-free part increases by $4\pi$ in one circuit because $\phi-2\theta$ never vanishes modulo $2\pi$. The derivative is positive almost everywhere by the same angular speed computation, including the sector joins by Lipschitz continuity. The determinant-one return takes the initial vector to its negative after one turn of $d$, since its square returns that vector and the first turn cannot already return it. For $\beta=2$ the circulation on the two congruent halves is zero. This checks the product criterion in both directions.

For $x=-\nabla D(p)$ the angular degree is one and the angular derivative is positive by the determinant identity of lines 2510–2528. The magnitude scales with exponent $s-1<0$, giving bijectivity. Thus $f(x)=D(p)+x\cdot p$ has gradient $p$ and Hessian $-(\nabla^2D)^{-1}$. The cofactor involution gives $G(\nabla^2 f)=0$ and the degree relation $\alpha=s/(1-s)>-1$. For either solution a zero piece must be strictly positive on the gradient. Otherwise its rank-one direction $e$ perpendicular to that gradient would have $e^T\nabla^2 U e=0$. Both $e$ and the radial vector would then be orthogonal to $\nabla^2U e$, forcing them parallel, contrary to the nonzero radial derivative. Compactness gives both strict perturbation signs. The chain rule for $L_a(t)$ gives the signs for $a<s$ and $a>s$. Matching a candidate gauge at a minimum or maximum of its ratio to $t$ excludes the opposite signs by Hessian ordering. This proves uniqueness of $s$. Positive trigonometric polynomials with rational coefficients suffice for the strict tests by convolution with the normalized $(1+\cos\theta)^k$ and approximation through two derivatives. Rational interval certificates for strict inequalities on the circle then give arbitrarily short brackets.

**Rule 3, upper bound, Lemma 14 and lower bound, 2588–2904.** For the upper bound the perturbation of $L_s$ has positive first derivative with respect to $D$ and negative second derivative. The resulting strict margin $c r^{s-2}(r^{-\tau}+(r/P)^\tau)$ absorbs the error $O(r^{s-2-1/2})$ of the corrector with $\lambda=r^{-1/2}$. In fact the Hessian changes by $O(r^{s-3})$ per edge and $\lambda$ by $O(r^{-3/2})$, so both terms of the corrector difference have the required bound. Replace the bounded center by the finite accessibility construction. It only lowers values seen from outside and has its own strict margin after choosing $L$ large. Scaling by $K=A P^{2-s}$ makes the margins sufficient for the upper path comparison. Terminal values equal $H+O(P)$. The path approximating the opposite ray has a drop of order $P^2$ on its inner part and of order $dP^2$ on its outer part at $|x|\simeq dP$. For $s\le0$ this uses the difference $\Phi_P(P)-\Phi_P(t)$, bounded below by $c\max(P^s,t^s)$ for $t\le P/2$ by integration on the two indicated intervals. Terminal values give the lower core bound required for Lemma 6. The support radius is $O(K)$ for $P\asymp R$.

For Lemma 14 reduce $a$ by an integer tilt, put $M'=M-c\theta I$, $B=-(M')^{-1}$. The compact indefinite family gives $F(B)\ge c'\theta$ by the cofactor identity and Lipschitz bound. The additive corrector and perturbations give strict rises and convex kinks of order $\theta$. On the subdivided graph completion of the square gives
\[
 F_i=Q(y)+\tfrac12(p_i-p_*)^TB(p_i-p_*)+O(1),\qquad
 Q=a\cdot y+y^TM'y/2,\qquad p_*=a+M'y .
\]
With $P=C_3L$ large relative to $L$, terminal heights at least $Q-O(1)$ force a signed projection of magnitude at least $cP$ along the positive eigendirection. The best minimum height on a path joining opposite terminal signs is $Q+O(1)$. The upper bound follows by crossing the zero projection relative to $p_*$, the lower by tracking two opposite rays from a nearby vertex. A lower contact lets $g$ dominate this path value with equality somewhere. It also gives $g\ge Q+c\theta |y|^2/2-C$, separating the signs in the outer half of the physical ball. Ascent labels on high vertices are consistent and persist since $O(P/N)$ is small compared with $\theta$ for $L=C_1/\theta$, $N\ge C_2\theta^{-3}$. Near the slope cut a full fan gives a rise of order $P$ from an original vertex, after which no ascending path can change the sign. This supplies agreement on the extra edges meeting terminals. Lemma 7 at a site of equality joins opposite signs, a contradiction. This argument also verifies the fixed-margin use in Linear above.

For the lower bound set $K=R^{2-s}$ so $K^{1+\alpha}=R^{2+\alpha}$. The integral in lines 2818–2847 has increasing positive derivative as a function of $f$, with the stated second derivative. With $N=A^{-1}(r/R)^{2+\alpha}$ it gives $G(N\nabla^2 H)\ge2\theta$ for $\theta=c((R/r)^\mu+(r/K)^\mu)$, retaining a compact indefinite family. The core and exterior cutoff estimates apply to differences, hence do not require an absolute $O(R^2)$ height bound. Choose $A$ small for a global Hessian bound of one. At any negative minimum of $u-H$ in the core, retaining $P^l u\ge u-l$ in the walk comparison gives a contradiction for $l$ a small multiple of $R^2$ and the core radius fraction sufficiently small. In the remaining annulus $3\mu<2+\alpha$ gives $N\ge C_2\theta^{-3}$ by decreasing $A$, and $2\mu<1+\alpha$ gives $r/N=A(K/r)^{1+\alpha}\ge C'\theta^{-2}$ by choosing the positive region $r\le CdK$ small relative to $K$. Thus the error $O(|z|^3/(Nr))$ over $LN$ steps fits the subtraction $\eta\theta I$ from the normalized Hessian. The excluded contact of Lemma 14 results. Positivity on the smaller disk, with the core covered separately, gives the matching lower bound. This proves the no-line case of Theorem 1.

---

## Report of the same referee on `construction.tex`

### A. Two point-source estimates used by the companions — CORRECT

Use $\Delta f=\sum_{y\sim x}(f(y)-f(x))$, so on a killed domain $\Delta=-L$. Write $Q_t=[-t,t]^d\cap\mathbb Z^d$ and $R=n^{1/d}$. Here the distinction between a cube of *signals* and a single-site input of *chips* is essential.

**Inner cube.** In any finite stabilization of a nonnegative stable table,
$\Delta u\le q-1-n\delta_0$. With $P=I+\Delta/(4d)$ this yields
\[
 u(x)\ \ge\ \frac n{4d}\sum_{j=0}^{t-1}P^j(x,0)-t
\]
by iteration and $u\ge0$. The local bound in circuits.tex 200–212 and construction.tex 158–173 can be verified as follows. The step characteristic function in $[-\pi,\pi]^d$ is
$\phi(\theta)=1/2+\sum_k\cos(\theta_k)/(2d)$. It lies in $[0,1]$ and is bounded above by $\exp(-c|\theta|^2)$ using $1-\cos a\ge2a^2/\pi^2$ there. In the coefficient integral for $P^j(x,0)$ put $\theta=z/\sqrt j$. The functions $\phi(z/\sqrt j)^j$, set to zero outside the rescaled cube, converge in integral absolute difference to $\exp(-|z|^2/(4d))$ by the Taylor expansion and the Gaussian bound. The error in their Fourier integrals is uniform in $x/\sqrt j$ since the phase has modulus one. The normalized limiting integral equals $(d/\pi)^{d/2}\exp(-d|x|^2/j)$ by the one-dimensional Gaussian integral in each variable. This gives a lower bound $c_dt^{-d/2}$ for $t/2\le j<t$, $|x|\le\sqrt t$, for sufficiently large $t$. At $t=\lfloor\epsilon R^2\rfloor$, the positive term dominates $t$ for small fixed $\epsilon>0$ since $nt^{-d/2}$ is of order $\epsilon^{-d/2}$. Thus $u\ge cR^2$ on $Q_{cR}$. This verifies the specific lazy local central limit input labelled LL, including absence of a parity restriction.

**Empty background.** The last-firing edge count in the main audit gives finite stabilization and at most $n+1$ visited sites. Here is a direct check of the radius bound used from FLP. On the empty background the odometer $u_0$ is invariant under coordinate signs and permutations by uniqueness. Reflect in a plane $x_i=k$ with $k\ge0$ integral or half-integral, or $x_i-x_j=k$ with $k\ge0$ integral. Write $\sigma$ for the reflection. On the strict far side, replace $u_0$ by $\min(u_0,u_0\circ\sigma)$, leaving the near side unchanged. The result is a nonnegative integer upper comparison. Where unchanged, lowering neighbors cannot increase $\Delta$. Where the reflected value is used, each neighbor is bounded by the corresponding reflected value, since an edge to the other side either meets the mirror or, for a half-integral axial plane, has the reflected site itself as near endpoint. In the latter case the near value is at most the old far value by the choice of minimum. The strict far side excludes the origin, so the reflected bound $\Delta\le q-1$ suffices there. By least action the replacement cannot decrease $u_0$. In particular reflecting a point toward the origin across such a plane cannot decrease its odometer.

If a visited point has maximum absolute coordinate $a$, symmetry and axial reflections put $(a,0,\ldots,0)$ in the visited set. From a current first coordinate $s$ transfer any prescribed $j$th coordinate $b_j$ in $[0,\lfloor a/d\rfloor]$ from that first coordinate to a still-zero one. Reflect in $x_1-x_j=s-b_j$, giving $(s-b_j,b_j)$ in those coordinates, skipping zero transfers. After all transfers the remaining first coordinate is at least $\lfloor a/d\rfloor$. Axial reflection now gives any smaller desired first coordinate. Thus the visited set contains $[0,\lfloor a/d\rfloor]^d\cap\mathbb Z^d$, which has at most $n+1$ sites. Consequently the support and its neighbors lie in $Q_s$ for an integer $s=O(1+R)$. This checks the empty-background estimate used in construction.tex 97–102, with the neighbors included.

**Constant background $q-2$.** For each coordinate take an even, eventually zero integer function $G$ of that coordinate. Its forward differences at $0\le j\le s$ are $-(q-1)(j+1)$, then increase by one per step until zero and stay zero. Normalize the tail to zero. Then $G\ge0$, supported in $[-O(s),O(s)]$, $\Delta G\le-(q-1)$ in $[-s,s]$, and $\Delta G\le1$ elsewhere. Take the pointwise minimum over coordinates. At a site use a minimizing coordinate for the upper Laplacian bound. Adding this minimum to $u_0$ gives a finite nonnegative integer comparison with $\Delta\le1-n\delta_0$, since $\Delta u_0$ vanishes outside $Q_s$. This yields the claimed radius and finite stabilization at height four in dimension three, the FLP input in circuits.tex 218–222. The same construction with the upward steps only at multiples of a fixed $p$ gives $\Delta G\le\mathbf1_{\{p\mid j\}}$ outside the central interval, radius $O_p(s)$ and maximum $O_p(s^2)$.

### B. Explicit fast backgrounds for the brief — CORRECT

This is an independent check of the $k=1$ instance of construction.tex 43–73, 80–154, 156–291. It answers both existence readings in both dimensions. It is not an assumption of harmonic.tex.

In dimension two write the site as $(x,z)$, and in three append $w$. Put $e=0$ on rows $z=0,1,2$ modulo five and $e=-1$ on rows $3,4$. Use
\[
 b_*=\mathbf1_{\{5\mid z\}}+
 2\mathbf1_{\{5\nmid z,\ 4\mid x-e\}},\qquad
 b=b_*+\mathbf1_{\{2\mid w\}},\qquad h=q-1-b ,
\]
omitting the $w$ term in the plane. The heights lie in the required range. The extra term is added to the **deficit** in dimension three. The common period 20 works in both cases. All inputs are at zero.

For $F=-\lfloor(x-e)/4\rfloor$, direct differences give $\Delta F\le b_*$, and a site and its neighbors use at most two consecutive values. Thus $(K+F)_+$ has Laplacian either $\Delta F$ or zero. Reflection $(x,z)\mapsto(-1-x,-z)$ preserves $b_*$. Take the minimum of both long-coordinate bounds and the functions $G$ in §A with $p=5$ in $z$ and $p=2$ in $w$ if present. Choose integer $K=O(s^2)$ large enough that a short-coordinate function attains the minimum throughout $Q_s$. Its Laplacian bound is at most $-(q-1)$ there. Outside, each candidate has bound $b$. Adding $u_0$ gives a stabilizing comparison supported in $|x|\le C s^2$, all other coordinates $\le Cs$ in absolute value. This works for all $n$, enlarging $s$ for bounded inputs.

For the lower comparison use the integer sequence $Q_{p,1}$ with second difference $\mathbf1_{\{t=1\bmod p\}}$ and $Q_{p,1}(0)=Q_{p,1}(1)=0$. Its first differences are $t/p+O(1)$ by summing the periodic sequence in either direction. Set $f=F-Q_{5,1}(z)-Q_{2,1}(w)$ with the usual omission. For $t$ the transverse vector,
\[
 -x/4-C(1+|t|^2)\le f(x,t)\le -x/4+C-c|t|^2 .
\]
Use the first rank $6\lfloor x/4\rfloor+A_{z\bmod5,x\bmod4}$ with rows
$(2,3,6,13)$, $(5,4,5,12)$, $(3,2,3,10)$, $(0,1,4,5)$, $(1,2,5,6)$. Append $w$ lexicographically in dimension three. In the plane the excess of the number of lower-ranked neighbors over $1+b-\Delta f$ has rows
$(0,0,1,0)$, $(0,0,0,0)$, $(0,0,0,0)$, $(0,0,0,0)$, $(1,1,0,1)$. In dimension three each side increases by one, using the two complementary $w$ parities. Direct substitution, including the horizontal wrap by six, verifies the local test. The separate check recomputes the differences and both counts on all 60 residues.

On $x\ge0$ the function $u-f$ tends to infinity. If all its minimizers were interior, pick one of least rank. Every lower-ranked neighbor gives at least one unit of increase by integrality, every other neighbor at least zero. This contradicts $\Delta(u-f)\le b-\Delta f$. On $x=0$, use the inner bound in §A for $|t|\le c'R$ and $u\ge0$ with the negative quadratic bound on $f$ elsewhere. The minimum is at least $c''R^2-C$. Hence $u>0$ on $[0,\epsilon R^2]\times[-\epsilon R,\epsilon R]^{d-1}$ for sufficiently small fixed $\epsilon$ and large $n$. Counting this box and the outer one gives $V(n)=\Theta(n^{1+1/d})$. The quotient by $n$ therefore tends to infinity. These are examples for all large inputs, and also give subsequences. They do not enumerate all exponents.

---

## Report of a separate referee on `quadratic.tex` (GPT-6.3 Astra), 27 December 2026

Verdict: CORRECT

I found no mathematical error in the proof. The background is stable and periodic in every dimension claimed. The upper bound proves finite stabilization for every nonnegative integer input. The lower bound proves an inclusion of **distinct toppled sites**, and the two inclusions give the claimed quadratic growth.

I recomputed all the finite checks independently. Every printed arithmetic table agrees with my calculations.

### 1. Line-by-line report

The equation numbers below follow the order of the numbered displays in the manuscript.

| Lines | Statement or argument | Verdict | Reason |
|---|---|---|---|
| 1–18 | Title, notation and preliminaries | Correct | The notation is consistent with the subsequent argument. |
| 19–27 | Abstract | Correct | The planar dimensions follow from \(R=\sqrt n\). The central region and subsequent propagation have the stated orders of magnitude. |
| 29–43 | Toppling convention and planar background | Correct | All 25 heights belong to \(\{1,2,3\}\). The threshold is four in the plane. |
| 44–50 | Definition of \(b_2,e,b_*\) | Correct | The sequence \(e\) has two constant runs of lengths two and three. At most one adjacent value differs from the central value. Consequently \(b_*\le2\). |
| 51–56 | Equation (1), background in dimension \(d\) | Correct | The maximum gives \(0\le b\le2\). Thus \(2d-3\le h\le2d-1\). Coordinate periods are \(5,5,4,\ldots,4\). The definition also works when \(d=2\). |
| 58–67 | Theorem 1 | Correct | Both inclusions follow from the subsequent arguments. Their lattice volumes have order \(R^{2d}=n^2\). The stabilization assertion holds for every input, including the small inputs excluded from the asymptotic inclusions. |
| 69–75 | Least action, existence and uniqueness | Correct | At the first attempted excess over \(v\), the central count equals \(v\) and every neighboring count is at most its corresponding value of \(v\). The height is therefore at most \(2d-1\). Finite support gives a finite bound on the total number of legal topplings. Mutual comparison gives uniqueness. |
| 76–78 | Minimum principle | Correct | At each site choose a function attaining the minimum there. Replacing its neighboring values by smaller values can only decrease its Laplacian. |
| 80–84 | Empty-background support estimate | Correct | The required estimate is valid in all the stated dimensions. Enlarging the support cube by one includes its neighbors. I give an independent justification below. |
| 85–93 | Reduction to constructing \(v\) | Correct | Inside the cube the two Laplacian bounds add to \(b-n\delta_0\). Outside it, \(\Delta u_0=0\). The resulting function has finite support and the required sign and integrality. |
| 95–106 | Affine-periodic array notation and \(g\) | Correct | The floor terms implement the prescribed changes across period boundaries, including negative coordinates. |
| 107–109 | Spare-row calculation | Correct | All 25 entries agree. The entire row of residue two has height at most two after adding \(\Delta g\). |
| 111–119 | Construction of \(G\) | Correct | Reflection doubles the negative second difference at the center. Everywhere else the prescribed differences give the claimed curvature. The recovery positions remain in residue two after reflection. The support radius is \(O_d(r)\) and the maximum is \(O_d(r^2)\). |
| 121–126 | Definition and Laplacian of \(W\) | Correct | The spare row pays for the positive second differences of \(G\). Inside the cube the cost of \(\Delta\lvert y\rvert\) is at most two, leaving the required deficit of \(2d-1\). |
| 127–131 | Equation (2), bounds on \(W\) | Correct | In fact \(g\ge-x/5\), and \(G+\lvert y\rvert+y/10\ge0\). Thus \(W\ge q/2\) without an additive error. The cube bound follows from the size of \(G\). |
| 133–142 | Definitions of \(D,E,H\) | Correct | These give an integer-valued nonnegative \(H\). The corrections are well defined in the stated coordinates. |
| 143–146 | Equation (3), hinge estimate | Correct | Both the bounded-error estimate and the Laplacian inequality hold. |
| 147–149 | Bounds on \(5D-s\) and exterior stencil checks | Correct | The exact extrema are \(-1\) and \(9\). For \(s\le-11\) every stencil value has \(s'\le-9\), so \(D\le0\) and no correction applies. For \(s\ge3\) every stencil value has \(s'\ge1\), so \(D\ge0\) and no correction applies. |
| 150–159 | Remaining hinge calculations | Correct | All 65 entries agree. The two types of coordinate steps listed in the text exhaust the four planar neighbors. |
| 161–165 | Translation of \(H\) | Correct | The translation is a multiple of five in \(y\) and increases \(q\) by \(13M\). |
| 166–176 | Definition and splice of \(V\) | Correct | The two formulas agree throughout a sufficiently wide neighborhood of the interface. The strict inequality there has a margin of order \(M\). On the cube the \(W\) branch is strictly smaller. Nonnegativity holds on both sides. |
| 178–179 | Positive-part inequality | Correct | For each neighboring increment, taking the positive part of the shifted function gives an increment bounded above by the positive part of the original increment. Summation proves the claim. |
| 180–187 | Functions \(A,B\) and their checks | Correct | Both printed tables agree at every entry. Their positive-increment sums are bounded by \(b_2\). |
| 188–194 | Functions \(F_\pm\) | Correct | The floor can decrease only at the stated residue. Each sign allows one increasing \(z\)-neighbor and at most one additional increasing neighbor for each change in \(e\). Both signs pass all 20 residue checks. |
| 196–200 | Final upper comparison and support | Correct | On the cube the additional functions exceed \(V\) for sufficiently large \(M\). Positivity bounds \(x,y\) from below and \(2x+y\) from above. These imply upper bounds on both planar coordinates. The two signs of \(F\) bound each remaining coordinate. |
| 202–209 | Equation (4), central lower bound | Correct | The estimate follows from the walk argument. The same positive constant can be used for the radius and lower bound by decreasing it. |
| 210–214 | Iteration of the lazy walk kernel | Correct | Rearranging the Laplacian inequality gives \(u\ge Ku+n\delta_0/(4d)-(2d-1)/(4d)\). Iteration and \(K^tu\ge0\) give the displayed weaker bound. |
| 215–218 | Local central limit estimate and choice of time | Correct | The walk is centered, aperiodic and has nonsingular covariance. The uniform lower estimate applies over the stated range. The choice of small fixed \(\varepsilon\) works also in dimension two. |
| 220–226 | Equation (5), rank condition | Correct | The inequality has the correct sign and the necessary extra unit. |
| 227–230 | Minimum argument and translations | Correct | Every strictly lower-ranked neighbor must have integer difference at least one above the minimum. This forces \(\Delta u\ge1+b\), a contradiction. Translating the source does not invalidate the weaker inequality \(\Delta u\le b\). |
| 232–237 | Equation (6), comparison growth | Correct | The functions subsequently constructed have the required two-sided linear and transverse quadratic estimates. |
| 238–246 | Extension into the negative half-space | Correct | Coercivity guarantees a finite nonempty set of minimizers. The boundary estimate uses the disk lower bound inside the disk and nonnegativity outside it. The lower estimate for \(f\) then gives the smaller cylinder. |
| 247–249 | Extension into the positive half-space | Correct | The subtraction of \(ms\) changes neither the Laplacian nor integrality. It reverses the drift when \(m>\lambda\). |
| 251–262 | Iteration through the \(d-1\) coordinates | Correct | The initial ball contains a smaller box. The disk centers can be chosen at period multiples with uniformly bounded coordinate errors. After finitely many reductions of the constants the cylinders cover the required box. |
| 264–268 | Sequences \(Q_{m,i}\) | Correct | The second-difference equation and the two initial values determine the sequence in both directions. Summing the periodic second differences twice gives the stated asymptotic formula. |
| 270–274 | Planar comparison \(f_x\) | Correct | The drift is \(2/5\), with leading transverse term \(-y^2/20\). The table has the stated dimensions. |
| 275–280 | Three-dimensional comparison \(f_z\) | Correct | The drift is \(1/2\), with leading transverse term \(-(x^2+y^2)/10\). |
| 281–301 | Comparison tables and rank tables | Correct | All 150 entries of the rank tables were independently regenerated from the function tables. Every entry agrees. |
| 302–319 | Arithmetic verification of equation (5) | Correct | The boundary floor terms in the pseudocode are correct, including the negative boundary. Direct evaluation of the functions and their full lattice Laplacians also verifies all 150 inequalities. |
| 320–329 | Simultaneous removal procedure and round sizes | Correct | The removal condition is precisely the inequality expressed using the number of previously removed neighbors. All printed round sizes agree. |
| 331–340 | Extension to further coordinates | Correct | The auxiliary ranks supply enough lower neighbors to pay for both \(b_*\) and the additional curvature. Strict comparisons in the first component persist. The maximum in the background formula is bounded by the sum of the available nonnegative contributions. |
| 342–351 | Definition of the final rank \(L\) | Correct | The table defines an integer rank with bounded deviation from \(2y\). |
| 352–355 | Final planar neighbor counts | Correct | Both printed tables agree exactly. The lower-neighbor counts dominate \(1+b_2\) everywhere. |
| 356–358 | Additional ranks and forcing a toppling | Correct | The extra coordinates provide sufficient additional lower neighbors. An untoppled site receiving at least \(1+b\) chips would finish with at least \(2d\) chips, contradicting stability. |
| 360–364 | Length and termination of decreasing paths | Correct | The first rank component is bounded below while \(y\ge0\). Between strict decreases of that component the second component can decrease only a bounded number of times. Every maximal descending path therefore reaches \(y=0\). |
| 365–369 | Propagation from the interior box | Correct | The path-length bound controls every horizontal displacement. The stated margin is sufficient for all large \(R\). Induction over the resulting finite descending dependency sets proves toppling. |
| 371–372 | Inner inclusion and conclusion | Correct | Taking a smaller common constant gives the one-sided box in the theorem. Together with the upper inclusion this gives the claimed cardinality. |
| 374–385 | References | No mathematical issue found | The mathematical facts used from the references are valid. The exact bibliographic numbering was not independently checked against the external publications. |

### 2. Computations

I used independent programs with integer arithmetic. For the affine-periodic functions I evaluated the functions at actual neighboring lattice points, including points outside the fundamental cell. For the comparison functions I constructed the \(Q\) sequences from their recurrence in both directions.

#### 2.1. Background

The recomputed rows of \(b_2\) are

```text
02211 00221 21000 10000 11201
```

The values of \(b_*\), with \(z=0,1,2,3\) varying along each row, are

```text
0002 0002 2000 1000 2000
```

I enumerated complete background period cells in dimensions two through six and checked both signs of every coordinate period.

| Dimension | Cell size | Sites with \(b=2\) | Sites with \(b=1\) | Sites with \(b=0\) |
|---:|---:|---:|---:|---:|
| 2 | 25 | 6 | 8 | 11 |
| 3 | 100 | 38 | 29 | 33 |
| 4 | 400 | 194 | 107 | 99 |
| 5 | 1,600 | 902 | 401 | 297 |
| 6 | 6,400 | 3,986 | 1,523 | 891 |

All heights were nonnegative and strictly below threshold.

For arbitrary dimension the same conclusion follows directly from the two possible values of \(e\) and the maximum defining \(b\).

#### 2.2. Upper-bound tables

The independently computed rows are as follows.

| Quantity | Computed rows |
|---|---|
| \(h_2+\Delta g\) | `30333 32323 22221 33332 32020` |
| \(h_2+\Delta D\) | `22333 13322 32213 33213 30230` |
| \(h_2+P(A)\) | `33323 33113 32333 33333 33332` |
| \(h_2+P(B)\) | `33132 33332 12333 23333 32133` |

Every entry agrees with the manuscript.

I also computed the full array of \(5D-s\).

\[
\begin{pmatrix}
5&2&-1&1&3\\
6&3&0&2&4\\
2&4&6&8&5\\
3&5&7&9&6\\
4&6&3&5&7
\end{pmatrix}.
\]

Its minimum and maximum are exactly the claimed values.

#### 2.3. Hinge calculation

For each \(s\) and \(x=0,\ldots,4\), I set \(y=-s-2x\), evaluated \(H\) directly, and computed its four-neighbor Laplacian.

| \(s\) | Computed \(h_2+\Delta H\) |
|---:|---|
| −10 | `33133` |
| −9 | `32132` |
| −8 | `33133` |
| −7 | `21310` |
| −6 | `32332` |
| −5 | `33221` |
| −4 | `33333` |
| −3 | `31023` |
| −2 | `30320` |
| −1 | `22233` |
| 0 | `33333` |
| 1 | `32312` |
| 2 | `33213` |

All 65 entries agree. None exceeds three.

I additionally checked the range \(-40\le s\le40\), including equivalent representatives obtained by replacing \((x,y)\) with \((x+5,y-10)\) and \((x-5,y+10)\). There were no failures of the Laplacian inequality or the exterior stencil descriptions.

#### 2.4. Reflected sequence \(G\)

I generated \(G\) from the prescribed differences for every pair

\[
2\le d\le7,\qquad 1\le r\le50.
\]

All 300 cases passed the nonnegativity and second-difference checks, including the reflection center and the transitions to the zero tails.

Some independently computed peak values were

| \(d\) | \(r\) | \(G(2)\) |
|---:|---:|---:|
| 2 | 1 | 1,020 |
| 2 | 5 | 4,160 |
| 2 | 50 | 182,585 |
| 7 | 1 | 9,060 |
| 7 | 5 | 36,480 |
| 7 | 50 | 1,601,130 |

The general estimate also follows without computation. The largest absolute forward difference is \((2d+1)(r+3)\). Recovering this difference to zero takes at most \(5(2d+1)(r+3)+5\) further positions. Summing the absolute differences gives the required quadratic bound.

#### 2.5. Additional upper and lower comparison functions

I obtained the following rows, with the additional coordinate varying from residue zero through three.

| Quantity | Computed rows |
|---|---|
| \(P(F_+)\) | `0002 0002 1000 1000 1000` |
| \(P(F_-)\) | `0001 0001 2000 1000 2000` |
| \(b_*\) | `0002 0002 2000 1000 2000` |
| Number of lower \(\tau_y\)-neighbors | `1012 1012 2011 2011 2011` |

Both upper comparison inequalities hold.

For the lower comparison, every one of the 20 entries satisfies

\[
\#\{\text{lower neighbors in the additional coordinate}\}
\ge b_*(y,w)+\mathbf1_{\{w\equiv2\pmod4\}}.
\]

#### 2.6. Rank comparisons

I reconstructed the three required sequences \(Q_{10,0}\), \(Q_{5,0}\) and \(Q_{4,2}\) and checked their defining second differences throughout \([-100,100]\).

I then evaluated the actual lattice functions \(f_x,f_z\) and computed the quantity

\[
S(P)=\Delta f(P)
+\#\{P'\sim P:\operatorname{rank}(P')<\operatorname{rank}(P)\}
-1-b(P).
\]

The comparison requires \(S(P)\ge0\).

| Comparison | Sites | \(S=0\) | \(S=1\) | \(S=2\) | Failures |
|---|---:|---:|---:|---:|---:|
| \(x\) | 50 | 47 | 3 | 0 | 0 |
| \(z\) | 100 | 60 | 30 | 10 | 0 |

The sums of the Laplacians over the two cells were respectively \(-5\) and \(-40\). These also agree with the curvatures contributed by the subtracted \(Q\) terms.

I independently regenerated the ranks by simultaneous removal, without using the printed rank entries to determine the removal order.

The regenerated \(x\) ranks were

```text
2defg bcdgh ad0a9 78c98 6cba9
5656a 4347b d25dc e16ed 10ff2
```

The regenerated \(z\) ranks were

```text
ffede 32a94 ba987 cba98 dcbab
010ef 43ba5 c9876 da987 edc9a
ffede 10342 fcba9 edcba 10fcd
fedcd 21233 eba98 dcba9 0febc
```

There were zero discrepancies among the 150 entries.

The independently computed round sizes were

```text
x   2,2,3,1,2,3,4,2,2,3,4,3,4,6,3,3,2,1

z   5,4,4,5,3,1,1,3,5,9,11,10,10,10,10,9
```

These sum to 50 and 100 respectively and agree entry by entry with the manuscript.

A second implementation using wrapped cell indices and explicit boundary corrections gave the same ranks, round sizes and distributions of \(S\).

I also tested the augmented comparison functions with up to three further coordinates.

| Base comparison | Further coordinates | Sites checked | Minimum \(S\) | Failures |
|---|---:|---:|---:|---:|
| \(x\) | 1 | 200 | 0 | 0 |
| \(x\) | 2 | 800 | 0 | 0 |
| \(x\) | 3 | 3,200 | 0 | 0 |
| \(z\) | 1 | 400 | 0 | 0 |
| \(z\) | 2 | 1,600 | 0 | 0 |
| \(z\) | 3 | 6,400 | 0 | 0 |

#### 2.7. Final wave

Direct evaluation of the rank \(L\) gave the following rows.

| Quantity | Computed rows |
|---|---|
| Strictly lower neighbors | `13322 11432 32111 32221 22312` |
| Required \(1+b_2\) | `13322 11332 32111 21111 22312` |

The inequality is an equality at 20 sites and has excess one at five sites.

The exact range of \(L-2y\) is \([-2,4]\).

I checked the augmented final rank over the complete period cells in dimensions two through five. The respective numbers of sites checked were 25, 100, 400 and 1,600. All passed.

#### 2.8. Direct sandpile simulation

I used an unbounded lattice represented by the sites reached during the computation. There was no artificial sink or finite boundary.

One implementation performed legal batches of topplings using a queue. Another repeatedly updated cumulative toppling counts from incoming chips. I also used a separate stack-based implementation.

For completed runs I checked final stability, conservation of the added mass and the odometer identity. I counted each site with positive odometer exactly once.

Selected results are below.

| \(d\) | \(n\) | Distinct toppled sites | Total topplings | Origin topplings |
|---:|---:|---:|---:|---:|
| 2 | 0 | 0 | 0 | 0 |
| 2 | 1 | 3 | 3 | 1 |
| 2 | 3 | 3 | 3 | 1 |
| 2 | 4 | 55 | 56 | 2 |
| 2 | 5 | 221 | 258 | 3 |
| 2 | 6 | 809 | 1,333 | 6 |
| 2 | 8 | 809 | 1,333 | 6 |
| 2 | 12 | 9,043 | 36,872 | 18 |
| 2 | 16 | 9,043 | 36,873 | 19 |
| 2 | 32 | 27,494 | 183,864 | 40 |
| 3 | 1 | 9 | 9 | 1 |
| 3 | 4 | 9 | 9 | 1 |
| 3 | 5 | 57 | 58 | 2 |
| 3 | 8 | 57 | 58 | 2 |
| 3 | 16 | 249,494 | 585,452 | 12 |
| 3 | 32 | 967,601 | 3,235,704 | 21 |
| 4 | 1 | 27 | 27 | 1 |
| 4 | 5 | 27 | 27 | 1 |
| 4 | 6 | 171 | 172 | 2 |
| 4 | 8 | 171 | 172 | 2 |
| 5 | 1 | 81 | 81 | 1 |
| 5 | 6 | 81 | 81 | 1 |
| 5 | 7 | 513 | 514 | 2 |
| 5 | 8 | 513 | 514 | 2 |

The two principal implementations agreed on the entire odometer for every \(0\le n\le8\) in dimensions two through five. They also agreed for the additional planar inputs 12 and 16.

Two larger batches reached their 100-second limits. I have excluded unfinished cases. No individual computation was allowed to run for two minutes.

The simulations reveal substantial jumps and plateaus in the number of toppled sites. These are compatible with the eventual two-sided bounds. Small simulations alone would give weak evidence for a particular asymptotic exponent.

### 3. Independent checks of the noncomputational arguments

#### 3.1. Empty-background estimate, lines 82–84

I checked the estimate independently because it is essential to the exponent in the upper bound.

Consider the empty-background parallel evolution with cumulative toppling counts \(v_t\), initially zero. Its update is

\[
v_{t+1}(P)=
\left\lfloor
\frac{n\delta_0(P)+\sum_{Q\sim P}v_t(Q)}{2d}
\right\rfloor .
\]

These updates can be realized by legal topplings.

Reflection across any integer coordinate plane separating a point from the origin gives a count at the reflected, nearer point at least as large. The same holds for integer planes of the form \(x_i-x_j=k\), with the origin on the nearer side.

This follows by induction in the displayed update. For these planes, a neighbor of a point strictly on one side can reach the plane in one step, but cannot cross it in one step. The neighboring sums therefore preserve the reflection comparison.

Suppose some toppled point has maximum coordinate magnitude \(m\). By symmetry take the first coordinate to be \(m\). Coordinate reflections give a toppled point

\[
(m,\epsilon_2,\ldots,\epsilon_d),
\qquad \epsilon_i\in\{0,1\}.
\]

They also give such points with first coordinate \(a\) of the same parity as \(m\) throughout \([m/2,m]\).

From each such point, successive diagonal reflections distribute part of the first coordinate among the others. In particular, for every choice

\[
1\le t_i\le \left\lfloor\frac{m}{4d}\right\rfloor,
\qquad 2\le i\le d,
\]

one obtains a toppled point

\[
\left(a-\sum_{i=2}^d(t_i-\epsilon_i),
t_2,\ldots,t_d\right).
\]

At each reflection the remaining first coordinate is sufficiently large. The resulting points are distinct as \(a\) and the \(t_i\) vary. Thus at least \(c_dm^d\) sites have toppled for large \(m\).

On the other hand, the toppled set of any finite legal prefix is connected. Each internal edge contributes at least one retained chip to the endpoint whose last toppling occurred earlier. Consequently the number of internal edges is at most \(n\), and the number of toppled sites is at most \(n+1\).

It follows that \(m=O_d(n^{1/d})\), uniformly over the parallel evolution.

This uniform spatial bound also proves termination on the empty background. Each toppling increases the second moment of the chip configuration by \(2d\), whereas the fixed spatial bound and fixed total mass bound that moment.

This establishes exactly the support estimate needed in the manuscript, including a one-step enlargement for neighboring sites.

#### 3.2. The splice, lines 163–176

The splice needs a neighborhood of agreement because the Laplacian uses neighboring values.

Write \(q=-10M+\delta\), where \(\lvert\delta\rvert\le1\). Then

\[
H_M\le3M+1+O(1),
\]

while

\[
10M+W\ge5M-\frac12-O(1).
\]

The first expression is strictly smaller for sufficiently large \(M\). A lattice step changes \(q\) by at most \(2/5\), so the agreement region is more than sufficient.

On the cube,

\[
H_M\ge 13M-\frac M2-O(1),
\qquad
10M+W\le10M+\frac M2.
\]

The \(W\) branch therefore determines \(V\) there. For the stronger Laplacian estimate, equality at the central site suffices because neighboring values of \(V\) can only be smaller than those of that branch in the relevant neighborhood.

There is no interface gap.

#### 3.3. Local central limit estimate, lines 210–218

The kernel in the manuscript stays put with probability \(1/2\) and moves to each neighbor with probability \(1/(4d)\).

An elementary verification of the required lower bound is available. At every step choose a coordinate uniformly, then make a one-dimensional displacement with probabilities \(1/4,1/2,1/4\) for \(-1,0,1\).

Condition on the numbers of times the respective coordinates were chosen. With probability bounded away from zero, each number lies between fixed positive multiples of \(j\).

Conditional on \(m\) choices of one coordinate, its displacement has distribution

\[
\operatorname{Binomial}(2m,1/2)-m.
\]

The central binomial estimate and the ratio of neighboring binomial coefficients give a lower bound \(c_dm^{-1/2}\) for displacements of magnitude at most a fixed multiple of \(\sqrt m\).

Multiplying the conditional estimates and averaging proves

\[
K^j(P,0)\ge c_dt^{-d/2}
\]

uniformly for the range used in the paper.

Consequently

\[
u(P)\ge c'_dnt^{1-d/2}-t.
\]

With \(t=\lfloor\varepsilon R^2\rfloor\), this is bounded below, for sufficiently large \(R\), by a positive constant times

\[
\big(c''_d\varepsilon^{1-d/2}-\varepsilon\big)R^2.
\]

The coefficient can be made positive in every dimension \(d\ge2\). In dimension two the positive term is independent of \(\varepsilon\). The radius can simultaneously be chosen to be a sufficiently small positive multiple of \(R\).

#### 3.4. Half-space comparison, lines 222–249

The minimum argument requires both discreteness and attainment.

For \(s\le0\), equation (6) implies

\[
u-f\ge-\lambda s-C+c|t|^2.
\]

This tends to infinity along every sequence escaping to infinity in the half-space. Hence the minimum exists and the set of minimizers is finite.

Choose a minimizer of least rank. At an interior minimizer every neighboring increment of \(u-f\) is nonnegative. Every increment toward a strictly lower-ranked neighbor is at least one, by integrality.

Equation (5) would force

\[
\Delta u
=\Delta f+\Delta(u-f)
\ge1+b,
\]

which is impossible. Thus the minimum occurs on the boundary.

Writing \(\beta=\min(a,ca^2)>0\), the resulting estimate on the negative side is

\[
u(s,t)\ge
\beta R^2+\lambda s-C|t|^2-O(1).
\]

Choosing \(a'>0\) sufficiently small makes this at least \(a'R^2\) throughout the required half-cylinder. The positive side follows with drift \(m-\lambda\).

There is no circular dependence on the eventual size of the toppled region.

#### 3.5. Higher-dimensional comparison, lines 331–340

Let \(b_{\mathrm{base}}\) be the deficit in the two- or three-dimensional comparison. Each further coordinate contributes a curvature cost

\[
J_w=\mathbf1_{\{w\equiv2\pmod4\}}.
\]

The number of additional lower-ranked neighbors is at least

\[
\sum_w(b_*(y,w)+J_w).
\]

The full deficit satisfies

\[
b\le b_{\mathrm{base}}+\sum_w b_*(y,w).
\]

Combining these inequalities with the base comparison proves equation (5) after subtracting the additional \(Q\) terms.

A change in \(y\) can change several second rank components simultaneously. This causes no problem because all the lower neighbors used in the base comparison have a strictly lower first rank component. Lexicographic order preserves every one of them.

#### 3.6. The last wave and distinct-site counting, lines 345–372

The computed planar rank bounds give

\[
2y-2\le L(x,y)\le2y+4.
\]

Put \(B=3(d-2)\) and let \(T\) denote the second rank component. The single integer

\[
(B+1)L+T
\]

strictly decreases along every descending path.

As long as \(y\ge0\), this integer is bounded below by \(-2(B+1)\). A path starting at height \(y\) therefore has length at most

\[
(B+1)(2y+6)+B
\]

before reaching the stopping plane.

This provides an explicit version of the asserted \(C_d(y+1)\) bound. It also handles paths that wander horizontally or temporarily increase their \(y\)-coordinate.

For each interior starting point in the claimed region, every descending path terminates at an already toppled point of the central box. The finite dependency set can then be treated in increasing rank order.

At a site that has never toppled, incoming chips cannot have been lost. If at least \(1+b(P)\) neighbors have toppled, its final height would be at least

\[
2d-1-b(P)+1+b(P)=2d,
\]

contradicting stability.

Thus each forced site belongs to \(\{P:u(P)>0\}\). This establishes the lower bound on distinct sites directly.

Finally, the inner box contains

\[
(2\lfloor cR^2\rfloor+1)^{d-1}
(\lfloor cR^2\rfloor+1)
\]

distinct lattice sites. The outer box contains

\[
(2\lfloor CR^2\rfloor+1)^d.
\]

Both quantities have order \(R^{2d}=n^2\).

### 4. Required repairs

None.

The following minor clarifications would improve readability, but none is needed to validate the theorem.

- State explicitly in Theorem 1 that \(d\ge2\) is fixed, \(n\) is a nonnegative integer, and the constants may depend on \(d\).
- At lines 174–176, mention that one lattice step changes \(q\) by at most \(2/5\).
- At lines 360–364, include the single integer rank used above to make the descending-path estimate immediate.

### 5. Remaining doubts

I could not independently verify the exact theorem and lemma numbering in the two external references under the restriction against consulting outside material. I verified the mathematical facts needed from them independently.

The two unfinished simulation batches leave some larger numerical cases untested. Every finite arithmetic check used by the proof was completed.

I have no remaining substantive mathematical objection to Theorem 1.

---

## Report of a separate referee on `exponential.tex` (GPT-6.3 Astra), 27 December 2026

Verdict: CORRECT

The two backgrounds have the claimed properties. The proof establishes finite stabilization for every input and the stated exponential bounds on the number of **distinct sites that topple**. All the finite certificates passed independent exact arithmetic checks.

I found no mathematical gap requiring a repair of the main paper. There are two minor points of wording in the companion paper, discussed below.

### 1. Line-by-line review of the main paper

Line numbers refer to the submitted source. Equation numbers are those produced by the manuscript.

| Lines | Statement or argument | Verdict | Reason |
|---|---|---|---|
| 1–29 | Title and abstract | Correct | The claimed growth rate and the description of the two arguments agree with the theorem and its proof. |
| 31–43 | Definition of \(h_2,b_2\) | Correct | The heights belong to \(\{1,2,3\}\). The background is stable and periodic with period four in both coordinates. |
| 44–51 | Definition of \(e,b_3,h_3\) and toppling rule | Correct | The maximum gives \(0\le b_3\le2\), hence \(3\le h_3\le5\). The background is stable and periodic with period four in all coordinates. |
| 53–62 | **Theorem 1** | Correct | Both bounds follow from the arguments below. Since \(\log |T_n|\ge c n^{1/d}\), the logarithmic growth exponent is infinite. |
| 64–68 | Laplacian inequality for the comparison function | Correct | The deficit \(b_d-(2d-1)\) on the input cube is precisely sufficient to insert the empty-background odometer. |
| 68–72 | Empty-background radius and addition of odometers | Correct | The required empty-background radius is \(O(n^{1/d})\). I give an independent justification below. Including the neighbors ensures that the inserted odometer has zero Laplacian outside the cube. |
| 72–78 | First-excess argument and stabilization | Correct | At a first excessive toppling the actual height would be at most \(h_d+\Delta f+n\delta_0\le 2d-1\). The finite sum of the comparison function bounds the length of every legal toppling sequence. |
| 80–105 | Seven integer functions | Correct | All seven tables have the indicated affine slopes and periodic errors. Direct evaluation verifies their Laplacian inequalities. |
| 106–108 | Translation of the tables | Correct | Adding \(jy\) changes the slope label by \((0,4j)\) and leaves the Laplacian unchanged. |
| 110–127 | **Equation (1)** and eight edge certificates | Correct | All 128 individual inequalities hold. The eight slack sums are exactly \(7,5,7,5,7,7,5,5\). |
| 128–137 | Increment formula and maximum of two functions | Correct | The formula handles negative steps across a period boundary. At every neighbor the maximum increases by at most the larger of the two increments. Arbitrary integer intercepts are allowed. |
| 139–148 | Construction of the path and terminals | Correct | Every edge is an instance of a certified edge. Both extra end neighbors are covered by the same translation rule. A terminal shared by two vertices causes no ambiguity. |
| 150–155 | Balanced distributions | Correct | The weighted displacement is zero for every residue. The predecessor has probability \(1/3\) or \(1/2\). |
| 155–162 | Convex hull of terminals | Correct | Equality at a maximum propagates to the predecessor. At the root the three displacement vectors positively span the plane. The endpoint triangles give the required rectangle. One can take \(c_0=1/8\). |
| 164–169 | Intercepts and their strict mean inequality | Correct | All intercepts are integers. Writing \(q_i=M8^{-i}\), the mean neighboring discount is at least \(8q_i/3\). The resulting advantage is at least \(5q_i/3\ge5L^4/3\). |
| 170–175 | Definition and nonnegativity of \(V\) | Correct | A simple minimizing path exists in the finite graph. Every admissible path contains the root, whose function is zero. |
| 177–182 | Selection of descending edges | Correct | The periodic errors are uniformly bounded independently of the translated slope. The mean advantage dominates these errors. The difference of the increments across each certified edge has absolute value at most one. Thus the chosen edge descends throughout the stencil. |
| 183–189 | Comparison at a crossing edge | Correct | Strict descent prevents cycles. A minimizing path crosses from the root class to the terminal class. Following the two descent chains produces a competing path whose maximum is the maximum of the two crossing functions throughout the stencil. Equality holds at the central site. Equation (1) applies with the correct inequality direction. |
| 189–191 | Vanishing of \(V\) outside a large ball | Correct | Positive spanning gives a root neighbor whose linear part is at most \(-c|X|\). Its intercept is at most \(M\), with uniformly bounded periodic error. When negative, its descent cannot reach the root. |
| 193–197 | Reduction to the terminal minimum | Correct | On any fixed \(C_1L^2\) ball the affine contributions are \(O_{C_1}(L^3)\), while all path discounts are at least \(L^4\). Every terminal is accessible through the path. |
| 198–199 | **Equation (2)** | Correct | The absolute horizontal slopes are at most \(1/2\), the vertical slopes have magnitude at most \(L+1\), and the periodic errors are uniformly bounded. |
| 200–202 | **Equation (3)** | Correct | Minimizing a linear functional over the contained rectangle gives \(-c_0|x|+\min(0,Ly)\). The bounded periodic errors give the additive constant. |
| 204–211 | Definition of \(H\) and parameter choices | Correct | Even \(L\) ensures integrality. Its Laplacian is exactly \(-2D=-8\). The permitted interval for \(\epsilon\) is nonempty. |
| 212–219 | Positivity and comparison near the boundary | Correct | Exponential \(M\) dominates the quadratic terms. At the horizontal sides the coefficient is \(a/2-Da^2=1/64\). At the vertical sides the \(c_0|x|\) term dominates for sufficiently large \(B\). The strict margins survive a two-step change. |
| 219–224 | Central comparison and gluing | Correct | Taking \(L/r\) sufficiently large makes the negative quadratic-order constant dominate the terms of order \(Lr+r\). The minimum agrees with \(V\) near the boundary and with \(H\) on a neighborhood of the input square. Minima preserve the Laplacian upper inequality. |
| 226–231 | Constant extension and two vertical caps | Correct | Constant extension preserves the two-dimensional Laplacian, and \(b_3\ge b_2\). Both caps are nonnegative integer functions. |
| 232–236 | Cap inequalities | Correct | For either sign, a positive increment requires \([z]=[e(y)]\). There is at most one positive vertical increment and one positive \(y\)-increment. Each costs one. Truncating at zero preserves these bounds. |
| 235–239 | Compact support, upper bound and small inputs | Correct | Both caps exceed the central comparison function near the input. Together they cut off both vertical tails. The support has at most \(O(M^d)\) sites, and \(\log M=4L\log 8+4\log L=O(n^{1/d})\). A fixed lower cutoff on the radius covers every small input. |
| 241–252 | Reduction to the companion theorems | Correct | Robustness has already been proved. The independent coordinate gaps force \(\dim V\ge d-1\), while companion Theorem 1 gives \(\dim V<d\). Therefore \(V^\perp\) is precisely the \(y\)-axis. Companion Theorem 6 then applies once every parallel line is excluded. |
| 254–266 | **Equation (4)** and consequences of the slices | Correct | The first slice excludes the horizontal coordinate \(5/8\). The other two slices have disjoint allowable horizontal coordinates modulo one, which excludes every vertical line, including shifted lines. |
| 268–275 | Finite slope test | Correct | This is the ceiling criterion in the companion paper with period four and the same Laplacian convention. |
| 275–282 | Difference constraints and simple cycles | Correct | For fixed integer edge bounds, feasibility is equivalent to the absence of a negative directed cycle. Simple cycles suffice. There are sixteen types and each edge is a signed unit step. |
| 282–288 | Rational endpoint set | Correct | A tight cycle gives \(4js+4kt\in\mathbb Z\), where \(|j|+|k|\le4\). Fixing one of the specified coordinates gives the stated denominator bound for the other. Singleton components are included. |
| 290–294 | Number of endpoints and inference from testing them | Correct | The set \(D\) has 49 distinct members, all representable with denominator 96. The accepted endpoints agree with the stated table. A component joining the two allowable pieces in the middle slice would contain the rejected point \(1/8\). |
| 295–314 | Integer feasibility algorithm | Correct | The ceiling formula is exact for either sign. The order of updates and the rejection test are valid. An independent implementation gave the same answers. |
| 315–321 | Termination of the algorithm | Correct | Shortest paths give feasible normalized offsets on the stated grid. Iterates cannot exceed such offsets. In an infinite run, an unbounded coordinate forces all its neighbors to grow without bound, and connectivity forces rejection. |
| 323–330 | Definition and second difference of \(Q\) | Correct | Its first forward difference is \(\lfloor x/4\rfloor\) for every integer \(x\), including negative integers. The claimed second difference and quadratic asymptotic follow. |
| 331–337 | Definition of the projection and tie breaking | Correct | The quadratic penalty ensures attainment of the minimum on each vertical line. The two rank tables have the required local comparisons. |
| 338–343 | Laplacian inequality after projection | Correct | Integrality forces a unit increase toward every lower-ranked neighbor of a selected minimizer. Subtracting the second difference of \(Q\) leaves the required vertical contribution. Horizontal comparison at the same height gives \(\Delta v\le b_2\). |
| 343–345 | Projection of affine minorants | Correct | The infimum of the vertical affine term plus \(Q(z-2)\) is a finite constant independent of \(x,y\). The horizontal slope is preserved. |
| 347–361 | Three-dimensional exclusion function and rank tables | Correct | The four layers specify an integer function with the required vertical slope and negative transverse quadratic terms. The table orientation agrees with the earlier convention. |
| 362–371 | Reverse Laplacian certificate | Correct | All 64 inequalities hold. The minimum slack is zero and the sum is 25. |
| 373–378 | Global minimum and contradiction | Correct | A minorant with third coordinate \(1/2\) cancels the linear vertical term in \(f\). The transverse quadratics bound \(u-f\) below. An integer-valued function bounded below attains its minimum. Choosing the least rank among minimizers gives the strict contradiction. |
| 380–389 | References | Sufficient | The companion statements used here have been checked directly. The external mathematical estimates can be justified independently, as explained below. |

### 2. Review of the companion paper

I read the companion paper in full. The main proof relies on the ceiling criterion, the assertion \(k<d\) in Theorem 1, the contact estimates underlying that assertion, and Theorem 6. The other results concerning lifts, stopped normals, slabs, and iteration are independent of the main proof.

| Lines | Statement or argument | Verdict | Reason |
|---|---|---|---|
| 26–52 | Setting, definitions and closure properties | Correct | The slope set is defined by affine minorants. Finite minima preserve the upper Laplacian inequality by choosing an attaining function at the central site. Period translations and integer affine additions have the asserted properties. |
| 53–67 | Gap directions, lifts and stopped normals | Correct | The gap definition is invariant under multiplying the direction by a nonzero integer. The definition of robustness matches that required in the main paper. |
| 69–81 | **Theorem 1**, polyhedral assertion, part 1 and **equation (1)** | Correct | The polyhedral claim follows from the finite ceiling criterion. The contact argument establishes \(k<d\). The odometer and Lipschitz estimates give the displayed box and its volume. |
| 82–98 | Theorem 1, part 2 and contextual remarks | Not invoked | The main paper constructs its own upper comparison. It does not require the stopped-normal or lift hypotheses. |
| 100–116 | **Equation (2)**, ceiling criterion in both directions | Correct | Approaching the infimum on a type gives simultaneous lower bounds on integer edge increments. Each eventually reaches the corresponding ceiling. Conversely, the floor construction bounds every increment by that ceiling. Rational slopes permit a larger period. |
| 118–128 | Finiteness of the lists of edge bounds | Correct | Normalize the minimum offset to zero. At a minimum each outgoing increment is bounded below. Its sum bound then bounds each increment above. Propagation over the finite connected cell bounds every normalized offset and every ceiling. |
| 130–147 | Computation of \(V\) | Correct with wording qualification | The length-less-than-one test is necessary for primitive gap directions. Those suffice to compute the span. Retaining a nonprimitive vector whose projected intervals miss a point modulo one is also sound. See the qualification below. |
| 149–158 | Stopping test | Not invoked | This criterion does not enter either exponential estimate. |
| 160–186 | **Equation (3)**, reverse ceiling criterion | Correct | Lower semicontinuity and bounded normalized offsets justify the relaxed infeasibility claim. The monotone updates eventually raise every type. The minimum of the difference of two putative witnesses rules out simultaneous primal and reverse certificates. I also checked reverse certificates independently. |
| 188–198 | Quadratic envelope and **equation (4)** | Correct | Nonnegativity and the quadratic penalty give an attained minimum. Comparing the minimizing site to its translate gives the displayed contact inequality with the correct sign. |
| 199–209 | Uniform approach of contact slopes to \(\mathcal A\) | Correct | Subtracting integer linear functions normalizes the slopes. Fixing the residue type and subtracting the central value permits a diagonal integer limit. Lower bounds come from contact, and upper bounds propagate from the Laplacian inequality. The limit provides the forbidden affine minorant. |
| 211–228 | Compact convex obstruction | Correct | The finite net and radial penalty give coercivity. The gradient lies within \(2\eta\) of the convex set, with Hessian \(O(1/M)\). The contact compactness argument only needs the contact inequality. This block is unnecessary for Theorem 6. |
| 230–235 | Choice of gap intervals and \(\delta\) | Correct | Integer periodicity and the finite polyhedral decomposition make the primitive projections closed and periodic. Missing closed intervals can be selected on both sides of zero. There are only finitely many basis directions. |
| 236–246 | Uniform Lipschitz bound along \(V\) | Correct | Along a line the envelope is locally the minimum of finitely many parabolas of equal curvature. Derivative jumps are downward. Since the derivatives begin and end near zero, an excursion across either forbidden interval would require an upward crossing. The argument includes ties. |
| 248–252 | Exclusion of \(V=\mathbb R^d\) | Correct | Bounded contact slopes force a minimizer at zero to have bounded displacement for fixed \(\delta\). The contact lower bounds and propagated upper bounds then bound the Laplacian at zero from below, independently of the input. This contradicts arbitrarily large sources. |
| 254–264 | Odometer inequality and lazy walk lower bound | Correct | The transition operator is stochastic. Iteration gives the stated lower bound. The last half of the sum contributes at least \(c_dt^{1-d/2}\) uniformly on the indicated ball. An independent justification appears below. |
| 265–269 | Central lower bound and propagation | Correct | A minimizer inside the larger ball pays the odometer lower bound. A minimizer outside pays a quadratic penalty of order \(R^2\). The directional Lipschitz estimate extends this lower bound to the required box. All widths diverge, so the lattice count is valid. |
| 271–273 | Two-dimensional observation | Not invoked | This uses a separate result on first topplings and is unnecessary here. |
| 275–380 | Lift test and **Lemma 2** | Not invoked | No lift criterion enters the main theorem or the proof of companion Theorem 6. |
| 382–409 | **Proposition 3** and joining lifts | Not invoked | The main paper verifies its own pairwise integer inequalities directly. |
| 411–486 | Slab construction and **equations (5)–(6)** | Not invoked | The exponential upper bound uses a different construction. |
| 488–522 | Completion of Theorem 1, part 2 | Not invoked | The only required part of Theorem 1 has already been proved by line 269. |
| 524–584 | **Corollary 4** and shifted slopes | Not invoked | No hypothesis or conclusion from this corollary is used. |
| 587–645 | **Equation (7)** and **Proposition 5** | Not invoked | Theorem 6 does not depend on the iterative lower-dimensional obstruction. |
| 647–658 | **Theorem 6** | Correct | The proof establishes the contrapositive for every sequence with subexponential logarithmic growth on the \(R\) scale. This is equivalent to the claimed eventual lower bound. |
| 660–667 | From few toppled sites to a small odometer | Correct | Each first toppling away from the origin requires an earlier neighboring toppling. Hence the distinct toppled set is connected and its radius is at most its cardinality. The quadratic comparison bounds \(\max u\) by \((n+2d)(|T_n|+2)^2\). |
| 669–680 | Distance of every contact minimizer from zero | Correct | The terminal walk expectation must be retained. The contact inequality bounds it below by \(u(z)-\delta t/2\). If \(|z|\le\sqrt t\), the source contribution exceeds the allowed error for sufficiently small fixed \(\varepsilon\). |
| 682–686 | Choosing the longitudinal direction | Correct | The transverse contact slope is bounded. Since \(\delta\) is fixed, so is the transverse displacement. The total displacement is at least \(c_\delta R\), giving the longitudinal bound after choosing a sign and subsequence. |
| 687–690 | Drop of the envelope | Correct | The defining contact identity gives \(w(0)=u(z)+\delta|z|^2/2\). The inequality \(w(z)\le u(z)\) and the transverse Lipschitz estimate yield the displayed bound. |
| 691–700 | Definition and size of \(L_s,A(s)\) | Correct | The minimum exists since \(s>0\). The common Lipschitz bound is preserved by the longitudinal infimum. Evaluating at \(t=a\) and taking \(\alpha\) sufficiently small gives the uniform lower bound of order \(R^2\). |
| 701–704 | Long dyadic interval | Correct | Monotonicity makes each dyadic range an interval. There are \(o(R)\) ranges on an interval of length \(\alpha R\). Hence one has length tending to infinity. The endpoint comparison follows by continuity or by taking a slightly shorter closed interval. |
| 706–713 | Interior minimization and bound on \(t\) | Correct | The first estimate leaves a margin \(3M/4\). The second gives \(t\le (27/4)M/H<7M/H\). In particular the minimizing longitudinal variable is strictly positive. |
| 713–721 | Compactness of the rescaled envelopes | Correct | The centered functions at the middle slope vanish at zero and have a common Lipschitz bound. The estimate \(7|s-s'|/H\) gives convergence to the same limit uniformly over every fixed bounded slope window. |
| 723–727 | Strict interior quadratic contact | Correct | A sufficiently large positive quadratic added to the limiting function puts its minimum in the interior. Adding the squared distance to a chosen minimizer gives uniqueness. Uniform convergence forces all perturbed minimizers to approach it. |
| 728–740 | Differentiation at an active branch | Correct | The selected quadratic branch dominates the minimized expression and agrees with it at the minimizing pair. It therefore has a local minimum there. Differentiating in the two orthogonal components gives exactly the displayed contact slope. |
| 742–747 | Obtaining a full line modulo periods | Correct | Rationality of \(V^\perp\) gives a period \(P_0e\in\mathbb Z^d\). A fixed window of that length eventually fits in the middle third. Uniform convergence covers all points in the window, and integer translations cover the entire line. |
| 748–752 | Successive limits and closedness | Correct | First fixing \(\delta\) and taking the input subsequence is essential and is done correctly. Reducing the resulting basepoints modulo the integer lattice gives compactness as \(\delta\downarrow0\). Closedness then gives one complete limiting line. |
| 754–765 | References | Sufficient | The only external probabilistic estimate needed in the lower-bound proof is independently justified below. |

### 3. Independent checks of the external estimates

The two manuscripts cite external sources for estimates that matter to the proof. I did not consult those sources. I checked the mathematical claims independently.

#### Empty-background stabilization and radius

Let \(u_0\) be the empty-background odometer and let \(A\) be the set of sites toppled in a finite legal prefix.

The set \(A\) is connected and contains the origin whenever it is nonempty. For each internal edge of \(A\), consider the later of the last two endpoint topplings in that prefix. It sends a chip to the endpoint whose last toppling was earlier. That chip remains there at the end of the prefix.

Consequently the number of internal edges is at most \(n\). Connectivity gives
\[
|A|-1\le n.
\]
Every legal prefix is therefore confined to a fixed finite ball. Each legal toppling increases the second moment of the chips by \(2d\), and the second moment is bounded on this ball and its neighbors. This proves finite stabilization.

For the sharper radius estimate, use reflection across the integer lattice hyperplanes
\[
x_i=k,\qquad x_i-x_j=k,\qquad k\ge0.
\]
The odometer on the side farther from the origin is bounded above by its reflection. Indeed, replace it on that side by the minimum of itself and its reflection. The resulting function is still a nonnegative stabilizing comparison. The reflecting hyperplane consists of lattice sites, and no nearest-neighbor edge jumps across it. Least action proves the comparison.

By signed coordinate symmetry, suppose a toppled site has nonnegative coordinates and first coordinate \(r=\|x\|_\infty\). Put \(m=\lfloor r/(2d)\rfloor\). Whenever another coordinate is smaller than \(m\), a reflection of the second kind transfers enough from the first coordinate to raise that coordinate to \(m\). Throughout these transfers the first coordinate remains at least \(r-(d-1)m\).

This produces a toppled point with every coordinate at least \(m\). Coordinate reflections then produce a rectangular set of at least \(c_dr^d\) toppled sites, allowing for parity. Thus
\[
c_dr^d\le n+1.
\]

This proves the required \(O(n^{1/d})\) radius estimate. Including nearest neighbors only increases the radius by a constant.

#### Lazy random-walk estimate

The operator \(P=I+\Delta/(4d)\) corresponds to remaining in place with probability \(1/2\) and moving to each neighbor with probability \(1/(4d)\).

One can realize a step by choosing a coordinate uniformly and making a one-dimensional lazy step in that coordinate. Conditional on \(m_i\) selections of coordinate \(i\), its displacement has the distribution
\[
\operatorname{Binomial}(2m_i,1/2)-m_i.
\]

With probability bounded away from zero, all \(m_i\) are comparable to the total number \(j\) of steps. Conditional on such counts, the central binomial estimate and the ratios of neighboring binomial probabilities give a lower bound \(c_dj^{-1/2}\) in each coordinate for displacements of order \(\sqrt j\).

It follows that
\[
P^j(x,0)\ge c_dj^{-d/2}
\]
uniformly for \(t/2\le j<t\) and \(|x|\le\sqrt t\), for large \(t\). Summing gives the estimate used in both companion arguments.

For \(t=\lfloor\varepsilon R^2\rfloor\), the ratio of the source contribution to \(t\) is bounded below by a constant times \(\varepsilon^{-d/2}\). This can be made arbitrarily large by choosing a sufficiently small fixed \(\varepsilon\). The argument works in both dimensions, including \(d=2\).

### 4. Independent computations

I wrote independent programs using integers and exact rational numbers. No floating-point feasibility decisions were used. Each computation finished within two minutes and used a single CPU thread.

#### 4.1. Backgrounds

I enumerated every residue type and every translation modulo four, testing for invariance.

| Dimension | Height multiplicities in one cell | Periods modulo four |
|---|---|---|
| 2 | \(1:5,\ 2:3,\ 3:8\) | \((0,0)\) only |
| 3 | \(3:31,\ 4:9,\ 5:24\) | \((0,0,0)\) only |

Thus the full period lattice in each example is exactly \(4\mathbb Z^d\). Both backgrounds are stable.

#### 4.2. The seven functions

I evaluated the functions directly at lattice sites and their actual nearest neighbors, including negative coordinates. I computed \(b_2-\Delta g\) separately for each function.

Each group of four digits below is one row, with increasing \(x\) within the row.

| Label | Sixteen Laplacian slacks | Minimum | Sum |
|---|---|---:|---:|
| \((0,0)\) | `0002 1001 2020 0212` | 0 | 13 |
| \((0,1)\) | `0113 1001 1020 3000` | 0 | 13 |
| \((1,2)\) | `2001 0212 0120 1100` | 0 | 13 |
| \((1,3)\) | `1001 3000 0231 1100` | 0 | 13 |
| \((-1,0)\) | `0010 0003 1022 0220` | 0 | 13 |
| \((-1,1)\) | `0120 0003 0021 2002` | 0 | 13 |
| \((2,3)\) | `0101 2210 0002 0310` | 0 | 13 |
| \((0,4)\) | `0002 1001 2020 0212` | 0 | 13 |

The minimum and maximum of \(4g(x,y)-ax-by\) among the seven original tables and their residue types are \(-5\) and \(7\). This also verifies a uniform periodic-error bound for every translated table.

#### 4.3. The eight common-increment inequalities

For each edge I computed
\[
b_2(X)-\sum_{Y\sim X}
\max\bigl(g_i(Y)-g_i(X),g_j(Y)-g_j(X)\bigr).
\]

| First label | Second label | Sixteen slacks | Sum |
|---|---|---|---:|
| \((0,0)\) | \((0,1)\) | `0002 1001 1020 0000` | 7 |
| \((0,1)\) | \((1,2)\) | `0001 0001 0020 1000` | 5 |
| \((1,2)\) | \((1,3)\) | `1001 0000 0120 1100` | 7 |
| \((1,3)\) | \((0,4)\) | `0001 1000 0020 0100` | 5 |
| \((0,0)\) | \((-1,0)\) | `0000 0001 1020 0210` | 7 |
| \((0,1)\) | \((-1,1)\) | `0110 0001 0020 2000` | 7 |
| \((1,2)\) | \((2,3)\) | `0001 0210 0000 0100` | 5 |
| \((1,3)\) | \((2,3)\) | `0001 2000 0001 0100` | 5 |

All 128 slacks are nonnegative. For every edge the largest absolute difference between the two functions' corresponding one-step increments is exactly one.

#### 4.4. Balanced path distributions

I independently formed the displacement vectors at each residue and took their exact weighted averages.

| Residue | Displacements used | Mean displacement |
|---|---|---|
| 0 | \((1,-1),(-1,0),(0,1)\) | \((0,0)\) |
| 1 | \((0,-1),(-1,0),(1,1)\) | \((0,0)\) |
| 2 | \((-1,-1),(1,1)\) | \((0,0)\) |
| 3 | \((0,-1),(1,0),(-1,1)\) | \((0,0)\) |

The exact ranges of the mean neighboring table value minus the central table value, before intercepts, are respectively
\[
[-1/3,1/3],\quad [0,2/3],\quad [0,1/2],
\quad [-1/3,1/3].
\]

These checks directly justify the bounded errors used in the descending-edge argument.

The root triangle in label coordinates intersects its horizontal centerline in the interval \([-1,1/2]\). Dividing by four gives the claimed choice \(c_0=1/8\).

#### 4.5. Parameter inequalities and vertical caps

I checked the rational constants in the gluing argument. In particular,
\[
a=\frac1{16},\qquad
\frac a2-4a^2=\frac1{64}.
\]

As a check on the simultaneous parameter choices, the values
\[
c_0=\frac18,\qquad C_2=2,\qquad
\epsilon=\frac1{256},\qquad B=1,\qquad
L=1024(r+2)
\]
give ample strict margins in the displayed comparisons for integer \(r\ge0\). The conservative lower bounds for those margins are positive already at \(L=2048\), and increase thereafter.

I also tested both signed caps on all 64 residue types, across seven consecutive vertical periods covering their truncation transitions with the test value \(M=1\). This gave 896 stencil tests. Every cap had the claimed positive-increment restriction and satisfied the Laplacian bound. Changing \(M\) merely translates the transition by whole periods.

#### 4.6. Cycle enumeration and endpoint denominators

I enumerated the simple directed cycles of the period-four type graph, identifying cyclic rotations by beginning at the least numbered vertex and retaining both orientations.

The enumeration found **29,440 cycles**, including 5,856 with zero displacement.

Every displacement was a multiple of four in both coordinates, and every associated pair \((j,k)\) satisfied
\[
|j|+|k|\le4.
\]

For each of the three specified slices, the actual cycle displacements allow only 25 candidate endpoint positions when the integral cycle cost is varied. All of these occur in the larger set \(D\) used by the manuscript.

Direct rational enumeration of \(D\) gave the following 49 numerators over 96.

```text
 0  3  4  6  8  9 12 15 16 18 20 21 24
27 28 30 32 33 36 39 40 42 44 45 48 51
52 54 56 57 60 63 64 66 68 69 72 75 76
78 80 81 84 87 88 90 92 93 96
```

The manuscript's endpoint set is sufficient.

#### 4.7. The three slope slices

I ran two implementations.

The first uses individual unit raises in the prescribed order. The second uses simultaneous updates, jumping each offset directly to the smallest permitted value for its current neighbors. The latter computes that value by Euclidean division and ordering the four remainders.

The implementations agreed on every one of the 147 endpoint tests.

| Fixed coordinate | Accepted endpoints | Rejected endpoints | Largest number of sweeps in unit-update test |
|---|---:|---:|---:|
| \(s=5/8\) | 0 | 49 | 80 |
| \(t=1/8\) | 14 | 35 | 85 |
| \(t=3/8\) | 1 | 48 | 97 |

For \(t=1/8\), the accepted horizontal coordinates were exactly
\[
0,\ \frac34,\ \frac{25}{32},\ \frac{19}{24},\
\frac{13}{16},\ \frac56,\ \frac{27}{32},\ \frac78,\
\frac{29}{32},\ \frac{11}{12},\ \frac{15}{16},\
\frac{23}{24},\ \frac{31}{32},\ 1.
\]

For \(t=3/8\), the only accepted horizontal coordinate was \(1/8\).

I additionally tested the midpoint of every consecutive pair in \(D\).

| Fixed coordinate | Accepted midpoints | Rejected midpoints |
|---|---:|---:|
| \(s=5/8\) | 0 | 48 |
| \(t=1/8\) | 12 | 36 |
| \(t=3/8\) | 0 | 48 |

The twelve accepted midpoints in the middle slice are exactly those between consecutive elements of \(D\) in \([3/4,1]\).

I checked explicit feasible offsets for every acceptance. For each rejection, I also constructed rational reverse offsets using the last-update times and evaluated the reverse ceiling inequalities at all sixteen types.

Across the 291 endpoint and midpoint tests, there were 27 verified feasible certificates and 264 verified reverse certificates.

The three slice assertions are correct. These computations actually establish equality in the middle slice as well.

#### 4.8. Quadratic sequence and projection ranks

I verified the first and second differences of \(Q\) on all integers from \(-40\) through \(40\). The general identity follows algebraically by separating the four residue cases.

For each rank table I counted the lower-ranked vertical neighbors in increasing order of the vertical residue.

| \(e(y)\) | Counts | Required lower bounds |
|---|---|---|
| \(0\) | \((2,0,1,1)\) | \((2,0,1,0)\) |
| \(-1\) | \((1,0,1,2)\) | \((0,0,1,2)\) |

Every required inequality holds. In particular, the two different sources of vertical curvature are accounted for separately.

#### 4.9. Three-dimensional reverse certificate

I directly evaluated
\[
f(X)=2\lfloor z/4\rfloor+C(X)-Q(x)-Q(y)
\]
at every central site and all six actual lattice neighbors. I then added the count of strictly lower-ranked neighbors and subtracted \(1+b_3(X)\).

The resulting complete slack table is as follows.

| Vertical residue | Sixteen slacks | Sum |
|---|---|---:|
| 0 | `0100 0010 0001 2011` | 7 |
| 1 | `0100 0010 1010 0022` | 8 |
| 2 | `2100 1010 0000 1000` | 6 |
| 3 | `0100 0011 0000 1000` | 4 |

The slack distribution is

| Slack | Number of types |
|---:|---:|
| 0 | 43 |
| 1 | 17 |
| 2 | 4 |

The total is exactly **25**.

As a check against an indexing error, I also transposed the horizontal coordinates in both tables. That interpretation gives fourteen negative slacks, despite preserving the total of 25. The successful interpretation uses \(x\) for columns and \(y\) for rows, consistently with the earlier tables.

#### 4.10. Direct sandpile simulations

I implemented legal topplings on the infinite periodic background using a sparse representation, with no artificial boundary or sink.

I used two methods. One added chips successively and processed individual topplings in queue order. The other started afresh with the entire input at the origin and processed legal batches in stack order. The completed common cases agreed.

For each fresh simulation I checked conservation of the added mass, stability at termination and the exact odometer identity
\[
h_{\mathrm{final}}=h_d+n\delta_0+\Delta u.
\]

The distinct-site count is the cardinality of \(\{X:u(X)>0\}\). The total-toppling count is \(\sum_Xu(X)\). The radius below is the maximum infinity norm of a toppled site.

##### Dimension two

| \(n\) | Distinct toppled sites | Total topplings | Radius |
|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 |
| 1 | 8 | 8 | 2 |
| 2 | 8 | 9 | 2 |
| 4 | 8 | 9 | 2 |
| 6 | 283 | 376 | 18 |
| 7 | 895 | 1,739 | 30 |
| 8 | 895 | 1,739 | 30 |
| 10 | 895 | 1,750 | 30 |
| 13 | 1,283 | 2,793 | 38 |
| 14 | 9,727 | 47,569 | 106 |
| 15 | 40,933 | 389,560 | 218 |
| 16 | 40,933 | 389,560 | 218 |
| 20 | 40,933 | 389,561 | 218 |

##### Dimension three

| \(n\) | Distinct toppled sites | Total topplings | Radius |
|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 |
| 1 | 24 | 24 | 3 |
| 2 | 24 | 24 | 3 |
| 4 | 56 | 57 | 4 |
| 6 | 56 | 57 | 4 |
| 7 | 56 | 57 | 4 |
| 8 | 5,377 | 6,334 | 18 |
| 10 | 6,509 | 7,840 | 18 |
| 13 | 34,905 | 56,704 | 30 |
| 14 | 34,905 | 56,704 | 30 |
| 15 | 42,065 | 70,679 | 30 |
| 16 | 49,225 | 84,614 | 30 |
| 20 | 49,225 | 84,615 | 30 |

The incremental simulations reached a preset computational limit of two million cumulative topplings while processing input 21 in dimension two and input 24 in dimension three. I make no numerical claim about the final configurations of those two unfinished cases.

The completed simulations agree with the theorem. Their abrupt jumps and plateaus are compatible with the asymptotic bounds. Small simulations alone would not establish the asserted growth rate.

### 5. Required repairs

**None in the main paper.** The proof works with the stated hypotheses and the printed numerical certificates.

I recommend two minor wording clarifications in the companion paper.

1. **Companion lines 130–135.** The projection-length bound should explicitly begin with a primitive direction. For an arbitrary nonprimitive gap direction, the assertion that every projected polytope has length less than one is false if read without the qualification at the end of line 133.

   There is a concrete example in the submitted construction. The common edge between \((0,0)\) and \((-1,0)\) gives a slope interval of horizontal length \(1/4\). In the direction \(4e_x\) its projection has length one, although \(4e_x\) still has a gap because \(e_x\) does. The subsequent argument correctly restricts the necessary search to primitive directions. This wording issue does not affect the theorem under review.

2. **Companion lines 717–721.** The functions that vanish at zero are the functions centered at the middle slope \(s=l+H/2\). For other nearby slopes the values at zero tend uniformly to zero. The preceding estimate already proves this. Specifying the middle slope would remove a possible ambiguity.

Neither clarification requires a change to the mathematical construction or its conclusions.

### 6. Remaining doubts

I found no outstanding mathematical obstruction to the theorem.

I have not independently verified the bibliographic numbering or wording of the external references. The two required external estimates have independent arguments above, so this limitation does not leave a mathematical dependency unresolved.

The distinction between volume and total activity is handled correctly throughout the proof. The upper bound confines the support of the odometer. The lower bound in companion Theorem 6 begins with the cardinality of that support and separately derives a bound on the maximum odometer value. It does not substitute total topplings for the number of distinct sites.

My conclusion is that the claimed finite stabilization and both exponential bounds are established for the two printed backgrounds.

---

## Report of a separate referee on `octagons.tex` (GPT-6.3 Astra), 27 December 2026

Verdict: CORRECT

## Referee report

The proof establishes finite stabilization for every nonnegative integer \(n\), both asserted ball inclusions for sufficiently large \(n\), and the claimed exponent for the number of **distinct sites that topple**.

I found no incorrect finite check, missing case, or substantive gap. The most delicate part is the planar separation argument in Lemma 5. I checked that argument separately, including the behavior at blue corners and the boundary of the truncated graph.

### 1. Line-by-line assessment

The equation numbers below follow the order of the numbered displays. The theorem and lemmas share a separate numbering sequence.

| Lines | Statement or argument | Verdict | Reason |
|---|---|---|---|
| 1–28 | Preamble and notation | Correct | The theorem environments and mathematical notation are consistent. |
| 29–39 | Abstract | Correct | The stated exponent and description of the two comparisons agree with the proof. |
| 41–49 | Background, equation (1) | Correct | All 16 entries are integers between zero and three. The background is symmetric and has period lattice \(4\mathbb Z^2\). |
| 50–53 | Toppling rule and definition of \(T_n\) | Correct | This is the ordinary undirected sandpile. The definition counts sites, with no multiplicity. |
| 55–66 | Theorem 1 | Correct | The upper and lower arguments establish the claimed inclusions. The numerical value of the exponent is correct. |
| 68–75 | Laplacian class and local comparison | Correct | At a contact point the four neighboring values give the required Laplacian inequality. Minima preserve the inequality. |
| 75–80 | Least action and stabilization | Correct | The first excess toppling argument works on the infinite lattice. A compactly supported integer majorant bounds the total number of legal topplings. |
| 82–93 | Strategy and quadratic duality | Correct | The stationary point of the tilted quadratic gives the asserted negative inverse Hessian. |
| 95–111 | Construction of the slope graph | Correct | The graph has eight vertex types, degree three, two square faces and two octagonal faces per period. The stated exclusion of blue interiors is respected. |
| 113–149 | Graph illustration | Correct | The labeled vertices, highlighted octagon and two modifications agree with the definitions. |
| 151–166 | Profiles, equation (2) | Correct | I independently regenerated all 128 entries. The affine periodic extension and integer slope translations are consistent. |
| 168–179 | Upper comparison and Lemma 2 | Correct | All 14 edge types are covered. The additional correction is needed only on the indicated diagonal and its translates. |
| 180–197 | Ordinary maximum and edge table | Correct | The directional maximum bounds the Laplacian of the maximum. Every entry of the 13 displayed rows agrees with exact recomputation. |
| 198–210 | Exceptional diagonal \(56\) | Correct | The correction occurs only at ties. The three affected strips and all potential violations away from them check exactly. Translation removes arbitrary intercept differences. |
| 212–222 | Lemma 3 | Correct | The conclusion is uniform in the finite set of slopes, its cardinality and the starting site. |
| 223–230 | Reduction to representative faces | Correct | Integer slope translations preserve the inequality. Coordinate interchange preserves the background and exchanges the two octagon families. |
| 231–245 | Step costs and existence of a descending step | Correct | Both cost tables satisfy the required sum inequality at every residue. Integrality gives the strict contradiction used in the proof. |
| 247–261 | Offset inequalities, equation (3) | Correct | All 14 offset computations terminate with the reported numbers of changing rounds. Every resulting directed inequality holds. |
| 262–265 | Interpolation of offsets | Correct | The center coefficient is bounded below by the boundary distance divided by the polygon diameter. The offsets remain uniformly bounded. |
| 267–272 | Simultaneous descent | Correct | The step can be selected independently of the slope. A uniform bound on offset oscillation gives strict descent for every member of the finite set after \(O(1/\eta)\) steps. |
| 274–282 | Averaging rules | Correct | Both choices have the specified mean. The two-neighbor choice is available at precisely the required blue vertices. |
| 284–295 | Lemma 4 | Correct | The corrector table yields the required existential inequality for negative \(\rho\) and universal inequality for positive \(\rho\). |
| 296–306 | Corrector definition | Correct | The coefficients agree with an independent rational solution of the averaging equations. The functions are Lipschitz, including across \(B_{12}=0\). |
| 307–323 | Corrected average table | Correct | All six entries and both coefficients of \(a-3\nu\) agree with exact arithmetic. |
| 325–332 | Rotated operator and inverse, equations (4)–(5) | Correct | Rotation gives the minimum of the two stated linear forms. The inverse identity uses the negative determinant with the correct sign. |
| 333–339 | Relations among exponents | Correct | The complementary arctangent identity gives both expressions for \(\alpha\) and the relation between \(\alpha\) and \(\beta\). |
| 341–352 | Homogeneous functions, equations (6)–(7) | Correct | The functions are positive, homogeneous and well defined away from zero. Their Hessians are indefinite and their gradients do not vanish. |
| 354–370 | Sector calculations and matching | Correct | The angular identities give the claimed second derivative signs and matching first derivatives. Both pure second derivatives vanish on the reflection boundary. Piecewise third derivative bounds give the asserted regularity. |
| 372–383 | Composition inequality, equation (8) | Correct | The chain rule and the smallest eigenvalue of each coefficient matrix give the two inequalities with the stated directions. |
| 385–392 | Upper-bound setup | Correct | The scale and constants are compatible with the later source insertion. |
| 394–403 | Perturbed slope function, equation (9) | Correct | The constants can be chosen in the stated order. The derivative bound holds at positive arguments, which are the arguments where it is used. |
| 404–413 | Strict inequality and regularity, equation (10) | Correct | The two concave perturbations produce the two stated powers. The derivative and Lipschitz bounds hold uniformly on the relevant annuli. |
| 415–427 | Corrected intercepts, equation (11) | Correct | The Taylor and corrector errors have order \(r^{s-3}\). The strict term dominates because \(\tau<1\). The second perturbation gives the uniform lower bound on the magnitude of the decrease. |
| 429–443 | Replacement near the origin | Correct | The stopped walk has bounded expected duration and a uniform positive chance of reaching the origin before exit. The new values cannot increase any average used outside the replacement region. |
| 445–454 | Component and terminals, equation (12) | Correct | The outer barrier keeps the component away from the truncation boundary. Bounded edge length and the gradient estimate give both terminal estimates. |
| 456–469 | Integer scaling and minimax, equation (13) | Correct | The minimum is attained on the finite graph. Repeated vertices can be removed. The initial edge makes the value nonnegative. |
| 470–479 | Simultaneous descent on five sites | Correct | The profile errors, rounding errors and one-step changes in profile differences are uniformly bounded. A sufficiently large fixed \(M\) gives the simultaneous strict decrease. |
| 481–488 | Local upper comparison | Correct | The two descending paths end in different classes. Their concatenation with the selected edge has that edge's cost on all five sites. At the central site its cost equals the minimax value. |
| 488–492 | Compact support of \(U\) | Correct | The three outgoing slope vectors positively span the plane. A negative first neighbor cannot descend back to the origin. The entire path then has cost zero. |
| 494–500 | Terminal lower bound, equation (14) | Correct | The leading intercept is \(MP^2\). All remaining terms have the asserted uniform orders. |
| 500–518 | Ray upper bound, equation (15) | Correct | Periodicity and connectivity provide paths at bounded distance from the ray. The inner and outer parts of the path have the required separate upper bounds. The constant can be chosen independently of sufficiently small fixed \(\kappa\). |
| 520–529 | Integer paraboloid and gluing | Correct | The overlap inequalities hold in the specified order of parameter choices. The glued function is nonnegative, compactly supported and satisfies the required Laplacian bound. |
| 530–537 | Empty-background source insertion | Correct | The required empty-background radius estimate holds. Adding its odometer where the paraboloid has Laplacian \(-4\) produces the claimed inequality. Monotonicity of the majorant in the input covers small \(n\). |
| 539–559 | Lemma 5 and contact condition, equation (16) | Correct | The quantifiers and dependence of the constants on a compact indefinite family are sufficient for the subsequent application. |
| 561–577 | Normalization and rise, equation (17) | Correct | Integer linear subtraction preserves the class. The matrix perturbation leaves a uniform indefinite family and loses at most half the margin. Duality and Lemma 4 give the rise for every averaging choice. |
| 579–586 | Modified planar graph | Correct | The degrees, planar embedding and description of the enlarged octagons are accurate. The original convex polygons are unambiguously associated with the modified faces. |
| 588–592 | Disk truncation and endpoints | Correct | Rounding to integer slopes gives the required endpoints. They are distinct and well inside the disk for the chosen scales. |
| 594–613 | Passage costs, equation (18) | Correct | All simple-path possibilities are covered. The perturbation bound is uniform and the minimum of the path maxima has the asserted Lipschitz bound. |
| 615–628 | Uniform approximation, equation (19), lower bound | Correct | Completing the square gives the stated identity. Every endpoint path crosses the transverse line within a bounded distance at an original vertex. The negative quadratic contribution there is bounded. |
| 629–640 | Uniform approximation, upper bound | Correct | The two end segments stay uniformly in the negative quadratic region. The middle segment has bounded positive transverse contribution. Periodic approximation and loop erasure preserve the needed bound even when passage costs change. |
| 642–653 | Retained graph and nearby paths, equation (20) | Correct | The two Lipschitz errors and the passage perturbation fit inside the retention threshold for sufficiently small fixed \(c\). This applies to every minimizing path at the nearby point. |
| 655–658 | Critical white vertices | Correct | The three-neighbor rise forces a high neighbor. Membership in a simple endpoint path supplies the remaining two neighbors. |
| 659–664 | Critical blue vertices | Correct | The two-neighbor rise excludes the opposite corner. The three-neighbor rise excludes at least one adjacent corner. Path membership forces exactly one adjacent corner to remain. |
| 666–677 | Unique passage and gradient, equation (21) | Correct | The retained passages are unique. All possible gradients lie strictly inside the appropriate original white square or octagon, with a uniform lower bound proportional to \(\epsilon\). |
| 679–686 | Minimal separator and claim | Correct | Every path must attain a critical cost. A finite inclusion-minimal separating subset exists. The subsequent argument proves the claim for the whole subset. |
| 688–694 | Cycle through two separator vertices | Correct | Minimality gives each separator vertex a neighbor in each endpoint component. The two component paths are disjoint and form the required simple cycle, including when a component path has length zero. |
| 696–706 | Exclusion of high vertices and other separator members | Correct | Strict ascent produces an unbounded path in the original graph. Its edges cannot cross the modified cycle. Convexity of the truncating disk ensures that all interior low vertices and centers are present. |
| 708–715 | Identification of the interior face | Correct | At a white vertex the third edge points outside. At a blue center both unretained rays point outside. The interior sector is therefore the one associated with the gradient. |
| 716–722 | Boundary detour and common face | Correct | The complementary face boundary is present in the retained graph. It would bypass the separator unless it contained the second separator vertex. Degree two identifies the same polygon there. The polygon at the first vertex is fixed independently of the second. |
| 724–730 | Local cone inequality, equation (22) | Correct | Every nearby minimizing path crosses the fixed separator with its prescribed passage. Affineness of that passage cost gives the asserted lower bound. |
| 732–737 | Interior lattice minimizer | Correct | The quadratic margin on the outer half-annulus exceeds the uniform approximation error once \(C_1\) is sufficiently large. |
| 738–747 | Contradiction with Lemma 3 | Correct | The rescaling cancels the factor \(m\) in the linear term. The necessary size of \(m\) is of order \(\theta^{-7/2}\), which is implied by the stated \(\theta^{-4}\) assumption. |
| 749–755 | Physical scales and core, equation (23) | Correct | The scale identity follows from the exponent relation. The core bound follows from the stated iteration. |
| 756–764 | Lazy walk argument | Correct | The kernel has holding probability \(1/2\). The iteration has the correct sign, and the uniform local probability estimate gives a positive multiple of \(n\) after choosing the time constant sufficiently small. |
| 766–773 | Physical-space perturbation | Correct | The exponent \(q\) lies strictly between zero and one. The two perturbations are uniformly small in the specified annulus for suitable fixed coefficients. |
| 774–786 | Scale and strict margin, equations (24)–(25) | Correct | The scalar function is increasing and convex on the relevant range. Its second derivative and the homogeneous gradient yield the stated normalized margin. |
| 787–794 | Compact matrix family and Taylor remainder | Correct | The normalized Hessians are uniformly small perturbations of a compact indefinite family. Subtraction of \(\theta I/4\) preserves the required margin. The Taylor remainder is uniform across sector boundaries. |
| 796–800 | Choice of \(A\) | Correct | Small \(A\) gives both the core comparison and the lower bound on \(m\). The relevant exponent inequality is strict. |
| 801–809 | Room estimate, equation (26) | Correct | The exponent \(1+\alpha-3\mu/2\) is positive. A fixed sufficiently small \(\delta\) gives both the required ball containment and the Taylor error bound. |
| 811–817 | Annular comparison, equation (27), boundary values | Correct | The core gives the inner comparison. The scaling estimate and nonnegativity give the outer comparison with a fixed \(C_\delta\). |
| 817–826 | Negative minimum and contradiction | Correct | The minimizing point has the full required comparison ball. The Taylor error is absorbed by the matrix subtraction with precisely the stated factor. Lemma 5 applies. |
| 828–832 | Lower inclusion and completion | Correct | The positive term dominates the fixed outer subtraction on a sufficiently small fixed fraction of \(r_*\). The core covers the remaining inner region. |
| 834–845 | References | Mathematically sufficient | The results used from the references are valid. I give independent verification of the required facts below. I did not externally verify the bibliographic numbering. |

### 2. Independent computations

All finite checks used integer or rational arithmetic. I used no floating-point comparisons to certify a table entry or an inequality.

#### 2.1 Background

The background has the following properties.

| Quantity | Result |
|---|---:|
| Minimum height | 0 |
| Maximum height | 3 |
| Total height per period | 34 |
| Mean height | \(17/8\) |
| Translation symmetries modulo four | \((0,0)\) only |
| Symmetry under coordinate interchange | Yes |

The background is stable before any addition. Both coordinate periods are exactly four.

#### 2.2 Graph geometry

I constructed the periodic adjacency lists independently from the two families of squares. I used integer coordinates in units of \(1/8\) of actual slope space, so that the additional blue centers were integer points as well.

I checked edge intersections with neighboring translates, walked the oriented face boundaries, and checked connectivity to the four integer translates of the origin.

| Quantity | Original graph | Modified planar graph |
|---|---:|---:|
| Vertices per period | 8 | 9 |
| Edges per period | 12 | 12 |
| White corner degrees | 3 | 3 |
| Blue corner degrees | 3 | 2 |
| Center degree | — | 4 |
| Faces per period | 4 | 3 |

The original face areas in the paper's unscaled label units are \(1,1,7,7\). The modified face areas are \(1,15/2,15/2\). Both sums equal 16.

No unintended edge intersection occurred. In particular, the removed blue sides do not cross the modified graph away from shared endpoints. This checks the geometric fact needed in lines 696–706.

#### 2.3 Profile reconstruction

I regenerated the profile table by a separate integer relaxation calculation.

For each label \(a\), I initialized
\[
v(r)=\left\lceil\frac{a\cdot r+d}{4}\right\rceil,
\]
using \(d=-2\) for type 4 and \(d=0\) otherwise. I extended each array by its prescribed affine periods and simultaneously iterated
\[
v(r)\leftarrow
\max\left\{
v(r),
\left\lfloor\frac{\sum_{e}v(r+e)+h(r)}4\right\rfloor
\right\}.
\]

The resulting fixed points were as follows.

| Type | Changing rounds | Reconstructed profile |
|---|---:|---|
| 0 | 0 | `0000 0000 0000 0000` |
| 1 | 5 | `0123 1123 1223 1223` |
| 2 | 5 | `0111 1122 2222 3333` |
| 3 | 3 | `0123 1234 2345 3456` |
| 4 | 1 | `0001 0011 0111 1112` |
| 5 | 1 | `0112 1123 1223 2223` |
| 6 | 1 | `0112 1122 1222 2333` |
| 7 | 1 | `0112 1123 1233 2334` |

All 128 entries agree.

I also evaluated the Laplacian of each array independently.

| Type | \(h+\Delta f_i\) |
|---|---|
| 0 | `0213 2133 1322 3323` |
| 1 | `3312 0333 1132 2133` |
| 2 | `3012 3311 1333 2323` |
| 3 | `2323 3132 2321 3211` |
| 4 | `0232 2313 3123 2331` |
| 5 | `3133 1321 3131 0333` |
| 6 | `3130 1313 3233 3113` |
| 7 | `2133 1331 3303 3131` |

Every entry is at most three.

The exact range across all types and residues of \(f_i(x)-p_i\cdot x\) is contained in \([-1/2,3/2]\). The largest absolute one-step change in the difference between adjacent profiles is one. These calculations also verify the uniform bounds needed in lines 470–476.

#### 2.4 Edge comparison table

For each edge, I selected the actual nearest translated endpoint and computed the four directional differences at every residue.

The following are the recomputed values of
\[
h(r)+\sum_e\max\{\partial_e f_i(r),\partial_e f_j(r)\}.
\]

| Edge | Label displacement | Recomputed values |
|---|---|---|
| 01 | \((-1,0)\) | `3313 2333 1332 3333` |
| 02 | \((0,-1)\) | `3213 3333 1333 3323` |
| 13 | \((0,-1)\) | `3323 3333 2332 3233` |
| 23 | \((-1,0)\) | `3323 3332 2333 3323` |
| 04 | \((1,1)\) | `0233 2333 3323 3333` |
| 15 | \((-1,1)\) | `3333 1333 3132 2333` |
| 26 | \((1,-1)\) | `3132 3313 3333 3323` |
| 37 | \((-1,-1)\) | `2333 3332 3323 3231` |
| 45 | \((1,0)\) | `3233 2323 3133 2333` |
| 46 | \((0,1)\) | `3232 2313 3233 3333` |
| 57 | \((0,1)\) | `3133 1331 3333 3333` |
| 67 | \((1,0)\) | `3133 1333 3333 3133` |
| 47 | \((1,1)\) | `2233 2333 3323 3331` |
| 56 | \((-1,1)\) | `4133 1323 3243 3335` |

All 224 entries agree.

The only offending residues for the last row are
\[
(0,0),\qquad (2,2),\qquad (3,3).
\]

For the exceptional correction, my direct calculation gives

| Strip | Corrected \(h+\Delta H_{56}\) |
|---|---|
| \(s=-1\) | `2233` |
| \(s=0\) | `0301` |
| \(s=1\) | `2332` |

All twelve entries agree.

On the diagonal residues the two unshifted profiles tie at \(x_1=x_2\). The affine period rule makes their difference equal to \(s/4\) on these residues after including the intercept difference. Thus no exceptional tie at one of the offending residues is missed outside the corrected strip.

#### 2.5 Face costs and offsets

I implemented the directed residue inequalities with integer weights
\[
128(\varepsilon-c_{r,e}-p\cdot e).
\]

I computed the longest-path offsets by simultaneous relaxation and then checked each inequality individually. I also recovered the least nonnegative integer step costs required by the resulting collection of offsets.

The recovered costs are exactly the following.

| Row | White square | Octagon |
|---|---|---|
| 0 | `0000 0100 0100 1110` | `0000 0110 0100 1110` |
| 1 | `1001 0001 0111 1110` | `0011 0100 0111 1110` |
| 2 | `0001 1101 1010 1010` | `0100 0101 0110 0100` |
| 3 | `1011 1011 1010 1010` | `0111 0111 0110 0111` |

The sums of the four costs at each residue are

| Face | Cost sums |
|---|---|
| White square | `0113 2133 1322 3322` |
| Octagon | `0213 2133 1221 3323` |

Both arrays are bounded above by the background entrywise.

The offset calculations gave the following results. Coordinates in the first column use the unscaled labels.

| Face | Vertex or center | Changing rounds | Maximum \(T_r\) |
|---|---|---:|---:|
| White | \((-1,0)\) | 5 | 96 |
| White | \((0,0)\) | 0 | 0 |
| White | \((0,-1)\) | 5 | 96 |
| White | \((-1,-1)\) | 4 | 128 |
| White | \((-1/2,-1/2)\) | 10 | 70 |
| Octagon | \((0,0)\) | 0 | 0 |
| Octagon | \((1,1)\) | 5 | 128 |
| Octagon | \((2,1)\) | 10 | 160 |
| Octagon | \((3,0)\) | 4 | 96 |
| Octagon | \((3,-1)\) | 7 | 128 |
| Octagon | \((2,-2)\) | 4 | 128 |
| Octagon | \((1,-2)\) | 7 | 160 |
| Octagon | \((0,-1)\) | 7 | 96 |
| Octagon | \((3/2,-1/2)\) | 4 | 66 |

All 896 directed inequalities hold. The changing-round counts agree exactly. The offsets after division by 128 lie between zero and \(5/4\).

This gives a concrete uniform oscillation bound for the descent argument in Lemma 3.

#### 2.6 Corrector computation

I solved the rational linear equations for a corrector constant on each color and connector-sign class, fixing the white negative-sign value to zero.

With \(\nu=1\) and \(w=7\), the relevant solution gives \(a=3\) and the following values.

| Color | \(\sigma w\le 0\) | \(\sigma w>0\) |
|---|---:|---:|
| White | \(0\) | \(9/2\) |
| Blue | \(-8\) | \(1/2\) |

Direct averaging over the actual graph neighbors then gives

| Averaging choice | \(\sigma w\le 0\) | \(\sigma w>0\) |
|---|---:|---:|
| White, three | 0 | 0 |
| Blue, three | 8 | 0 |
| Blue, two | 0 | 12 |

I checked both signs of \(w\) and the zero case.

The coefficients of \(a-3\nu\) are exactly \(2/3\) and \(1\), respectively. Since
\[
\frac{\rho(B)}{48}=\frac23(a-3\nu),
\]
the direction of each inequality in Lemma 4 follows.

In particular, the distinction between *some* choice for negative \(\rho\) and *all* choices for positive \(\rho\) is correct.

#### 2.7 Possible critical passages

I enumerated every pair of admissible passage directions at the original vertices and checked the associated modified face by walking its boundary.

| Passage | Number per period |
|---|---:|
| White corner into a white square | 4 |
| White corner into an octagon | 8 |
| Blue corner into an octagon | 8 |
| Total | 20 |

Every admissible passage has the required associated polygon.

Using exact signed distances to the supporting lines, I obtained the uniform bound
\[
\operatorname{dist}(q_i,\partial\mathcal F)
\ge \frac{\epsilon}{\sqrt{32}},
\qquad 0<\epsilon\le\frac14,
\]
in actual slope units.

Thus the distance estimate in lines 671–677 holds with an explicit constant.

#### 2.8 Exponents

I used rational bounds for the square root, the alternating arctangent series and Machin's identity for \(\pi\).

The resulting certified intervals were
\[
1.5601038656549126
<\beta<
1.5601038656549127
\]
and
\[
0.7853831428760626
<\alpha<
0.7853831428760627.
\]

The decimal displayed in Theorem 1 is correct.

In particular,
\[
0<s<1,\qquad
0<\frac{1}{10\alpha}<1,\qquad
2+\alpha>4\mu,\qquad
1+\alpha>\frac{3\mu}{2}.
\]

All exponent inequalities used in the two barrier constructions are strict.

#### 2.9 Direct sandpile simulation

I used a sparse integer implementation on the unrestricted lattice. Sites outside the visited set retained their prescribed periodic background.

I ran two legal schedules:

- Successive single-chip additions with individual topplings in queue order.
- All chips added at once with batched legal topplings in stack order.

At the sampled inputs, the two schedules produced identical odometers and final configurations. I checked stability, conservation of the added mass, the odometer equation and coordinate-interchange symmetry.

The following table distinguishes the support size from the total number of topplings. The last two columns give squared Euclidean distances, so no rounding is involved.

| \(n\) | Distinct toppled sites | Total topplings | Largest squared distance toppled | Smallest squared distance untoppled |
|---:|---:|---:|---:|---:|
| 0–3 | 0 | 0 | — | 0 |
| 4 | 10 | 11 | 5 | 2 |
| 8 | 31 | 36 | 37 | 2 |
| 10 | 31 | 37 | 37 | 2 |
| 14 | 272 | 457 | 277 | 18 |
| 16 | 272 | 485 | 277 | 18 |
| 24 | 373 | 637 | 405 | 52 |
| 32 | 1,118 | 2,785 | 1,189 | 98 |
| 48 | 2,263 | 7,066 | 2,389 | 164 |
| 64 | 3,142 | 12,734 | 3,341 | 242 |
| 96 | 5,753 | 30,293 | 6,269 | 580 |
| 128 | 9,148 | 59,710 | 9,797 | 722 |
| 192 | 15,358 | 129,674 | 16,717 | 1,458 |
| 256 | 24,922 | 264,509 | 27,245 | 2,450 |
| 384 | 58,912 | 970,241 | 63,925 | 5,202 |
| 512 | 76,540 | 1,415,085 | 83,285 | 6,962 |
| 768 | 147,562 | 3,842,803 | 161,037 | 13,778 |
| 1,024 | 236,158 | 7,827,670 | 256,997 | 21,218 |

The simulations reveal substantial jumps and repeated support sizes at small inputs. They reveal no contradiction to the theorem. They do not independently establish the asymptotic exponent.

### 3. Detailed examination of the main proof issues

#### 3.1 Least action and finite stabilization

The argument at lines 75–80 is valid without assuming stabilization in advance.

Suppose \(v\) is the proposed compactly supported nonnegative integer majorant. Immediately before the first toppling that would exceed \(v\), the current toppling counts \(w\) satisfy
\[
w(x)=v(x),\qquad w(y)\le v(y)
\]
at the proposed toppling site and all its neighbors. Consequently,
\[
h(x)+n\delta_0(x)+\Delta w(x)
\le h(x)+n\delta_0(x)+\Delta v(x)
\le3.
\]

The proposed toppling is illegal. Every legal sequence therefore has at most \(\sum_xv(x)\) topplings.

This proves finite stabilization once the upper construction is complete. Applying the comparison in both directions to two completed stabilizations also gives uniqueness of the odometer.

The argument for smaller inputs in line 537 is valid because a majorant for \(N\) is also a majorant for every \(0\le n\le N\).

#### 3.2 The minimax comparison

One potential difficulty is that a maximum of functions in \(\mathcal S\) need not belong to \(\mathcal S\). The proof avoids this difficulty correctly.

Fix the physical site \(x\). Let \(i,j\) be the selected consecutive vertices on a minimizing path at which the descent classes change. The two descending chains are disjoint because each vertex has a fixed assigned descent and the chains have different destinations.

On the five physical sites under consideration, every descent edge has strictly ordered endpoint values. Thus its cost is the ordinary maximum, including for edges of type \(56\).

The concatenated path consequently has cost \(H_{ij}\) on all five sites. At \(x\),
\[
U(x)\le H_{ij}(x)\le U(x).
\]
At each neighbor \(x'\),
\[
U(x')\le H_{ij}(x').
\]

This is exactly the local upper comparison required in lines 73–75. The minimizing path is allowed to depend on \(x\).

#### 3.3 The external empty-background radius estimate

The upper proof uses the fact that the empty-background sandpile with \(n\) chips has toppled support of radius \(O(\sqrt n)\).

I independently checked that fact by the following argument.

Let \(v_t\) be the accumulated toppling counts obtained by performing at each round all available complete groups of four chips at every site. On the empty background,
\[
v_{t+1}(x)
=
\left\lfloor
\frac{n\delta_0(x)+\sum_{y\sim x}v_t(y)}4
\right\rfloor.
\]

Starting from zero, this iteration preserves reflection domination toward the origin across the lattice symmetry lines
\[
x_1=k,\qquad x_2=k,\qquad x_1-x_2=k
\]
for nonnegative integer \(k\), with the appropriate choice of side. This follows by reflecting the four neighbors in the recurrence. A nearest-neighbor step from the far side can reach the reflection line but cannot jump across it.

Suppose a site \((a,b)\), with \(a\ge b\ge0\), has toppled. Symmetry permits this choice of coordinates. Reflection across
\[
x_1-x_2=\left\lfloor\frac{a-b}{2}\right\rfloor
\]
gives a toppled site with both coordinates at least \(\lfloor a/2\rfloor\). Successive inward coordinate reflections then supply a rectangular array of toppled sites with spacing two and cardinality at least \(c a^2\).

For a finite legal toppling history on the empty background, the number of distinct toppled sites is at most \(n+1\). Indeed, the toppled set is connected. For every edge internal to that set, the endpoint whose last toppling occurs later sends a chip to the other endpoint after its last toppling. These chips persist and can be counted separately. There are at least \(\lvert T\rvert-1\) internal edges.

It follows that \(a=O(\sqrt n)\), uniformly in the number of rounds.

All chips therefore remain in a fixed finite ball enlarged by one lattice step. Each legal toppling increases the second moment of the chip distribution by four. The bounded support and fixed total mass force termination.

This establishes the precise estimate required at lines 530–535 independently of the cited theorem.

The source insertion itself then follows from
\[
\Delta W+\Delta u_0
\le -4+3-n\delta_0
\le b-n\delta_0
\]
where the empty-background odometer or one of its neighbors is supported. Everywhere else \(\Delta u_0=0\).

#### 3.4 Planar separation in Lemma 5

This is the part of the paper I examined most critically.

There are four distinct issues.

**First, the critical passage must be unique.** At a critical white vertex, the rise condition forces a neighbor strictly above the retention threshold. At a critical blue corner, the white neighbor is retained, so the two-neighbor inequality forces the opposite corner above threshold. The three-neighbor inequality then forces an adjacent corner above threshold. The simple path requires one remaining adjacent corner. The center therefore has degree two in the retained graph.

**Second, the separator must yield a cycle.** Inclusion minimality implies that restoring any one separator vertex reconnects the endpoints. Each separator vertex consequently has a neighbor in both endpoint components. For two distinct separator vertices, the two component paths produce a simple cycle without another separator vertex on its boundary.

**Third, the interior of that cycle must be available.** A high original vertex inside would admit a path of successive increases of at least \(\kappa\). Such a path cannot stay in a bounded set, since the graph is locally finite and the values increase strictly. It also cannot cross the cycle. The original connector and white edges are planar, and the removed blue sides have no improper intersections with the replacement stars. All vertices on the cycle are retained.

The truncation does not invalidate this argument. The ascent is taken in the full original graph, and the convex disk contains the entire interior of the cycle.

The same reasoning excludes another separator vertex in the interior because every critical vertex has a high original neighbor.

**Fourth, the polygon must be common to the entire separator.** At the first separator vertex, the interior face is determined by the unique retained passage. Its complementary boundary is available as a path in the retained graph. Unless that path contains the second separator vertex, it connects the endpoint components without meeting the separator.

At the second separator vertex the two incident face edges must be its two retained edges. For a blue corner, the adjacent center has degree two as well. Thus the common face determines the same original polygon at both vertices.

Holding the first vertex fixed makes this conclusion simultaneous for every other member. Pairwise membership in possibly different polygons would have been inadequate. The argument proves the stronger statement that is needed.

I find the claim at lines 685–686 established.

#### 3.5 Quantitative scaling in Lemma 5

The proximity condition allows lattice displacements of size
\[
c\,m\eta/P.
\]

The gradient distance from the face boundary is at least \(c'\epsilon\). Lemma 3 therefore requires
\[
\frac{cm\eta}{P}\ge \frac{C}{\epsilon}.
\]

Since
\[
\epsilon=c_4\eta/P^2,
\]
this reduces to
\[
m\ge C\frac{P^3}{\eta^2}.
\]

Using \(P\asymp\theta^{-1/2}\) and \(\eta\asymp\theta\) gives
\[
m\ge C\theta^{-7/2}.
\]

The assumption \(m\ge C_2\theta^{-4}\) is sufficient throughout \(0<\theta\le1\). No endpoint loss occurs here.

#### 3.6 The external lazy-walk estimate

The kernel in lines 756–764 is
\[
K(x,x)=\frac12,\qquad
K(x,x+e)=\frac18.
\]

It is aperiodic, centered and nondegenerate. The stated local central limit estimate applies.

An elementary verification is also possible. Condition on the number \(N\) of nonholding steps in \(j\) steps. This is a binomial variable with parameters \(j\) and \(1/2\). With probability bounded below independently of large \(j\), it lies between \(j/3\) and \(2j/3\) and has the parity required to reach the origin from \(x\).

Conditional on \(N\), the two transformed coordinates \(x_1+x_2\) and \(x_1-x_2\) evolve as independent one-dimensional simple random walks. For \(\lvert x\rvert\le\sqrt l\) and \(l/2\le j<l\), both target displacements are bounded by a fixed multiple of \(\sqrt N\). The elementary central binomial estimates give a probability at least \(c/\sqrt N\) in each coordinate.

Their product and the conditioning probability give
\[
K^j(x,0)\ge c/l.
\]

The odometer inequality yields, more precisely,
\[
u(x)\ge K^l u(x)+
\frac n8\sum_{j=0}^{l-1}K^j(x,0)-\frac{3l}{8}.
\]

Dropping the first nonnegative term and weakening the last term to \(-l\) is legitimate. Taking \(l\) to be a sufficiently small fixed multiple of \(n\) proves equation (23).

#### 3.7 Final lower comparison

The normalization
\[
m=A^{-1}(r/R)^{2+\alpha}
\]
cancels the overall scale of \(D^2F\). The normalized matrices are uniformly small perturbations of the Hessians of the homogeneous function on the unit circle. The compact indefinite family can therefore be chosen before \(A\).

The two parameter requirements reduce to
\[
m\theta^4
\ge cA^{-1}(r/R)^{2+\alpha-4\mu}
\]
and
\[
\frac rm\theta^{3/2}
\ge cA(r_*/r)^{1+\alpha-3\mu/2}.
\]

The first is made uniformly large by choosing \(A\) small. The second is then made uniformly large by choosing \(\delta\) small. The order of choices is consistent.

At a negative minimum of the comparison difference, Taylor's inequality gives
\[
F(x+z)-F(x)
\ge \nabla F(x)\cdot z
+\frac12z^TD^2F(x)z
-\frac{\theta}{8m}|z|^2.
\]

This is precisely the contact inequality for
\[
M=mD^2F(x)-\frac{\theta}{4}I.
\]

The factor \(1/8\) is correct. The contact ball remains inside the comparison annulus. Lemma 5 excludes the negative minimum.

Finally,
\[
F(x)\ge cA r_*(r_*/r)^\alpha
\]
dominates \(C_\delta r_*\) for \(r\) below a sufficiently small fixed multiple of \(r_*\). Together with the core estimate, this proves positivity of the odometer throughout the required lattice ball.

### 4. Required repairs

**None.**

Two minor clarifications would improve precision but do not affect the proof.

1. At lines 400–401 the derivative of the scalar perturbation is understood on positive arguments. Its right derivative at zero is infinite because \(0<1-\gamma<1\). Every derivative estimate in the proof is applied away from zero.

2. At lines 791–794 the formula for \(F\) naturally extends beyond the displayed annulus. The Taylor estimate is subsequently used only on balls contained in the comparison annulus. Stating that restriction explicitly would avoid an unnecessary domain ambiguity.

Neither point requires a change to the argument or the theorem.

### 5. Remaining doubts

I did not verify the exact theorem numbers or editions of the two external references. I independently established the mathematical consequences used from them, including the empty-background radius estimate and the lazy-walk lower bound.

The finite simulations cannot determine the asymptotic exponent. They serve as checks on the model, the interpretation of the toppled set and the absence of small counterexamples.

I have no remaining mathematical objection to the proof. In particular, the concluding count is
\[
|T_n|=\bigl|\{x\in\mathbb Z^2:u(x)>0\}\bigr|
=\Theta(n^\beta),
\qquad
\beta=\frac{\pi}{2\arctan\sqrt{5/2}}.
\]

This is the cardinality of the odometer support. The theorem makes no assertion that the sum of the odometer has the same exponent.
