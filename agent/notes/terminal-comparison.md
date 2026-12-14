# Comparing the late terms with tests in an earlier trial

Working argument. Use the signed terms in Sections 2–3 of terminal.tex after factoring out $I_i\xi_i$ and keeping the selected site $i$ fixed. A weight at each original center $v$ of the expansion is allowed. Normalize by a positive $w_i$ and suppose $w_v/w_i\le C$ over the bounded offsets used here. The resulting linear combination has primary coefficient $u$ on the return term and the sum of absolute secondary coefficients with a slot at $x$ is at most
$$
 C_b D^{-1-\operatorname{dist}(i,x)}
$$
for bounded distances, zero beyond a fixed distance. Here and below slots include $i$ and the entire list before a correction, including all the miss factors, the arguments of $f$ and the original center. The constants may depend on the bounded cutoff $b$ and order $q$. The combination is of
$$
 J_A(C^{b}_{i,A} f-C_{i,A} f), \qquad J_A=\prod_{x\in A}(1-I_x),
 \qquad |f|\le 1.
$$
The main term uses $A=\varnothing$ and $f=1$. Always run just one test, with $i$ alone a sink, including after a return. On an individual realization evaluate the two terms by giving zero on any hit to $A$ or $i$ before their respective endpoints, otherwise using the corresponding value of $f$. This has the required means.

Use two fixed fields, called old and new. In the old test one kills on a set $F$ not containing $i$ and may take a lower retention $p_0$ than in the new test ($1/2\le p_0\le p\le1$), with no budget constraints. A hit of $F$ in this convention is a loss, never a forbidden delivery, and the corresponding bit outside the test can just be assigned an arbitrary value. The new test has no $F$. For now take no budgets. Take $\Delta$ to contain differences of bits or flags, and all of $F$. In the application only slots with $I_i\xi_i=1$ in the old test need comparison. If that product is lost, include $i$ in $\Delta$ and bound all corresponding old terms in absolute value. The new combination is nonnegative by the shell argument below even if its multiplier is new.

## A partial exploration in the new test

Given the history through generation $b$, the conditional mean of the signed late combination is nonnegative. More generally, one may finish any part of the remaining work after generation $b$ by a legal order without anticipating the future, leave the rest pending, and compare evaluation there to final evaluation. In the partial evaluation ignore pending deliveries. The mean difference, final signed late combination minus partial signed late combination, is nonnegative conditional on this partial history. Indeed on an earlier return the full-test evaluations are both zero. Otherwise the primary increment is $u$ times the conditional probability of a return in the rest. All other increments are bounded in absolute value by twice their absolute coefficient for each slot with a delivery in the rest. With $Z_x$ the conditional probability of at least one such delivery, for every bounded $l$ we have
$$
 D^{-l}\sum_{\operatorname{dist}(i,x)=l}Z_x\le C_l Z_i.
$$
Use order independence of the full remaining hits, with $i$ kept a sink. Try a path to $i$ on the first remaining arrival at each such site up to return. This gives conditional probability at least $(up/D)^l$, and after the first return at most $D^l$ other sites need counting. Pending **arrivals** can have known destinations, but their local emissions must use fresh data. In particular the partial stopping rule must leave deliveries unprocessed if their site data will be needed for this argument. No sacrifice of the primary coefficient in the old combination is required.

## An exposure depending only on the old test

Use common instructions up to depth $b$, counting every arrival to $\Delta$ and every suppression of an otherwise retained step because of the smaller retention, including losses at $F$, as a discrepancy. At the first discrepancy end this coupling of the short tests. After a discrepancy discard the new term in conditional expectation, using nonnegativity after the short histories. Charge the absolute old terms on this branch. Equivalently one may run the entire old short test to decide if a discrepancy was encountered. Future new data are still fresh given the new short history, the discrepancy event and the independently supplied old-only data.

On agreement through $b$, run the rest first holding deliveries to $\Delta$, discarding losses common to both tests and holding, for the new test only, those arrivals suppressed just in the old one. All remaining site instructions outside $\Delta$ can be used jointly. This gives a common partial history, with no use of data at any changed site after the cutoff. The comparison above permits replacing the new signed term by this partial evaluation. The partial evaluations in the two fields can differ only for lists meeting $\Delta$. Even for these lists a discrepancy requires a late hit to some slot in the partial history. This is a late hit in the completed old history as well, by monotonicity of counts after the cutoff.

The full and partial old evaluations can differ only if restoring held old deliveries changes hits or records at a slot. To see where this is possible, run the old test from its start through $b$ and then completely, keeping $i$ a sink. This completed old history does not need to use the holding order. All emissions, delivery counts, final bits, and destinations of used departures agree in any order after $b$, using common gap stacks. For any slot $x$ differing between the two evaluations, there is a late hit to $x$ in the completed old history and an occurrence of a changed site on the part needed to reach $x$. More precisely, for a slot other than $i$, its post-cutoff arrival count must increase, since at a fixed count both its bit and its visit status agree. A first additional arrival is either held at the outset or is due to an extra departure at a site with an increased arrival count. Trace such dependencies backward in a completion that first runs the partial test. This gives a directed path from a held delivery to $x$. For $x=i$ an increase of its hit flag gives the same conclusion. The held delivery itself is in the test from $i$. Thus the changed site lies on a directed walk from $i$ to $x$ made of actual test edges. Directed walks here need not be simple. An alternative justification uses the incoming closure of all ancestors of $x$.

Consequently an upper bound on the loss is a sum using **only the old test**. For each list with absolute coefficient $c$, and each slot $x$ with an old delivery after depth $b$, charge $4c$ times the sum of the following indicators, taking expectations of the charges.

* A changed flag or bit on the list, including the center $i$.
* A discrepancy on a step of the old test up to depth $b$. Record each proposed arrival on these steps surviving ordinary killing, including its proposed site if absorbed at $F$. For extra independent losses one can also simply charge the probability of any such loss before $b$, at most $C_b(p-p_0)$ even without requiring a late hit.
* A changed site on a directed walk from $i$ to $x$ in the completed old test. For an upper bound one can use every site in every block along the corresponding path of blocks, with blocks formed after deleting bridges. If $x=i$ this uses only the block of $i$.

Repeated slots or sites can be counted with multiplicity. With the factor $I_i\xi_i$, the unconditional expectations of these bounds in one fresh trial can be studied by replacing the terminal sleep at $i$ by a jump, at cost $s/u$. The walk from $i$ to $x$ is then part of the actual graph. In this representation the early steps can be charged using the larger graph, including losses. The forward comparison itself is conditional on the terminal data of the old trial. When averaging it at sites not visited in the old trial, use independent Bernoulli$(r)$ bits. For the new field use the same bits off the union of the visited sets if those bits are unused there. This avoids using unexposed physical bits in the old charges. The fields are allowed to be coupled afresh for each tested center $i$.


## Finite budgets

Let each site in the new test have a number $b_x$ of remaining departures, possibly zero. As in fuel.tex its bit records nonemptiness even if the cap is reached. Define
$$
 E=\{x:b_x\le L +2^{b+3}\},\qquad
 e_i=\sum_{j=1}^{l_*}D^{-j}\sum_{\operatorname{dist}(i,x)=j}1_E(x)
$$
with $L\ge1$ and $l_*$ the maximal distance in a list. In particular include $E$ in $\Delta$. In the common partial history stop also at a total of $L$ proposed steps **after** depth $b$. On this stopping event charge the absolute old terms and the absolute partial terms using the corresponding late hits in the complete old test. This adds at most the same charge as above with the indicator that the complete old test uses at least $L$ proposals. When $i\in E$ the entire old term may be charged. The new contribution with the coefficient $I_i\xi_i-S_i$ of fuel.tex need only be bounded below by $-C D^{-1} e_i$ in this case.

For verification, the lower bounds from partial evaluation or from the history through $b$ lose at most $C D^{-1}e_i$ in the new test. Sites outside $E$ still have at least one departure available. For each shell, try just a single first step inward at the first remaining hit to each site outside $E$, using a fixed choice of parent. Each trial aimed at a given parent has conditional success between $up/D$ and $1/D$ by using just the first emission. Conditional on a first success the expected number of additional successes aimed there is at most one, since there are at most $D$ candidates. Thus $D^{-l}\sum_{|x-i|=l} Z_x$ is bounded by $C_l(Z_i+e_i)$ by iteration, even with the budget constraint. Stop before revealing local emissions of pending arrivals as before. For the coupled early test on a first discrepancy, one uses this estimate conditional on the new short history, with its own bounded number of proposals. Summing the errors for the two alternatives requires this additive bound only once with a uniform constant, since the common-history comparison uses just one stopping history, independent of the list. The term $S_i$ and the comparison of actual and unlimited **short** tests still have to be treated as in fuel.tex. This argument only concerns the signed late terms with the actual budgets.

All claims here apply with $p<1$ on the torus. For $p=1$ use a terminating system, e.g. the finite budgets for the new test with $p_0<1$ in the old test.

