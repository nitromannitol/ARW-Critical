# Cutting a stationary history

[Proof and tests](retention.pdf) · [LaTeX](retention.tex) · [Round 3 lookup of the wired SSM limit](lookup.md)

## PROVED — One statement

**When you cut returns, take back input or remove a store with its equilibrium share set aside, playing the freed chips off the ends of the jump lists leaves exactly the smaller stationary law.**

Theorem 1 of the note gives one transition on ordered records. It includes all three changes in the same experiment. I used the signed jump lists of `arw-codex-manna` (*feedback*, Theorems 1 and 9), the terminal weights and compulsory first jumps of `arw-codex-manna-x2` (*comparison*, Theorems 1 and 3), and my first-round reserve chosen before fresh jumps. The finite feedback argument was also found independently by x2.

For a finite stochastic abelian network let the joint state and output kernels commute, the average open chain be irreducible, and the outputs be bounded. Write \(W\) for mean production in open equilibrium and \(R\) for independent routing, with \(\rho(WR)<1\). A record has state \(z\), signed processing counts \(t\), ordered routing lists \(L\), output counts \(u=|L|\) by row and internal deliveries \(C(L)\). At supply \(b\) use the measure
\[
 \det(I-WR)\,\pi_R(z) H_z(t,u)w_R(L)\,1_{t=b+C(L)} ,
\]
where \(w_R\) multiplies the routing probabilities. For each letter \(i\) require
\[
 H_z(t,u)\ge\sum_{y,d}K_i(z,y,d)H_y(t-e_i,u-d).
\]
Use nonnegative weights, zero at invalid outputs or below a fixed lower cutoff on processing counts. An optional initial change of storage satisfies the same inequality without decrementing \(t\), using its own before and after weights.

Reduce routing to \(Q\le R\) by independently turning the deleted arrows into discards. Queue one chip at each former head and the decrease \(b-a\) in supply. Perform the optional change of storage and serve the queue, consuming routing entries at the ends and adding their surviving returns. Multiply each transition probability by the ratio of the remaining to the current terminal weight. Missing mass gives failure.

**Equation (4)** says that every successful remainder, including the state and each ordered prefix, has exactly the displayed measure with the smaller data. To prove it, restore the consumed histories. The weight ratios cancel. The missing factor is the occupation measure of a marked addition process. For one return type every nonnegative level of additions minus marks has the same state measure. Counting net crossings of one level yields the determinant ratio. This normalizes the simultaneous cut as well.

## PROVED — The three readings

* The ordinary signed pile weight is \(1_{u=t+z,t+z\ge0}\). The resulting experiment fills holes with walks of the stationary chips and adds independent loops on success. Prefix order holds simultaneously at fixed storage by the scalar stack representation.
* Replace the second condition by \(t+f(z)\ge0\) for allowable credits. This forces some first jumps. Success and all retained exit colours increase together under enlargement. General terminal weights give x2’s entire comparison for commuting processors. The state need not be ordered.
* A scalar store of height \(h\) can reserve \(r\le h\) from the initial pile alone with auxiliary randomness, release the rest and then forward every arrival. With fresh instructions the new state has trace stationarity independently of \(r\sim\mu_x\). The proof uses the conditional quantile at the actual stopping time in the insertion experiment. If the terminal weight ignores the reserve, the whole surviving history factors from it. A test that uses those chips can bias the reserve on success.

This gives a conditional Green comparison and a count comparison on traces. For ordinary enlargement it gives extra independent chips from the new sites and a lower bound on the moving Green potential, equation (16). The exact counterexamples from `arw-codex-manna` to universal (M), reversible (C) and the first (Cov) remain valid. I verified them independently by rational absorption equations.

## PROVED — Conservative SSM

Theorem 3 gives a formula for every finite set \(T\). Make \(T\) transparent, start the exterior at trace stationarity, send one chip from each site of \(T\), and record the total sends \(u\) and the returns there. For the original pile to end empty on \(T\), it must have used all those sends. The return parities force one possible vector of initial bits. Replay with that vector and the same stacks. Then
\[
 2^{|T|}\pi_V(0_T)=\Pr(\text{replay uses all transparent sends}).
\]
The identity also retains the exterior final state. Inclusion-exclusion gives all local patterns. In \(d\ge3\), capping sends at \(L\) costs at most \(\sum_{i,j\in T}G_{\mathbb Z^d}(i,j)/(L+1)\) on this scale, uniformly in the outer volume. It suffices to prove convergence of bounded tables of return counts with no storage on the observed sites. Exterior avalanches in a table query can still be large.

Mixing insertion and reversed removal gives one coupling with disagreement at each old site \(y\) at most \(\frac14\sum_{w\in W}G_V(w,y)\) when \(W\) loses storage. Thus in transient dimensions changing \(o(r^{d-2})\) stores at distance at least \(r\) while preserving the walk leaves subsequential limits unchanged. A whole wired boundary is outside this estimate.

## NUMERICAL

Run `bash work/check.sh`. The finite crossing test in `work/finite.py` passed within \(1.1\cdot10^{-15}\) and the advance decision tests within \(4\cdot10^{-15}\). The simultaneous experiment in `work/combined.py` used 5000 trials per case. The maximum absolute probability error across all reserve and state cells including failure was below .01152. The window replay and parity tests are in `work/window.py`. Section 9 reports all supplied cases and identifies the two nested substitutes for matrices missing from round 1 item I.

## CONJECTURE

Uniqueness of the conservative joint local limit remains open here. The bounded return tables have no proved unique limit. In dimensions one and two even the transparent mean for a singleton diverges. Known convergence of cube densities and the bulk one-site law on the line do not determine joint patterns.
