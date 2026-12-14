# Addition and activation gradients, 12 December

Consider a jump factor \(z\in(0,1)\) and an ordinary random walk matrix \(P\). For additions use a generating kernel \(A_i\) on stable configurations, weighted by \(z^J\). In finite volume an exit counts as a jump. Kernel products commute by the abelian property and independent unused stacks. Write \(B_i=z\sum_y P_{iy} A_y\), with \(A_y=I\) outside in finite volume. For infinite volume use zero weight on nontermination and restrict to finite additions. These identities there also follow by considering prefixes of histories, since the contribution of any history with at least \(n\) jumps is at most \(z^n\).

For a state with the designated site empty or occupied, write \(0_i,1_i\) for the corresponding one-site vectors. The notation below treats kernels as acting on columns. The operator for initial occupation can be written \(R_i=(A_i-u B_i)/s\) acting on the empty site. It commutes with the additions, and
\[
 A_i0_i=s1_i+u B_i0_i,\qquad A_i1_i=B_i A_i0_i,\qquad A_i^2=B_i A_i.
\]
In particular \(E_i=1_i-B_i0_i\) can be used at several distinct sites by expanding the terms first, and \(A_i E_i=0\). For a sleeper bit of parameter \(r\), write \(m_i=(1-r)0_i+r1_i\) and \(\bar m_i=(1-r)0_i+r A_i0_i\) for its activated version. Then
\[
 m_i-\bar m_i=ru E_i,\qquad
 (I-A_i)m_i=(I-B_i)\bar m_i+(r-s)E_i,\quad
 (I-A_i)\bar m_i=(I-B_i)\bar m_i-s(1-r)E_i.
\]
The identity for \(A_i1_i\) relies on the first jump among two being compulsory. The first choice consumes sleep instructions with no effect and the next instruction is fresh.

Use the generating mass \(Z_A=\langle \mu_A\rangle\) of the product state with \(m\) on \(A^c\) and \(\bar m\) on finite \(A\) (including the stabilization in the latter). Thus \(1-Z_A\) is a mark probability after waking all sleepers on \(A\). Let
\[
 b_A(i)=Z_{A\setminus i}-Z_{A\cup i},\qquad
 U_A(i)=\langle(I-A_i)\mu_A\rangle,\quad
 a=s(1-r)/(ru),\quad c=1-a=(r-s)/(ru).
\]
By monotonicity \(b_A,U_A\ge0\). Here and below \(r>0\). In the problem of the brief,
\(1-\mathbb E_r z^J=b_\emptyset(0)/r\), since there is an active particle at the seed with certainty. The local identities give
\[
 U_A(i)=(1-z)Z_{A\cup i}+z(P U_{A\cup i})(i)
     +(c-\mathbf1_{\{i\in A\}}) b_A(i).
\]
Equivalently \(Z_A-U_A(i)=zP(Z_{A\cup i}-U_{A\cup i})(i)+a b_A(i)\) in infinite volume. It follows that, for a simple walk \(X\) from \(i\) and \(A_t=A\cup\{X_0,\ldots,X_{t-1}\}\),
\[
 Z_A-U_A(i)=a\,\mathbb E_i\sum_{t\ge0}z^t b_{A_t}(X_t).
\]
The sum over fresh times alone telescopes to \(Z_A-(1-z)\mathbb E_i\sum_{t\ge0}z^t Z_{A_{t+1}}\).
Thus the survival correction is an explicit positive sum of repeated-site activation gradients. One may stop the recursion at a finite time or at an exit with the corresponding remainder. This formula already incorporates the dependence of a site's final state on returns. It does not yet estimate the repeat term with the accuracy required at the true critical point.

A second form is available. For a finite set \(S\), put \(G_S=\langle E_S\prod_{j\notin S}m_j\rangle\) and \(w_S(i)=\langle (I-A_i)E_S\prod_{j\notin S}m_j\rangle\) with \(E_S\) denoting the product of signed site expressions. Then \(w_S(i)=G_S\) on \(S\). Write \(v_S=(1-z)G_S+zP w_S\), interpreted pointwise. On \(S^c\),
\[
 w_S(i)=v_S(i)+(r-s)G_{S+i}-ur v_{S+i}(i).
\]
This follows by expanding \(\bar m=m-ru E\). The extra terms can be iterated using a random walk stopped at \(S\). The coefficients in products of killed Green functions order the inserted sites by last appearances. Simply taking absolute values in long products risks divergence from two walks confined to a common box. No sign has been proved for \(G_S\) beyond singleton sets. In particular the positivity of the activation gradients does not by itself imply submodularity.

