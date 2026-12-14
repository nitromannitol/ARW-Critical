from pathlib import Path
p=Path('notes')
intro=(p/'lower-dec12/lower-intro.tex').read_text().replace('12 December','13 December').replace(r'$L^d/\log L$ for $d\ge5$, and at least a constant times $L^4/(\log L)^2$ for $d=4$',r'$L^d$ for $d\ge5$, $L^4/\log L$ for $d=4$ and $L^2$ for $d=3$')
intro=intro.replace(r'For each $d\ge4$',r'For each $d\ge3$').replace(r' c L^4/(\log(2L))^2 & d=4,\\',r''' c L^2 & d=3,\\
 c L^4/\log(2L) & d=4,\\''').replace(r' c L^d/\log(2L) & d\ge5,',r' c L^d & d\ge5,')
intro=intro.replace('in the indicated dimensions, answering Conjecture 17 there in the negative. Whether the variance divided by the volume tends to zero is a separate question.',r'in dimensions $d\ge4$, answering Conjecture 17 there in the negative. In dimensions $d\ge5$ it also rules out convergence of the ratio to volume to zero. This last question remains undecided here in dimension four. The bound in dimension three is compatible with the conjecture.')
intro=intro.replace('We bound the mean response of this operation from below by a walk Green function.', 'We bound the mean response of this operation from below by a walk Green function. A comparison under an exponential penalty controls the part of that response at sites missed by the drive.')
(p/'lower-intro.tex').write_text(intro)
s=(p/'lower-dec12/lower-tail.tex').read_text()
s=s.replace(r'\section{Application to cube counts}', (p/'lower-penalty.tex').read_text()+ '\n'+r'\section{Application to cube counts}')
s=s[:s.index(r'\subsection{Feeding a distant site}')]+(p/'lower-feed.tex').read_text()+'\n'+s[s.index(r'\subsection{Choosing a test}'):]
s=s[:s.index('Take $A$ so large that')]+r'''Use the drive of Lemma~\ref{le:miss} with $\epsilon=c_0/4$.
Condition on the history through the end of this drive.
If there is a sleeper at $i$, the forced jump experiment uses
fresh instructions. By the legal order in Lemma~\ref{le:mean}
its reward for $v_y$ is bounded in conditional mean by
$R_i^{v_y}(\eta)$. The conditional expected difference of the
tests in \eqref{eq:response}, for the single translate by $y$,
is at most this conditional mean. Indeed conservation gives the
formula \eqref{eq:mean} also conditionally with conditional jump
expectations, and the positive part of the discrete Laplacian
is $v_y$. At a vacancy the difference is zero. Thus
\eqref{eq:coverage} bounds the contribution from $\{n_i=0\}$
to \eqref{eq:response} from above by $c_0/4$, after averaging the
translates. The remaining contribution is at least $c_0/4$.
'''+s[s.index('Apply Lemma~\\ref{le:cov}.'):]
s=s.replace(r'C L^d b_d(L)\log(2L)',r'C L^d b_d(L)').replace(r'{b_d(L)\log(2L)}',r'{b_d(L)}')
s=s[:s.index('The same proof gives $c L^2')]+s[s.index(r'\begin{thebibliography}'):]
(p/'lower-tail.tex').write_text(s)

