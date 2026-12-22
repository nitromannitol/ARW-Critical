from pathlib import Path
s=Path('work/turn4.tex').read_text()
def insert(s,needle,fil):
    assert s.count(needle)==1
    return s.replace(needle,Path('work/'+fil+'.tex').read_text()+'\n'+needle)
s=insert(s,r'\section{Numerical checks}','unify')
s=insert(s,r"\section{Numerical checks}","spine")
s=insert(s,r'\section{Numerical checks}','detours')
s=s.replace('It works for every stored-chip rule.',r'It works for every stored-chip rule. Allowing a store to release all but a random equilibrium share gives the same identity. We characterize the initial randomizations for which it holds in finite stochastic abelian networks.')
s=s.replace('Let $P$ be a transient substochastic',r'For the single identity including a change of storage and general abelian processors, see Section~\ref{sec:unify}, especially \eqref{eq:prepare} and \eqref{eq:tagout}. We start with its ordinary pile form.'+'\n\n'+r'Let $P$ be a transient substochastic',1)
s=s.replace('punctured domain suffices to approximate a local law with uniform error.','punctured domain suffices to approximate a local law with uniform error. For a distant cutoff to change an SSM return, a long path of additional jumps typically needs linearly many arrivals along other edges.')
s=s.replace(r'\end{document}',r'''\subsection*{The reserve and the remaining lists}
\num. In \texttt{work/trim.py} we used the solver for the upper pile,
a reserve kernel obtained from \eqref{eq:prepare} (the linear program
and loop simulation adapt x1's \texttt{combined.py}), and the full lists
with the reserve walks removed first. We tested each cell of the reserve,
the remaining pile and a coin of conditional bias $t^{\sum_i |L'_i|}$,
$t=.91$. At a given pile $y$ on the base, with zero supply, the predicted
bias averaged over its lists is
\[
 \frac{\det(I-Q)}{\det(I-tQ)}
 \prod_i[t(I-tQ)^{-1}(I-Q)\1]_i^{y_i}
\]
by the walk and loop generating functions. We used the first excluded
site as the store, or the last site for an edge change, and cut the
rows in the smaller set to the indicated submatrix. The reference pile
law uses the trace through the transparent site, obtained by summing
the independent walks there. Over 17 examples including the supplied
tests and the nested replacements, 15,000 trials each, the largest
absolute cell error was $0.007285$ rounded up. The largest error
divided by the binomial standard error plus $1/15000$ was below $2.53$.
\end{document}''')
s=insert(s,r'\end{document}','spatialtests')
Path('results/feedback.tex').write_text(s)
