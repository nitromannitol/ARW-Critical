from pathlib import Path
import re
base=Path(__file__).resolve().parent
out=base.parent/'results'
def body(stem):
    raw=(out/(stem+'.tex')).read_text()
    x=raw.split(r'\end{abstract}')[1]
    for t in [r'\paragraph{Status.}',r'\paragraph{Scope.}',r'\begin{thebibliography}',r'\end{document}']:x=x.split(t)[0]
    x=re.sub(r'\\(label|ref|eqref)\{',lambda m:m[0]+stem+':',x)
    x=x.replace(r'\section{',r'\subsection{')
    return x.strip()
def old(stem):
    return r'\texttt{'+stem+'.tex}'
def sec(stem):
    return r'Section~\ref{sec:'+stem+r'}'
def block(stem,name,x):
    return r'\section{'+name+r'}\label{sec:'+stem+'}\n'+x+'\n\n'
def lbl(stem,n,eq=False):
    lines=(base/'build'/(stem+'.aux')).read_text()
    r=re.findall(r'\\newlabel\{([^}]+)\}\{\{'+str(n)+r'\}',lines)
    r=[z for z in r if z.startswith('eq:')==eq and not z.startswith('sec:')]
    assert len(r)==1,(stem,n,r)
    return ('\\eqref{' if eq else '\\ref{')+stem+':'+r[0]+'}'
def conv(x):
    for b in ['critical','scale','paths','records','lengths','hyperuniformity']:
        fn=re.escape(old(b))
        x=re.sub(r'(Lemma|Theorem|Proposition|Corollary) (\d+) (of|in) '+fn,lambda m:m[1]+'~'+lbl(b,m[2]),x)
        x=re.sub(fn+r', (Lemma|Theorem|Proposition|Corollary) (\d+)',lambda m:m[1]+'~'+lbl(b,m[2]),x)
        x=re.sub(r'\((\d+)\) (of|in) '+fn,lambda m:lbl(b,m[1],True),x)
        x=x.replace(old(b),sec(b))
    x=x.replace(old('tree'),sec('sampler'))
    x=x.replace(r'\rho_c',r'\rho')
    x=x.replace('in that note','there').replace('of that note','of that section')
    return x
intro=(base/'wired-intro.tex').read_text()
mono=body('monotonicity')
mono=mono.replace(r'\subsection{Statements}',r'\subsection{A finite-network comparison}')
mono=mono.replace('Stationarity in the infinite volume','Stationarity in the infinite volume')
mono=mono[:mono.index(r'\begin{corollary}')]+r"""\begin{proof}[Deduction of Theorem~\ref{intro:limit}]
"""+mono.split(r'\begin{proof}')[1].split(r'\end{proof}')[0]+r"""\end{proof}

Forien """+mono.split('\nForien ')[1]
mono=mono.replace('order in space','order in space')
mono=mono.replace('We use the same argument with a site held as an extra sink.',r"""We use the same argument with a site held as an extra sink.

These observations also verify the sampling assertion for the finite chain. After one addition at each site of any stable configuration, hold one active particle at every vertex and route all excess by compulsory jumps to the sink. The remaining fresh instructions give exactly the law $\pi_V$. The product of the addition operators thus sends every probability measure to $\pi_V$, which by commutation is invariant under every individual addition.""")
mono=block('monotonicity','Domain monotonicity',mono)
sampler=(base/'wired-sampler.tex').read_text()
sc=body('scale')
sc=sc.replace(r'Write $\rho_c$ for the critical density of Hoffman, Johnson and Junge \cite{HJJ}.',r'Recall that $\rho=\pi(\eta_0=1)$.')
sc=sc.replace('The same inequality holds in any local limit along a subsequence of an exhaustion.',r'The same inequality holds under $\pi$.')
sc=sc[:sc.index('We use the finite change')]+sc[sc.index('The general scheme'):]
sc=sc.replace('law. Call this the left law.', 'law. Call this the left law.')
sc=sc.replace(r'\subsection{Returning to the stationary measure}',r'\subsection{Returning to the stationary measure}\label{scale:return}')
sc=sc.replace(r'as in \texttt{boundary.tex}',r'as in Section~\ref{sec:sampler}')
sc=sc[:sc.index('The comparison from')]+r"""Lemma~\ref{sam:restriction} bounds each of the two one-sided events of probability $p$ by $Cn\sqrt p$ uniformly in the ambient domain and in the limit. Given $1/2<\beta'<1$, first use \eqref{scale:eq:count} with any $1/2<\beta<\beta'$. Absorbing the polynomial prefactor into the larger scale gives
\[
 \pi_V\big(\abs{N_I-k_n}> t n^{\beta'}\big)\le C_{\beta'}\ee^{-c_{\beta'}t}
 \qquad (t\ge1),
\]
and the same estimate under $\pi$. Integrating the bound under $\pi$ gives $\abs{k_n-\rho n}\le C_{\beta'}n^{\beta'}$ by translation invariance. This proves Theorem~\ref{scale:th:main} by changing constants and renaming the exponent. Exponents at least one follow as well."""
sc=sc.replace('The general scheme of induction','The general scheme of induction')
sc=sc.replace(r'\subsection{Signed responses and changing the origin of the stacks}',r'\subsection{Signed responses and changing the origin of the stacks}\label{scale:sign}')
sc=block('scale','A first bound for number fluctuations',conv(sc))
cr=body('critical')
cr=cr.replace(r'Use the setting of \texttt{scale.tex} and the left law of Section 2 there.',r'Use the left law of Section~\ref{scale:sign}.')
cr=cr.replace(r'Write $\rho=\rho_c$, the critical density identified in \cite{HJJ}.',r'Keep the density $\rho=\pi(\eta_0=1)$.')
cr=cr.replace(r'under every finite wired law containing $I$, and in every subsequential bulk limit. In particular in each such limit',r'under every finite wired law containing $I$, and under $\pi$. In particular under $\pi$')
cr=cr.replace(r'The reverse comparison of Section 7 of \texttt{scale.tex}',r'The reverse comparison of Section~\ref{scale:return}')
cr=cr.replace(r'The comparison of \texttt{blocks.tex} then bounds the same event anywhere by $Cn$ times the resulting probability to power $1/20$.',r'Applying Lemma~\ref{sam:restriction} separately to the two tails then bounds this event anywhere by $Cn$ times the square root of the resulting probability.')
cr=cr.replace('including passage to subsequential limits by locality','including the assertion for the infinite law')
cr=cr.replace('here, with','here, with')
cr=block('critical','Balanced inputs and a limiting family of responses',conv(cr))
pa=body('paths')
pa=pa.replace(r'Theorem 1, part 1, of \texttt{critical.tex}',r'Theorem~\ref{critical:th:crit}, part 1')
pa=block('paths','Interpolating paths and separation of input ranges',conv(pa))
le=body('lengths')
le=le.replace(r'leading to (6) and Proposition 5',r'leading to \eqref{critical:eq:record} and Proposition 5').replace(r'(6) of that note',r'\eqref{critical:eq:record}')
le=le.replace('(2) there',r'\eqref{critical:eq:err}').replace(r'(7) of that note',r'\eqref{paths:eq:micro}').replace('in (7) comes',r'in \eqref{paths:eq:micro} comes')
le=le.replace(r'Lemmas 2 and 4 of \texttt{critical.tex}',r'Lemmas~\ref{critical:le:box} and \ref{critical:le:UI}')
le=le.replace(r'(1) of \texttt{paths.tex}',r'\eqref{paths:eq:tail}').replace('Theorem 3 of that note',r'Theorem~\ref{paths:th:sep}').replace('bound (7) there',r'bound \eqref{paths:eq:micro}')
le=le.replace('Theorem 4 there',r'Theorem~\ref{paths:th:positive}').replace(r'(8) and (9) of \texttt{critical.tex}',r'\eqref{critical:eq:up} and \eqref{critical:eq:osc}')
le=le.replace('Lemma 2 of that note',r'Lemma~\ref{critical:le:box}')
le=block('lengths','Lengths with positive response fluctuations',conv(le))
recs=body('records')
recs=recs.replace(r'properties of \texttt{paths.tex} and \texttt{lengths.tex}',r'properties of Sections~\ref{sec:paths} and \ref{sec:lengths}')
recs=block('records','Conditional bounds for locations of running maxima',conv(recs))
hy=body('hyperuniformity')
hy=r"""\subsection{The contradiction to be proved}
Recall the contradiction hypothesis in Section~\ref{sec:critical}. The goal is to rule out the limiting family by proving that every response has zero variance at deterministic inputs.
"""+hy[hy.index('We recall some conventions'):]
hy=hy.replace(r'Theorem~\ref{hyperuniformity:th:main}',r'Theorem~\ref{intro:variance}')
hy=block('hyperuniformity','The variance gain',conv(hy))
refs=r"""\begin{thebibliography}{9}
\bibitem{AB} S. Armstrong and A. Bou-Rabee,
\emph{Fluctuation bounds for rotationally invariant first-passage percolation},
\href{https://arxiv.org/abs/2610.42124}{arXiv:2610.42124}.
\bibitem{Forien} N. Forien, \emph{A new proof of superadditivity and of the density conjecture for Activated Random Walks on the line}, \href{https://arxiv.org/abs/2502.02579v2}{arXiv:2502.02579v2}.
\bibitem{LS} L. Levine and V. Silvestri, \emph{Universality conjectures for activated random walk}, Section 4, supplied manuscript.
\end{thebibliography}
\end{document}
"""
text='\n\n'.join([intro,mono,sampler,sc,cr,pa,le,recs,hy,refs])

text=text.replace('of Proposition 5, writing',r'of Proposition~\ref{critical:pr:limit}, writing')
text=text.replace(r'the last section of Section~\ref{sec:sampler}',r'Section~\ref{sam:walk}')
text=text.replace('It is preserved under the following two operations:',r'We use two operations that preserve this property.')
text=text.replace('Every such finite restriction has a transient walk.',r'Every finite restriction of simple random walk on $\Z^d$ has a transient walk since from each vertex there is a path to the sink.')
text=text.replace('the other two functions', 'the two exterior functions')
text=text.replace(r'We use the limiting maps',r'We use the limiting maps')
text=text.replace('The residual responses are at zero on a tree environment', 'The remaining responses are evaluated at zero on a tree environment')
text=text.replace('The first claim','The first claim')
text=text.replace('We give details concerning continuity and the selection of a crossing.',r"""We give details concerning continuity and the selection of a crossing. All fields are specified by countable data. Whenever two disjoint spatial regions are used, their respective collections of all rational subinterval maps are independent by the same argument as for the single maps.""")
text=text.replace('The unnormalized measure in the claim therefore', 'The unnormalized measure in the claim therefore')
text=text.replace(r'We will use sequences of left-law systems',r'We will use sequences of systems under the left law')
text=text.replace('at zero at a rational length', 'at input zero on an interval of rational length')
text=text.replace('with zero comparison centers','with both comparison centers zero')
text=text.replace('This proves the inequality. By', 'This proves the inequality. By')
text=text.replace('Restriction to a fixed block passes to local limits and integration of the tail gives the asserted variance bound, completing the proof.',r"""For clarity, under $\pi$ this yields
\[
 \operatorname{Var}_\pi N_{[1,n]}
 \le \E_\pi\big(N_{[1,n]}-\rho n\big)^2
 \le n^{2\beta}\left(1+2C\int_1^\infty t\exp(-ct)\dd t\right).
\]
Since $2\beta<1$ this proves the asserted power bound and completes the proof.""")
text=text.replace('The convergence to the continuous function is uniform','The convergence to the continuous function is uniform')

(out/'wired.tex').write_text(text)

