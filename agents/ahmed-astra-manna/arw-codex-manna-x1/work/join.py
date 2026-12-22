from pathlib import Path
read=lambda s: Path('work/'+s+'.tex').read_text()
t=read('turn1')
pre=t[:t.index('\\title')]
a=t[t.index('\\section{The comparison}'):t.index('\\section{Observable forms}')]
a=a.replace(r'\section{The comparison}',r'\section{Choosing the reserve before any jumps}\label{stopping}').replace('Unless explicitly marked otherwise, results in Sections 1--5 are \\proved. ', '')
a=a.replace(r'\section{Proof by stopping at a height}', r'''This proves the fresh part of Theorem~\ref{unified} once we give the
kernel. We give the details for piles, then specify the general case.''')
a=a.replace(r'\paragraph{Generality.}',r'''\paragraph{Generality.}
In Section~\ref{master} suppress the storage coordinate and return all
its arrivals unchanged. Conditional on its label the remaining open
processors still have irreducible average. The feedback still has matrix
$WR$, since the isolated mean emission is one. The held experiment
only deletes returns, so both experiments terminate by the drift bound.
An emission of type $l$ in the transparent system routes either to
death or to one input. Thus it preserves stationarity. Insertion is
invariant under further input by exactly the postponement argument
above. All unused transitions are fresh conditional on current state.
This proves the assertion about $U$ for the network of Theorem~\ref{unified}.

\smallskip''')
b=t[t.index('\\section{Observable forms}'):t.index('\\paragraph{Proof for storage removal.}')]
b=b.replace('\\section{Ordinary enlargements and exits}',r'\section{Ordinary enlargements and exits}\label{ordinary}')
b+=r'''For $d$ holes at $x$ success is precisely the event of at least $d$
hits, since a walk can fill at most one. Apply Section~\ref{holes}
with these holes, credits $c$ at $x$ and full credits elsewhere.
Use its independent extra chips on $W$. This proves \eqref{hits}.

'''
c=t[t.index('\\subsection*{Covariances}'):t.index('\\section{Numerical tests and scope}')]
c=c.replace(r'\section{What fails, with exact checks}',r'\section{What fails, with exact checks}\label{bad}')
d=t[t.index('\\section{Numerical tests and scope}'):]
d=d.replace('input failure see Section 2.',r'input failure see Section~\ref{stopping}.').replace('Sections 4 and 5',r'Sections~\ref{ordinary} and~\ref{bad}')
d=d.replace('\\paragraph{Dependencies and open questions.}',r'''\paragraph{Testing the combined law.}
\proved. For one return column as in Section~\ref{cutproof}, write
$F_r=[s^r]F^{e_j}(s)$, $A=A_{R,j}$. An equivalent state check for
the crossing calculation is
\[
  \pi_Q\left(I-\sum_{r\ge1} F_r\sum_{k=0}^{r-1}A^k\right)
       = (D_R/D_Q)\pi_R .
\]
Indeed $A=\sum F_r A^r$ by postponing restored marks. Multiplication
on the right by $I-A$ gives zero. For a different input $i$, this
argument needs invariance under $A_{R,i}$ as well. Put
$L_j=\sum_{r\ge1}F_r\sum_{k<r}A^k$ and define $L_i$ using the
marked $i$ addition and the same powers of $A$. Commutation of the
marked $R$ additions, or the following direct argument, gives the
needed invariance. With $F_i(s)$ the $Q$ additions, write
$M_i(s)=\sum_r [s^r]F_i(s)\sum_{k<r}s^{r-1-k} A^k$. Thus
$F_i(s)=A_{R,i}+M_i(s)(sI-A)$.
Expand $F_i(s)F_j(s)=F_j(s)F_i(s)$, use commutation of the
$A_{R,i}$, and cancel the common right factor $sI-A$ for $s<1$
close enough to one. This yields
$F_i(s)M_j(s)+M_i(s)A=F_j(s)M_i(s)+M_j(s)A_{R,i}$.
Let $s\uparrow1$ and multiply by $\pi_Q$. Since
$\pi_Q L_i(I-A)=\pi_Q(I-A_{R,i})$, it follows that
$\pi_Q(I-L_j)(I-A_{R,i})=0$. The mass is $1-\E_{\pi_Q}X=D_R/D_Q$,
as required. All series here converge by exponential avalanche tails.

\numer. \texttt{work/finite.py} checks this finite identity state by
state on every row of the table, each affected edge separately, and
a one-site self-loop. The maximum residual was below $1.1\cdot10^{-15}$.
\texttt{work/cut.py} checks the first variation at the midpoint,
including the terminal state, with error below $4\cdot10^{-9}$ after
multiplying by the discard probability. Both use
\texttt{arw-codex-manna/work/backward.py} for grouped topplings
and Fable's absorption solver for ARW.
\texttt{work/window.py} uses 3200 trials per case. At cyclic thresholds
the first 200 trials also checked the even or multiple-of-$k$ test
against replay and the first 50 checked all phases. On the length-eight
interval for $T=\{0,6\}$ the no-witness frequency was $.369375$
against $.376502$ from the stationary solver. The repeated-query
checks passed. For ARW the test instead used random height transitions
and the necessary condition at the full transparent counts.
The one-coordinate and full exterior total variation bounds of
\eqref{spatial} passed for removal of each individual site in
\texttt{work/sparse.py}. These experiments test finite formulas only.

\paragraph{Dependencies and open questions.}''')
Path('work/initial-draft.tex').write_text(pre+read('front')+a+read('holes')+b+c+read('limit')+d)
