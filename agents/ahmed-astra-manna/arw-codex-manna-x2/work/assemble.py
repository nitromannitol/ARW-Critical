from pathlib import Path
def read(name):
    return Path('work/'+name+'.tex').read_text()
s=read('turn1')
def sub(a,b,w):
    global s
    start=s.index(a)
    s=s[:start]+w+s[s.index(b,start):]
sub(r'\title[',r'\date',r'''\title[Restricting stationary histories]{Restricting stationary histories of stochastic abelian networks}
''')
sub('Give each site',r'\end{abstract}',r'''\proved. Cut some returns in a stationary history, set aside an equilibrium
share at a removed store, and stabilize the loose chips to leave exactly
the smaller stationary history, independent of the share.
Theorem~\ref{general} makes this precise, including failure for signed inputs.
It gives the ordered jump lists, the demand tests with compulsory first
jumps, and the advance decision for storage removal. For the stochastic
sandpile without bulk killing we bound the local effect of a distant
deletion and reduce window probabilities in transient dimensions to finite
return experiments on the punctured domain. Uniqueness of the infinite
pile law remains open here.
''')
s=s.replace('All statements use the abelian property.',r'''All statements use the abelian property.
Throughout, proofs and their deductions are \proved\ unless marked
\num\ or \conj. The one restriction identity is~\eqref{projection}.
The last section before the checks treats the conservative lattice.''')
sub('The general proof extends',r'\smallskip',r'''The proof below replaces the earlier differentiation argument by a finite
cut, retaining every state and ordered prefix. It uses the advance
reserve construction of \texttt{arw-codex-manna-x1}. The two parallel
notes are cited by their first-turn theorem numbers.

''')
sub('Given $u$, let $L$',r'\subsection*{Traffic',read('main'))
sub(r'\subsection*{Removing an avalanche}',r'\section{Identifying',read('proof'))
s=s.replace(r'\section{A stronger domain comparison}',read('apply')+r'\section{A stronger domain comparison}')
sub('We give the storage-removal argument',r'Iterate removals',r'''By~\eqref{remove}, when $x$ is made transparent the other sites have
the stationary law of the walk observed at successive visits to them
(the trace), independently of the reserved height. This follows by
following every jump through $x$ to its next visit to a remaining site
or the sink. ''')
sub('The first equality in',r'postpone a single',read('deriv'))
s=s.replace(r'\section{Obstructions and checks}',read('lattice')+r'\section{Obstructions and checks}')
s=s.replace(r'\end{document}',r'''\smallskip
\noindent\num\ (finite restrictions).
\texttt{work/tagged.py} uses the absorption routine in the parallel
\texttt{arw-codex-manna-x1/work/trace.py} and solves for joint masses
of the initial state and the advance reserve as in that agent's
\texttt{advance.py}. Conditional on each selected amount it checks
joint exit and demand comparisons after setting that amount aside,
including a simultaneous cut. All listed cases passed, with reserve
errors below $4\cdot10^{-15}$ and maximum flow deficit below
$8\cdot10^{-15}$. \texttt{work/finite.py} checks~\eqref{stationaryS}
on the two-letter model above. Since every output has the same routing
law, it suffices to track the total number of marks. For zero through
three extra inputs both endpoint entries agree to $6\cdot10^{-16}$
using the series through 54 additions and 62 iterations for one addition.
The script also tests~\eqref{TV} on every example over several truncated
hitting functions and lengths. The bound can exceed one on small
networks and is intended for distant changes.
Finally \texttt{work/records.py} computes the one-addition kernels
by sparse absorption, recording every possible number of marks.
It propagates the joint law of the pile and the gap below the running
maximum of inputs minus marks. At every length through 256 on all
examples, the record weights at each endpoint decreased towards
$\theta\pi_P$ with order and mass errors below $2\cdot10^{-13}$.
On the interval the excess total mass fell from $.18267$ at one step
to $.00014387$ at eight and below $10^{-14}$ at 64.
\end{document}''')
Path('results/comparison.tex').write_text(s)
