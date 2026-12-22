p='results/property.tex'
s=open('work/property-first.tex').read()
s=s.replace(r'\newtheorem{theorem}',r'\theoremstyle{definition}'+'\n'+r'\newtheorem{theorem}')
s=s.replace('A stationary history of\nsupply $b\\ge0$ consists of', 'For an integer supply $b\\ge0$, a stationary history consists of')
s=s.replace('Equivalently use independent walks and a loop soup, as explained below.',r'Equivalently, use independent walks and a loop soup as in Section~\ref{walks}.')
s=s.replace(r'\begin{tikzpicture}',r'\vspace{2pt}\begin{tikzpicture}').replace('\\end{tikzpicture}\n','\\end{tikzpicture}\\par\\vspace{5pt}\n')
s=s.replace('Use row laws. An input letter', 'Write laws as rows and counts and means as columns. An input letter')
s=s.replace('The uniform average $\\bar K$ of the $n$ open kernels', 'With returns suppressed, the uniform average $\\bar K$ of the $n$ kernels')
s=s.replace('At signed supply $a$', 'At signed integer supply $a$')
s=s.replace('Prescribed','Prescribed')
s=s.replace('The stopped martingale inequality gives exponential\ntails at fixed input.',r'''By Azuma's inequality applied up to exhaustion or step $k$,
the chance of lasting $k$ steps decays exponentially at fixed input.''')
s=s.replace(r'''For the first equality, of the prescribed $w+d$ steps with $d$ marks,
serve $w$ and its descendants first, returning their marks.''',r'''For the first equality prescribe $w+d$ steps with $d$ marks.
Serve $w$ and its descendants first, returning their marks.''')
s=s.replace('The remainder has as many steps of each\ntype as marks.',r'''This first part is an ordinary $P$ stabilization by
postponement. The remainder has as many steps of each type as marks.''')
s=s.replace('these lists are popped, the independent next arrows are acyclic with probability', 'these lists are popped, the independent next arrows are acyclic with probability')
s=s.replace('including exits on compulsory jumps. Otherwise record', 'including exits on compulsory jumps. Otherwise record')
s=s.replace('vector. Write $T_{P,f,a}',r'''vector. Order successful outcomes coordinatewise. Write $T_{P,f,a}''')
s=s.replace('the assertion on page one with all stores retained.',r'''the assertion on page one with all stores retained. For an induced domain
pad its matrix by isolated sites, use zero supply there and discard their
rows. No jumps connect those rows to the smaller domain.''')
s=s.replace('On the first part insert one sleeper in the upper pile.', 'On the first part insert one sleeper in the upper pile.')
s=s.replace(r'''Fix $P$ and abbreviate $A_i=A^P_{e_i}$,
$k_i=1-\sum_jP_{ij}$ and $B_i=k_i I+\sum_jP_{ij}A_j$.''',r'''Fix $P$ and set $A_i=A^P_{e_i}$, $k_i=1-\sum_jP_{ij}$.
Let $R_i=k_i I+\sum_jP_{ij}A_j$ send a chip on a forced jump,
and let $F_i$ insert a sleeper at a vacant $i$.''')
s=s.replace(r''' A_i^2=A_iB_i,\qquad A_i=s_iF_i+q_iB_i\quad\text{on rows vacant at }i
 \ \text{for the second equality},
\end{equation}
where $F_i$ puts a sleeper at $i$. The first identity sends one
compulsory jump and processes the rest in either order.''',r''' A_i^2=A_i R_i,\qquad
 \delta_S A_i=\delta_S(s_i F_i+q_i R_i)\quad(i\notin S).
\end{equation}
Indeed $\delta_{S\cup\{i\}}A_i=\delta_S A_i R_i$ for $i\notin S$
by the extra compulsory jump. Applying $A_i$ to the second formula
and commuting it with $R_i$ proves the first on vacant rows,
then the same extra jump proves it on occupied rows.''')
a,b=s.split(r'\section{Activated random walk}')
s=a+r'\section{Activated random walk}'+b.replace('B_i','R_i')
s=s.replace(r'''\eqref{feedback} has a final factor $A_i$, since at least one chip''',r'''\eqref{feedback} has a final factor $A_i$, since at least one chip''')
s=s.replace(r'''The proposed stronger inequality (M) asks for $G_Q^{\mathsf T}d\ge0$.''',r'''The proposed inequality (M) uses the smaller walk on both means and asks
for $G_Q^{\mathsf T}d\ge0$.''')
s=s.replace('the three-site $Q$ above','the three-site $Q$ from the example with $a=1/8$')
s=s.replace(r'$R_i+d-c_i(d)\ge d$',r'$B_i+d-c_i(d)\ge d$')
s=s.replace(r'''x2 (\texttt{comparison.tex}, Theorems 1 and 3).''',r'''x2 (\texttt{comparison.tex}, Theorems 1 and 3 and Corollary 5).''')
open(p,'w').write(s)
