from pathlib import Path
s=Path("results/transient.tex").read_text()
def sub(a,b):
    global s
    assert a in s,a
    s=s.replace(a,b)
def span(a,b,v):
    global s
    i=s.index(a)
    j=s.index(b,i+len(a))
    s=s[:i]+v+s[j:]
sub(r'd\ge11',r'd\ge9')
span('For fixed dimension, a straight','\\section{Finite systems',r'''For fixed dimension a straight piece of walk with
prescribed directions of earlier sends has positive probability
and can give such a cut. To average the remaining errors we vary
all the exterior rows together. Reversing the walks that lead
to marks gives a sum weighted by the reciprocal of the number
of visits to the exterior. This leaves only a logarithmic cost
per range of times. The argument uses summable intersection
estimates in $d\ge9$. It gives no conclusion here about smaller
dimensions.

''')
sub('''is the stored-chip model in the question.''','''is the stored-chip model.''')
sub('''on $b_*$. Constants may also depend on the fixed dimension, and are uniform over stores with this bound. Other estimates
with a subscript $d$ may depend on the dimension.''','''on $b_*$ and on the fixed dimension, and are uniform over stores with this bound.''')
sub('''We will use
\\begin{equation}\\label{cutmgf}''','''We will use
\\begin{equation}\\label{cutmgf}''')
sub(r'''We also use, at all single sites $y$,
\begin{equation}\label{mgf}
                   \E e^{c N_y(e_i)}\le C
\end{equation}''',r'''We also use, for all sites $y$ and deterministic inputs $a$,
\begin{equation}\label{mgf}
                 \E e^{c N_y(a)}\le \exp(C(aG)_y)
\end{equation}''')
sub(r'''large and apply \eqref{brw}. This proves \eqref{mgf}.''',r'''large and apply \eqref{brw}, multiplying the branching
bounds $1+v_i\le\exp(2t g_i)$ over the initial particles.
This proves \eqref{mgf}.''')
sub(r'''Write $r=|i-z|$ and assume $|j-i|=1$. We need only large
$r$.''',r'''Take $r\le |j-z|<2r$ and assume $|j-i|=1$. We need only
large $r$. The variable $r$ will range over powers of two.''')
span(r'\begin{lemma}\label{walkavg}',r'\subsection*{Meetings for',r'''Let $\mathcal A$ be the event that $T>N$ and $|X_s-i|\le r/4$
through time $N$. Its complement has mass smaller than every
inverse power of $r$ on the part under consideration. Indeed
we can bound walk weights by those of the free walk starting at
$i$ with endpoint $z$, summed over all times. Leaving this ball
by time $N$ has probability at most $C e^{-c r^{.02}}$ by
Hoeffding's inequality, and continuations from the first exit
are summed by a bounded Green function. A visit to $z$ by time
$N$ also requires this exit. Define
\begin{equation}\label{errors}
 \mathcal C=\{\text{some pair in \eqref{Lambda} has distance }
               <r^{.2}\},\qquad
 \Delta=\one_{\mathcal C}+\min(1,\Lambda).
\end{equation}
We will control this error when summing over the changing
edges at the end of the proof.

''')
span('In addition to $\\mathcal A$','For each such time the',r'''For now assume $\mathcal A$, $\mathcal C^c$ and
$\Lambda\le B^{-3}$. Take a walk with at least $p_0 M/2$
regular times. ''')
s=s[:s.index(r'\section{Summable variation and the limit}')]
e=Path("work/extsign.tex").read_text()
t=Path("results/transient.tex").read_text()
e+=t[t.index('Take $k=\\lceil 2\\log r'):t.index('All these conditional bounds are uniform')]
e=e.replace('failure of \\eqref{success} on this event','failure of \\eqref{success} on this event')
s+=e+Path('work/extproof.tex').read_text()
Path("results/exterior.tex").write_text(s)
sub('''We can therefore bound the mass
of failure of \\eqref{success} on this event by $.98^{-k}$
times the mass of failure with all $k$ passing.''',r'''We can therefore bound the integral of the absolute integrand
on failure of \eqref{success} on this event by $.98^{-k}$
times that integral on failure with all $k$ passing. Here the
original integrand does not depend on this auxiliary sampling.''')
Path("results/exterior.tex").write_text(s)
sub(r'P_u',r'\widehat P_u')
sub('''$120\\cdot .02+2-d/2<0$.''',r'''$120\cdot .02+2-d/2\le-.1$.''')
sub('''formula for $p_s$. Both bounds tend to zero for $d\\ge9$.''',r'''formula for $p_s$. Both bounds tend to zero for $d\ge9$.
In the last term the resulting power of $L$ is at most
$2.08+5(4+.02-9/2)=-.32$.''')
sub(r'''We can first fix''',r'''We can first fix''') if 'We can first fix' in s else None
sub('''These are positive. Use the common''','''These counts are positive. Use the common''')
sub('''For $m\\le h=\\lceil r^{2.2}\\rceil$''',r'''For $m\le h=\lceil r^{2.2}\rceil$''')
Path("results/exterior.tex").write_text(s)
