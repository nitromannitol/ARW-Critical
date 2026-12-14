from pathlib import Path
import re
old=Path('obj/body5')
files=sorted(old.glob('[0-9][0-9]-*.tex'))
s={int(f.name[:2]):f.read_text() for f in files}
def change(n,a,b):
    if a not in s[n]:print('miss',n,a)
    s[n]=s[n].replace(a,b)
def many(n,lines):
    for x in lines.strip().splitlines(): change(n,*x.split('||'))
many(1,r"""
the critical density for the system started with all particles active and one,||the critical density for the system started with all particles active and~$1$,
the fixed parameters of the estimate.||the fixed parameters of the estimate. We write functions on sites, kernels and measures as real arrays indexed by the indicated lattice or torus, and use counting measure for all their norms. Positive and negative parts are taken pointwise.
""")
many(2,r"""
Let~$\lambda>0$. There exist||Let~$\lambda>0$. Then there exist
$. There is a nonnegative measure~$L$ on~$\T^2$||$. Then there is a nonnegative measure~$L$ on~$\T^2$
""")
many(3,r"""
Under~\eqref{eq:criterion}, there is a nonnegative measure~$\Lambda$||Assume~\eqref{eq:criterion}. Then there is a nonnegative measure~$\Lambda$ on~$\T$
Suppose~\eqref{eq:criterion} holds on~$[\nf{s}{2},r]$ with~$r\leq\rho_+$. For sufficiently large~$D$ and all~$\rho$ in this interval,||Let~$\nf{s}{2}\leq r\leq\rho_+$ and assume~\eqref{eq:criterion} on~$[\nf{s}{2},r]$. Then for sufficiently large~$D$ and all~$\rho$ in this interval,
\chi'(\rho)\geq c\chi(\rho)^2||\chi'(\rho)\geq c\chi^2(\rho)
Assume~\eqref{eq:criterion} throughout~$[\nf{s}{2},\rho]$ with~$\rho\leq\rho_+$ and write~$m\coloneqq\chi(\rho)$. There exist~$c,C>0$ and~$m_0<\infty$, depending only on~$\lambda$ and the constant in~\eqref{eq:criterion},||Let~$\nf{s}{2}\leq\rho\leq\rho_+$ and assume~\eqref{eq:criterion} throughout~$[\nf{s}{2},\rho]$ with constant~$C_0$. Write~$m\coloneqq\chi(\rho)$. Then there exist~$c(\lambda,C_0),C(\lambda,C_0)>0$ and~$m_0(\lambda,C_0)<\infty$
""")
many(4,r"""
There are constants~$b,\eta,a_1,a_2>0$ and~$A,M<\infty$ depending only on~$\lambda$ and the constant in~\eqref{eq:criterion} with the following property for sufficiently large~$D,m$.||Let~$C_0$ be the constant in~\eqref{eq:criterion}. Then there are positive constants~$b,\eta,a_1,a_2,A,M$ depending only on~$(\lambda,C_0)$ with the following property for sufficiently large~$D,m$.
""")
many(5,r"""
For every sufficiently large~$D$ and all~$\nf{s}{2}\leq\rho\leq\rho_-$, the process on the torus has||Let~$\nf{s}{2}\leq\rho\leq\rho_-$ and~$n\geq2D$ be an integer. Then for sufficiently large~$D$, in the process on the torus,
\exp(-\frac{c(\lambda)n}{D^2})||\exp(-\frac{c(\lambda)n}{D^2})\,.
Fix a positive integer~$j$. Suppose for some fixed~$A$||Let~$j$ be a positive integer. Suppose for some fixed~$A,C>0$
""")
change(5,'for every integer~$n\\geq 2D$.\n','')
change(5,r'Let~$\nf{s}{2}\leq\rho\leq\rho_-$ and~$n\geq2D$ be',r'Let~$\nf{s}{2}\leq\rho\leq\rho_-$. Let~$n\geq2D$ be')
many(6,r"""
Under the assumptions of this section without additional absorption,||Assume the conditions of this section without additional absorption. Then
probability at most||probability at most
""")
many(7,r"""
Fix positive integers~$\ell,j$. Under the assumptions of Section~\ref{sec:chains} and~\eqref{eq:temp}, for||Let~$\ell,j$ be positive integers. Assume the conditions of Section~\ref{sec:chains} and~\eqref{eq:temp}. Then for
""")
many(8,r"""
For every fixed integer~$m\geq2$, for sufficiently large~$d,N$ and for~$(1-t)^{-1}\leq 2\log N$,||Let~$m\geq2$ be an integer, let~$Q$ satisfy~\eqref{eq:walk} and assume~$0\leq t<1$ with~$(1-t)^{-1}\leq 2\log N$. Then for sufficiently large~$d,N$,
For every invariant real kernel~$K$ of mass zero and~$0\leq t<1$,||Let~$K$ be an invariant real kernel of mass zero, let~$Q$ satisfy~\eqref{eq:walk} and let~$0\leq t<1$. Then
If also~$\sum_x |x|_2^2 K(x)=0$ with shortest coordinate representatives, then||If also~$\sum_x |x|_2^2 K(x)=0$ with shortest coordinate representatives, then for every~$v>0$,
""")
many(9,r"""
Under these assumptions for all integers~$n,h\geq0$ and~$1\leq j\leq p$,||Let~$n,h,j$ be integers with~$n,h\geq0$ and~$1\leq j\leq p$. Under the assumptions of this section we have
For every fixed positive integer~$k$, under the above assumptions with~$p$ sufficiently large depending on~$k,\lambda$,||Let~$k$ be a positive integer and assume the conditions of this section with~$p$ sufficiently large in terms of~$k,\lambda$. Then
\ \ell\geq1\,,\ j_i\geq1\,,\ \sum_{i=1}^\ell j_i||\ell\geq1\,,\quad j_i\geq1\,,\quad \sum_{i=1}^\ell j_i
For every fixed integer~$k\geq1$, taking~$p$ sufficiently large in terms of~$k,\lambda$, for~$h\geq1$ and uniformly in~$F,o$,||Let~$k\geq1$ be a fixed integer and~$h\geq1$. Then for~$p$ sufficiently large in terms of~$k,\lambda$ and uniformly over~$F$ and~$o\notin F$,
""")
many(10,r"""
For~$e^{-1}\leq z\leq1$ there are nonnegative kernels~$K_{z,v}$ of mass bounded by~$C$||Let~$e^{-1}\leq z\leq1$. Then there are nonnegative kernels~$K_{z,v}$ on~$\T$ with mass bounded by~$C$ uniformly in~$v\geq0$
for some~$v>0$, the same integration||for some~$v>0$, then the same integration
Fix positive integers~$k,m$ and take~$p$ sufficiently large depending on~$k,m,\lambda$. For every integer~$h\geq2k$||Let~$k,m$ be positive integers and take~$p$ sufficiently large in terms of~$k,m,\lambda$. Then for every integer~$h\geq2k$
They do not require any spatial regularity of~$F$.||The bounds are uniform over all absorbing sets~$F$.
Fix~$A>0$ and~$B_0>0$. Take~$p$ sufficiently large depending on~$A,B_0,\lambda$.||Let~$A,B_0>0$ and take~$p$ sufficiently large in terms of~$A,B_0,\lambda$. Then the following statements hold.
B_0||A_1
""")
change(25,r'so a fixed~$B_0$ in that lemma suffices.',r'so a fixed~$A_1$ in that lemma suffices.')
many(11,r"""
With~$d_i$ of~\eqref{eq:weakcost} we have||Let~$A$ be a set of nonabsorbing sites and~$i\notin A$ another nonabsorbing site. Let~$f$ be a real function of the bits off~$A\cup\{i\}$ and take~$d_i$ from~\eqref{eq:weakcost}. Then
Under~\eqref{eq:hyp}, for every fixed~$A>0$ and sufficiently large fixed~$h=h(A)$,||Let~$A>0$ and assume~\eqref{eq:hyp}. Then for each sufficiently large fixed~$h=h(A)$,
""")
many(12,r"""
the fixed parameters below. For all sufficiently||the fixed parameters below. Then for all sufficiently
For all such~$w$ we have||For every~$w\colon\T\to[0,\infty)$ we have
Fix an integer~$q\geq5$. Under~\eqref{eq:hyp} with~$p$ sufficiently large depending on~$q,\lambda$, for all||Let~$q\geq5$ be an integer. Assume~\eqref{eq:hyp} with~$p$ sufficiently large in terms of~$q,\lambda$. Then for all
there is a scalar~$c_1$ depending only on~$q,\lambda,\rho,d$ with~$|c_1|\leq C\tau^2$ such that||there are a scalar~$c_1(q,\lambda,\rho,d)$ with~$|c_1|\leq C\tau^2$ and constants~$c(q,\lambda),C(q,\lambda)>0$ such that
The constants depend only on~$q,\lambda$. The bounds||The bounds
""")
many(14,r"""
Fix~$\ell$ and~$A>0$. Let~$f\geq0$ and~$m\geq D$. For~$w\coloneqq H_m*f$ there is~$r\geq0$ with~$\norm r_1\leq C_{\ell,A}\tau^A M_f$||Let~$\ell$ be a positive integer and~$A>0$. Let~$f\colon\T\to[0,\infty)$ and~$m\geq D$. Set~$w\coloneqq H_m*f$. Then there is~$r\colon\T\to[0,\infty)$ with~$\norm r_1\leq C(\ell,A)\tau^A M_f$
""")
many(19,r"""
Fix positive integers~$k,r$ and~$M>0$. For sufficiently large fixed~$h$ depending on~$k,r,M,\lambda$, and then sufficiently large~$p,d,N$,||Let~$k,r$ be positive integers and~$M>0$. Then for sufficiently large fixed~$h$ in terms of~$k,r,M,\lambda$, followed by sufficiently large~$p,d,N$,
""")
many(20,r"""
Fix positive integers~$m,k$, a number~$a_1\geq0$ and~$M>0$. Define||Let~$m,k$ be positive integers, let~$a_1\geq0$ and~$M>0$, and define
For sufficiently large~$h$ depending on these choices and~$q,\lambda$,||Then for sufficiently large~$h$ in terms of these choices and~$q,\lambda$,
""")
many(21,r"""
Fix integers~$\ell,k\geq1$ and~$A,M>0$. Use sufficiently large generation cutoff and moments as in Lemma~\ref{le:charges}. There are||Let~$\ell,k\geq1$ be integers and~$A,M>0$. Use a sufficiently large generation cutoff and sufficiently many moments as in Lemma~\ref{le:charges}. Then there are
""")
many(23,r"""
Fix~$0<\eta<10^{-4}$. There is~$C_4\geq1$ depending only on~$r_0,c_0,C_2,a_0$, and one can take~$L$ sufficiently large in terms of these constants and~$\eta$ before choosing~$C_3$.||Let~$0<\eta<10^{-4}$. There is~$C_4(r_0,c_0,C_2,a_0)\geq1$ and we can take~$L$ sufficiently large in terms of these parameters and~$\eta$ before choosing~$C_3$.
\ \max_{v'<v}||\max_{v'<v}
U^{-1},\,b_e||U^{-1},b_e
or satisfies one of the following:||or satisfies one of the following two conditions.
""")
many(31,r"""
There exist~$H_*<\infty$ and~$C<\infty$ depending only on~$p,\lambda$ such||There exist~$H_*(p,\lambda)<\infty$ and~$C(p,\lambda)<\infty$ such
\right\rceil .||\right\rceil\,.
""")
for n,label in [(16,'stateeq'),(31,'smallfloor')]:
    match=re.search(r'\\begin\{align\}((?:(?!\\end\{align\}).)*?)\\label\{eq:'+label+r'\}\s*\\end\{align\}',s[n],re.S)
    eq=re.sub(r'\\hspace\{\d+mm\}','',match.group(1).replace('&','').replace(r'\notag',''))
    change(n,match.group(0),r'\begin{multline}\label{eq:'+label+'}'+eq+'\n'+r'\end{multline}')
for f in files:
    n=int(f.name[:2])
    def punct(m):
        st=m[0]
        return re.sub(r'(?<=[^\s,])([.,])(?=(?:\\(?:notag|label\{[^}]*\}))*(?:\\\\)?\s*(?:\n\\end|\n))',r'\\,\1',st)
    s[n]=re.sub(r'\\begin\{((?:align|equation|multline)\*?)\}(.*?)\\end\{\1\}',punct,s[n],flags=re.S)
    Path(f.name).write_text(s[n])

