from pathlib import Path
import re
edits=r'''
01|and $\E B^p|and~$\E B^p
01|law, we would|law, then we would
01|In the second open problem on page~517, \citet{Rol} asked|\citet[second open problem on page~517]{Rol} asked
02|The resulting bound on event rates precludes explosion.|Let~$T_j$ be the time of the~$j$th instruction, set to infinity upon earlier termination. The rate before instruction~$j$ is at most~$(1+\lambda)j$, so conditioning at successive instruction times gives~$\E_\rho e^{-(1+\lambda)T_j}\leq\prod_{k=1}^j\nf{k}{k+1}=\nf{1}{j+1}$. Thus there is no explosion.
03|with~$N\geq m^{10}$, $\log N>m$ and~$\rho_N\leq\rho_\infty+\nf{\eps}{2}$|large enough that~$N\geq m^{10}$ and~$\log N>m$, with~$\rho_N\leq\rho_\infty+\nf{\eps}{2}$
03|We show that the three bounds in~\eqref{eq:criterion} force the mean range to grow at least quadratically in the mean range per unit increase in density.|We show that under~\eqref{eq:criterion} the derivative of the mean range in density is bounded below by a constant times the square of the mean range.
03|we call~$\av{f}{F*f}$ its energy.|we use the \textbf{energy}~$\av{f}{F*f}$.
04|If it gets an additional sleeper, prepend|If it gets an additional sleeper, then prepend
04|If the exposure would exceed an allowance, stop|If the exposure would exceed an allowance, then stop
04|$c_0\nf{m}{2}$|$\nf{c_0m}{2}$
06|Assume in this section that~$\nf{s}{2}\leq\rho\leq\rho_+$, $\chi\leq\log N$ and~$\E B^p\leq2$, with~$p$ sufficiently large for the fixed powers used.|Let~$\nf{s}{2}\leq\rho\leq\rho_+$. Assume~$\chi\leq\log N$ and~$\E B^p\leq2$ with~$p$ sufficiently large for the fixed powers used.
07|variables of weight~$f$, color|variables of weight~$f$, then color
10|On~$r<|x|\leq2r$ for~$1\leq r\leq N^{\nf{1}{4}}$,|Let~$1\leq r\leq N^{\nf{1}{4}}$. Then there are nonnegative kernels~$L,E$ with~$\supp L\subset\{|x|\leq4r\}$ satisfying~$\norm L_1\leq C_A r^3$ and~$\norm E_1\leq C_A r^{-A}$ such that, for~$r<|x|\leq2r$,
10|+E(x)\,,|+E(x)\,.
10|where~$L,E$ are nonnegative, $\supp L\subset\{|x|\leq4r\}$, $\norm L_1\leq C_A r^3$ and~$\norm E_1\leq C_A r^{-A}$.|
10|If~$S\geq1$ and~$\chi\leq S^{B_0}$, then for~$|x-o|>\nf{1}{2} S^6$,|Let~$S\geq1$ and assume~$\chi\leq S^{B_0}$. Then there are nonnegative kernels~$L,E$ independent of~$F,o$ with~$\supp L\subset\{|x|\leq S^5\}$ satisfying~$\norm L_1\leq C_{A,B_0}$ and~$\norm E_1\leq C_{A,B_0} S^{-A}$ such that, for~$|x-o|>\nf{1}{2} S^6$,
10|+E(x-o)\,,|+E(x-o)\,.
10|where~$L,E$ are nonnegative and independent of~$F,o$, $\supp L\subset\{|x|\leq S^5\}$, $\norm L_1\leq C_{A,B_0}$ and~$\norm E_1\leq C_{A,B_0} S^{-A}$.|
11|departure still allowed, decide|departure still allowed, then decide
12|take radius~$k^2$, $K=2k$|take radius~$k^2$ with~$K=2k$
12|with radius~$D^{C'}$, $K=|with radius~$D^{C'}$ and bound~$K=
12|with radius~$t^{C_0}$, $K=|with radius~$t^{C_0}$ and bound~$K=
12|is at most~$K$, the incoming jumps through any inner boundary site number at most~$DK$|is at most~$K$, then each inner boundary site receives at most~$DK$ jumps from outside
12|greater than~$e^{-D^6}$, condition on it.|greater than~$e^{-D^6}$, then condition on it.
12|let~$M_w=\norm w_1$, $m_w=\norm w_\infty$ and|let~$M_w\coloneqq\norm w_1$ and~$m_w\coloneqq\norm w_\infty$. Define
12|Let~$h(m)=\mathsf G(m)-c_1\mathsf V(m)$, $b_f(m)=\av w\alpha$ and~$E_0=|Let~$h(m)\coloneqq\mathsf G(m)-c_1\mathsf V(m)$ and~$b_f(m)\coloneqq\av w\alpha$. Let~$E_0\coloneqq
13|If retentions are changed, couple|If retentions are changed, then couple
13|If~$|v-i|\geq2$ the second walk kernel|If~$|v-i|\geq2$, then the second walk kernel
13|if the centered bit at~$v$ is selected, the only|if the centered bit at~$v$ is selected, then the only
14|If~$w=H_m*f$, $f\geq0$ and~$m\geq D$, there is|Let~$f\geq0$ and~$m\geq D$. For~$w\coloneqq H_m*f$ there is
14|If no return has occurred, write|If no return has occurred, then write
14|If there was already a return the increment|If there was already a return, then the increment
14|If~$K_i<j$, the bound|If~$K_i<j$, then the bound
15|$\vartheta=1-\nf{1}{N}$, $\Q=\P$ and~$w=1$|$\vartheta=1-\nf{1}{N}$ and~$\Q=\P$ with~$w=1$
15|including a pending first target, one|including a pending first target, then one
15|If~$z$ is undiscovered, a first|If~$z$ is undiscovered, then a first
15|If~$J_i\geq K-\ell_0$, at least|If~$J_i\geq K-\ell_0$, then at least
16|If produced between stages it is|If produced between stages, then it is
16|$\ell<H$ internal edges, their first|$\ell<H$ internal edges, then their first
16|$2n+2$ bridges, one arm|$2n+2$ bridges, then one arm
16|$\ell$ internal edges use|$\ell$ internal edges, then use
17|If delivered to a fresh site it initiates|If delivered to a fresh site, then it initiates
17|If delivered to an old site process|If delivered to an old site, then process
17|Write~$o_j$ for the starting site of trial~$j$, $F_j$ for its absorption set and~$V_j$ for|Let~$o_j$ be the starting site of trial~$j$ and let~$F_j$ be its absorption set. Write~$V_j$ for
17|We have~$\kappa\leq 2t^{-6b-10}$, $\mathsf B\leq1$ and~$\mathsf V\leq1$.|We have~$\kappa\leq 2t^{-6b-10}$. Both~$\mathsf B$ and~$\mathsf V$ are at most one.
17|Here we used~\eqref{eq:largeflow} to bound the derivative of~$\mathsf G$. The integrating factor from~$t$ is at most|Here we used~\eqref{eq:largeflow} for the derivative of~$\mathsf G$. Starting the integration at~$t$ gives an integrating factor bounded by
18|If the old multiplier is zero this proves|If the old multiplier is zero, then this proves
18|If~$i\in\Delta$, the entire|If~$i\in\Delta$, then the entire
18|If stopped at the proposal bound, both|If stopped at the proposal bound, then both
19|is not the initial component, retain|is not the initial component, then retain
19|lies on~$\Gamma$, display it|lies on~$\Gamma$, then display it
21|at most~$\exp(-t^{\gamma_1})$, $\gamma_1>\gamma_0$, even|at most~$\exp(-t^{\gamma_1})$ for some~$\gamma_1>\gamma_0$, even
21|By distinctness of~$o_j$, $\sum_j|Since the starts are distinct, we have~$\sum_j
22|has probability at most~$e^{-\ell}$, use|has probability at most~$e^{-\ell}$, then use
23|$m=2^j m_*$, $j\geq0$|$m=2^j m_*$ with~$j\geq0$
23|at most~$4m$, $m\geq\mu_0$|at most~$4m$ with~$m\geq\mu_0$
23|If~$q_v<f(x_v)$, at least|If~$q_v<f(x_v)$, then at least
23|does not end the path, take|does not end the path, then take
23|still needs its ball, include|still needs its ball, then include
23|If~$f(x_v)>1$ include|If~$f(x_v)>1$, then include
23|If~$M\geq m_*$ take|If~$M\geq m_*$, then take
23|at most~$4m_*$ apply Step|at most~$4m_*$, then apply Step
23|ends at~$v$ there is no subsequent|ends at~$v$, then there is no subsequent
24|Take~$p'=32$, $e_0=10^{-8}$ and let|Take~$p'=32$ and~$e_0=10^{-8}$. Let
24|with~$k=\ind_{\{x\}}$, $v=|at~$k=\ind_{\{x\}}$ with~$v=
24|with~$B_2>B+2C_5+5$, $C_7=C_5+2$, then|with~$B_2>B+2C_5+5$ and~$C_7=C_5+2$, then
24|If the third fails, a marked|If the third fails, then a marked
24|$D^{200}$ departures, use|$D^{200}$ departures, then use
24|If instead a count is excessive, the earlier|If instead a count is excessive, then the earlier
25|If~$|x-o_j|\leq S^6$, bound|If~$|x-o_j|\leq S^6$, then bound
25|If none occurs start|If none occurs, then start
27|If~$D_*>R$, there is|If~$D_*>R$, then there is
28|$R<|z|\leq2R$, $\nf{1}{2} S^{\nf{1}{8}}\leq R\leq S^6$|$R<|z|\leq2R$ with~$\nf{1}{2} S^{\nf{1}{8}}\leq R\leq S^6$
28|If~$\ell<r$, increase|If~$\ell<r$, then increase
29|Use~$\beta\geq \nf{1}{4} s^2u^2$, $D^4m^{-\nf{7}{4}}\leq D^6m^{-\nf{3}{2}}$ and~$A>2b+3$.|Use the lower bound~$\beta\geq \nf{1}{4} s^2u^2$ together with~$D^4m^{-\nf{7}{4}}\leq D^6m^{-\nf{3}{2}}$ and~$A>2b+3$.
30|Fix~$\lambda$, $p'=32$, $e_0=10^{-8}$, $C_2=210$, $\eta=10^{-6}$ and~$a_0$ of~\eqref{eq:transfer}.|Fix~$\lambda>0$ and take~$p'=32$ with~$e_0=10^{-8}$. Use~$C_2=210$ and~$\eta=10^{-6}$ together with~$a_0$ of~\eqref{eq:transfer}.
31|first~$h'$ visited sites, the possible|first~$h'$ visited sites, then the possible
32|greater than~$3m_*$, enumerate|greater than~$3m_*$, then enumerate
33|If the list occurs, up to that step the assignments are precisely the part numbers.|If the list occurs, then the assignments up to that step are precisely the part numbers.
34|Specifically, take~$H_*$ large enough for~$\nf{1}{2} n^{\eta_1}\geq D^{200}$, $\ell\geq D^{H_0}$ and~\eqref{eq:levelcut}, and so that~$H_*\min(\nf{\eta_1}{10},\omega \gamma_0)>4$.|Choose~$H_*$ large enough for~\eqref{eq:levelcut} and the inequalities\n\begin{equation*}\n n^{\eta_1}\geq 2D^{200}\,,\qquad \ell\geq D^{H_0}\,,\qquad H_*\min\left(\frac{\eta_1}{10},\omega\gamma_0\right)>4\,.\n\end{equation*}\n
'''
for f in sorted(Path("obj/body3").glob("[0-9]*tex")):
 s=f.read_text()
 for line in edits.strip().splitlines():
    if not line.startswith(f.name[:2]):continue
    z=line[3:]
    if line[:2]=='10' and '|Let~' in z:
        a,b=z.split('|Let~',1)
        b='Let~'+b
    elif line[:2]=='10' and z.endswith('|'):a,b=z[:-1],''
    elif line[:2] in ['25','28','13'] and z.count('|')>1:
        u=z.split('|')
        k=len(u)//2
        a='|'.join(u[:k]);b='|'.join(u[k:])
    else:a,b=z.split('|',1)
    b=b.replace(r'\n'+'\\','\n'+'\\').replace(r'\n ', '\n ')
    if b.endswith(r'\n'):b=b[:-2]+'\n'
    if a not in s:print(f.name,'MISSING',a);continue
    s=s.replace(a,b)
 s=s.replace('\n Then~$d\\log n','\nThen~$d\\log n')
 s=re.sub(r'\\tfrac([0-9])([0-9])',r'\\frac{\1}{\2}',s)
 s=s.replace(r'\tfrac1{10}',r'\frac{1}{10}')
 Path(f.name).write_text(s)

