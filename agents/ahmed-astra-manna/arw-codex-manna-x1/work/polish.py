from pathlib import Path
file=Path("results/retention.tex")
s=file.read_text()
s=s.replace('All assertions in Sections 1--5 are \\proved.', 'Unless explicitly marked otherwise, results in Sections 1--5 are \\proved.')
s=s.replace('\\usepackage[colorlinks', '\\usepackage{xcolor}\n\\usepackage[colorlinks').replace(']{hyperref}\n\\usepackage{xcolor}',']{hyperref}')
s=s.replace(r'\\author{Turn 1',r'\\author{Turn 1')
s=s.replace('The first $J_l$ sends implement $B-l$ transparent additions from $x$.','The first $J_l$ sends implement $B-l$ transparent additions from $x$.\nIn fact the amount still to send is $B-l+D_r-r$ until it first reaches zero.')
s=s.replace(r'The output conditional on $H=l$ is then the transparent experiment with',r'''The state of the other processors conditional on $H=l$ then has the law
of the transparent experiment with''')
s=s.replace('At a one-site SSM','At a one-site SSM')
s=s.replace('The uniform lower envelope is zero. There is\nno assertion that arbitrary input increases order the final piles.',r'''The uniform lower envelope is zero.
This comparison need not order final piles under an extra chip.

To see the implication for general inputs, begin with $a_i$ chips at each
site and use independent lists $b_i(d)$ after $d$ further arrivals.
For each $i$ choose a lower law $\lambda_i$ as above. One can successively
set aside independent $H_i\sim\lambda_i$ by fresh releases. Indeed, for
one removal first stabilize the exterior with returns held at the chosen
site. If it receives $d_0$ returns, use $D_0=d_0$ and include those returns
in each $D_r$. The proof is unchanged since $\theta_0\ge a_i$.
Conditional on the value kept, the law is that of the original experiment
with this site transparent and $a_i-H_i$ chips there. At the next removal
use this description, conditioning on all earlier values kept. The new
lower law is independent of those values. This proves the assertion by
induction. In particular the product of the $\lambda_i$ lies below the
physical final pile in the conditional order defined next.''')
s=s.replace('an equivalent implementation','an adaptive implementation')
s=s.replace('This adaptive version has the same\noutput law.',r'''At a zero-mass state the decision is immaterial.
This adaptive version has the same output law.''')
s=s.replace('from $\\pi_P$ to $\\pi_R\\otimes\\mu_x$. Moreover,',r'''from $\pi_P$ to $\pi_R\otimes\mu_x$. For binary heights equality holds,
since the event $\eta_x=1$ attains this difference. Moreover,''')
s=s.replace(r'''For comparison, if $Q=P_{SS}$''',r'''\subsection*{Relation to the proposed lower bound}
For comparison, if $Q=P_{SS}$''')
s=s.replace('the gain. The upper half','the gain. The upper half')
s=s.replace('and the weighted\npath endpoint falls','and the weighted\npath endpoint falls')
s=s.replace('directed coupling\ncases.',r'''directed coupling
cases. The reverse Strassen deficits are $.16287$ on the interval
and $.38736$ and $.49965$ on the weighted paths
(\texttt{work/verify.py}).''')
s=s.replace('\\paragraph{Dependencies and open questions.}',r'''\paragraph{Test of the advance decision.}
\numer. To check the actual decision before the walk, \texttt{work/advance.py}
solves for nonnegative masses $q_{hl}(z)$ with $0\le l\le h\le B$,
where $z$ is the external configuration before release. The complete test is
\[
 \sum_{l\le h}q_{hl}=\pi^h,\qquad
 \sum_{h\ge l} q_{hl} A^{h-l}=\mu_x(l)\nu.
\]
Indeed $q_{hl}(z)/\pi^h(z)$ gives the conditional probability of keeping
$l$ for positive $\pi^h(z)$. For binary sites the upper slice determines
$q_{11}$ directly. For larger sites we use linear programming and check
all equations, including dependent rows. The largest residual or
negativity on the supplied and extra cases and the 48 mixed networks
was below $4\cdot10^{-15}$. The total variation bounds were separately
checked in \texttt{work/verify.py}.

\paragraph{Dependencies and open questions.}''')
file.write_text(s)
