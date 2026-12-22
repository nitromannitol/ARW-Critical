from pathlib import Path
s=Path("results/highd.tex").read_text()
def sub(a,b):
    global s
    assert a in s,a
    s=s.replace(a,b)
def span(a,b,v):
    global s
    i=s.index(a)
    j=s.index(b,i+len(a))
    s=s[:i]+v+s[j:]
sub(r'''two-chip stochastic sandpile in high dimensions''',r'''sandpile with bounded stores in high dimensions''')
span('A site with','The proof bounds',r'''At each site $x$ of $\Z^d$ fix a capacity $b_x\in\{0,\ldots,b_*\}$
and an irreducible Markov chain on $\{0,\ldots,b_x\}$. When
a chip arrives, update the height by a fresh step of this chain.
An update $h\to k$ must satisfy $k\le h+1$. Send $1+h-k$ chips,
each to a uniform neighbor, independently of one another and of
all earlier choices. Chips are lost only on leaving the finite
set $V$. Write $\pi_V$ for the stationary law of the pile under
addition of a chip at a uniform site and stabilization. This
is the stored-chip model in the question. A deterministic cycle
$0,1,\ldots,a-1,0$ gives threshold $a$, including the two-chip
stochastic sandpile when $a=2$.

\begin{theorem}\label{main}
\textsc{Proved.} For every finite $b_*$ there is a finite
$d_*(b_*)$ such that for all $d\ge d_*(b_*)$ the laws $\pi_V$
have a common local limit along every exhaustion of $\Z^d$.
In fact for each finite window $W$, domains containing the ball of
radius $R$ about $W$ have marginal laws on $W$ at pairwise total
variation distance at most $C_{d,W,b_*}R^{-2}$ for $R\ge1$.
The store rules are fixed on the lattice throughout the comparison.
\end{theorem}

''')
span('Give each site','For a site $j$ with',r'''Start the height chain $c_x$ at the initial height
$\eta_x=c_x(0)$. At each vertex use its own chain and a list of
directions for individual sends, with all these processes
independent conditional on the starting state. After $m$ arrivals
at $x$ the number of required sends there is
\[
               u_x(m)=m+\eta_x-c_x(m),
\]
a nondecreasing function. We may make a send whenever the number
already made at the site is strictly smaller than this requirement,
including while working on a batch from a previous arrival.
A send uses an available chip since the height is nonnegative.
No legal procedure can first exceed given nonnegative send counts
sufficient to meet their own requirements with the given inputs.
Indeed the arrivals at the proposed excess are bounded by those of
the proposed counts. Thus all completed stabilizations agree,
including the used lists and final heights. Termination has an
exponential tail for bounded input in a fixed graph, by giving
each chip an independent walk to exit and taking its steps only
when needed. Equivalently use a fresh list entry at each send.
The remaining directions are fresh at termination, and unused
chain transitions have the law starting at the new heights.
Doing inputs successively is a legal order for their sum.
Counts and used prefixes are nondecreasing in the input.

The addition kernels commute. From any initial pile one can reach
the pile with all stores filled by prescribed additions since each
upward transition below capacity must have positive probability.
Thus a uniform drive has one closed class and a unique stationary
law $\pi$. Applying any addition kernel to $\pi$ preserves
stationarity for the uniform drive and hence gives $\pi$.
The mean row of individual departure counts $N(a)$ for an
input $a$ from stationarity is $aG$. Indeed mean arrivals
from jumps equal $\E N(a)P$ by revealing each direction just
before its use, and the mean height change is zero. Arrivals
including the inputs have the same mean row.

\subsection*{Two-sided histories}
Start with independent two-sided stationary chains $c_x$ and
independent two-sided lists of jumps. Use chain times and jump
slots indexed by $\Z$, both with future starting at one.
Extend $u_x(m)$ by its formula to every integer $m$ and write
$u(t)=(u_x(t_x))_x$. For a signed row $s$ let $C(s)$ count
arrivals using slots $1,\ldots,s_x$ at $x$ when $s_x\ge0$ and
subtract arrivals using slots $s_x+1,\ldots,0$ otherwise. Do this
at every site, ignoring exits. The map is coordinatewise
nondecreasing. Let $F(t)=C(u(t))$. Call a past good if there is
no nonzero nonnegative integer row $q$ satisfying
\[
                           q\le-F(-q).
\]
The ordinary history law is the product law just described
conditioned on goodness. Here the past includes time zero.
In particular given the present heights, future transitions
and directions remain fresh.

We give the verification. For a nonnegative integer input $a$ the
reverse candidates
\[
                        0\le q\le a-F(-q)
\]
include zero and are closed under coordinatewise maximum.
They are almost surely bounded. Otherwise divide an unbounded
sequence by its maximum and use the strong law for jumps and
$|u_x(m)-m|\le b_*$ to obtain a nonzero nonnegative subsequential
limit $v\le vP$, contradicting transience. At the greatest candidate
one has equality since a strict coordinate allows an increase by
one. Moving chain origins by $-q$ and jump origins by $u(-q)$
gives a good past, since any further witness could be appended
by telescoping the two shifts. For $a=0$ this proves positive
probability of goodness. Indeed some fixed shift by an integer
row of chain times works on a set of positive product probability.
For fixed times, the associated jumps of origin depend only on
the chains, so the translation preserves the product law
by independence and stationarity of the chains and jump rows.

On good histories the procedure is inverse to stabilizing $a$
and moving the used lists to the past. Running forward from the
recovered past, the legal counts fit the proposed counts by first
excess, and so do the arrival times. Any unused part in arrival
times would violate goodness at the original terminal history.
Conversely after a forward stabilization from a good history
the actual arrival counts are the greatest candidates for
undoing $a$, since an increase would violate the starting
goodness. The terminal past is good too. A witness there fits in
the greatest candidate, and subtracting it gives a smaller row
of arrival times $t\ge0$ with $t\ge a+F(t)$ at the starting
history. This is impossible since the actual sends then fit
$u(t)$ by first excess and arrivals fit $t$. Partitioning by
the arrival counts, the inverse operations thus preserve the
conditioned law by fixed-time translation. This proves the
height distribution is $\pi$.

Write $\theta_a$ for translation of a history by signed input $a$,
first undoing the negative part then adding the positive part.
The chain origins move by the least signed integer row $t$ satisfying
\begin{equation}\label{least}
                        t\ge a+F(t).
\end{equation}
Indeed the constructed shift gives equality with good terminal
past. The minimum of two solutions is a solution by monotonicity
of $F$, and any decrease from an equality solution with good
terminal past would be a witness there. This proves uniqueness
among equality solutions with good terminal past. It also proves
composition by sums of inputs since all displacements telescope.
The action preserves the ordinary law. All assertions may be
used simultaneously for the countably many input labels.
Restrictions of good pasts are good by zero extension of witnesses.

''')
span('For integers $n','Indeed the stationary pile',r'''For integers $n\ge1$ take
an independent random input
\[
             K=2n\one^{\mathsf T}+\xi,\qquad
                   M_K(\omega)=-R_j(-K;\omega)
\]
where $\xi$ is the result of $n$ independent trials, each adding
one chip at a uniformly chosen vertex with probability $1/2$
and doing nothing otherwise. Then
\begin{equation}\label{der}
 \partial_{ji}\pi f=
      \lim_{n\to\infty}\E\big[M_K(\omega)
          \big(f(\theta_{e_i}\omega)-f(\omega)\big)\big].
\end{equation}
''')
sub('''gives zero since the base kernel of this input sends every pile
to $\\pi$.''','''tends to zero since the base kernel of $\\xi$ sends every pile
uniformly close to $\\pi$ by finite Markov chain convergence
for the lazy uniform drive. The deterministic parts can be done
after $\\xi$ and preserve $\\pi$.''')
sub('''$n-1$ jumps at every site by balance. Thus the earlier observation''','''$n$ transitions and $n-b_*$ jumps at every site. Thus the earlier observation''')
sub('''input resets the pile to law $\\pi$ independently of the preceding
observation, with fresh future.''','''input gives a pile uniformly close in law to $\\pi$ conditional
on the preceding observation, with fresh future.''')
span('Process the pairs','To mark a departure',r'''Process one arrival and all
its sends at $x$. After each send stabilize its destination off
$x$, holding returns to $x$ there. Use the same recursion for
this single destination in the smaller graph. Process returns to
$x$ one arrival at a time in the same way until none remain.
Removed vertices hold incoming chips until their turns. This is
legal by monotonicity of the send requirements, with the transitions
for the held arrivals deferred. A step at $x$ includes the entire
recursive call made for that jump.

\begin{lemma}\label{onepoint}
From stationarity add $e_x$ and sum over the individual sends
from $x$, designating one as distinguished. The following
sampling rule gives this measure divided by $G(x,x)$, including
the original full history. Use an ordinary history off $x$ with
returns to $x$ labelled as exits, an independent ordinary row
of jumps at $x$, and an independent two-sided stationary height
chain $c$ there. Number the distinguished send as slot $1$
at $x$ and write
\[
                           S(t)=t-c(t).
\]
For $m\ge0$ undo in the smaller system the destinations of
the $m$ slots ending at zero, ignoring deaths. Let $Y(m)$ count
returns to $x$ in the undone jumps. Choose
\begin{equation}\label{argmax}
      t=\text{earliest maximizer of }s+Y(-S(s))
                       \quad(s\in\Z,\ S(s)\le0).
\end{equation}
With $m=-S(t)$ the original full history has chain origin $t$
at $x$, jump origin $-m$ there and the smaller history after
undoing these $m$ destinations elsewhere.
\end{lemma}
\begin{proof}
The maximum exists almost surely. As $m\to\infty$, the undone
counts divided by $m$ converge to $P(x,U)G_U$ where $U=V\setminus
\{x\}$ and $G_U$ is the killed Green matrix on $U$. Indeed the
input divided by $m$ tends to $P(x,U)$, and the reverse balance
equation has bounded height terms. An unbounded subsequence of
count ratios would by normalization and the strong law along
each past list give a nonzero row $v=vP_U$. With bounded ratios
the same equation gives the stated limit. Thus $Y(m)/m$ tends
to the return probability after leaving $x$, strictly less than
one. Since $|S(s)-s|\le b_*$ the objective tends to minus
infinity on the left and the indices are bounded on the right.

The ordinary full law is the ordinary law off $x$, independent
jumps at $x$ and a stationary chain there, conditioned on full
goodness. Write $p>0$ for this conditioning probability.
A mark with $m$ earlier sends from $x$ corresponds to the unique
time $t=\eta_x-m$. For each fixed integer $t$, translate the
chain so that the original time zero becomes time $t$. With the
chain fixed take $m=c(t)-t$, retaining only nonnegative $m$.
Translate the jump row by $m$ and the smaller history forward by
the destinations of these $m$ slots. These changes preserve
the independent laws before the restrictions, since with the
chain fixed the jump shift is fixed and with the row fixed
the smaller input is fixed. In the resulting coordinates the
absolute jump cut at every chain time $s$ is $S(s)$, since
the increment of $S$ gives the send requirement.

Goodness of the full past is equivalent to
\[
             s+Y(-S(s))<t+Y(m)\qquad (s<t).
\]
Indeed a witness must use some positive number $t-s$ of arrivals
at $x$. Its largest possible returns at $x$ are obtained by
undoing the extra $-S(s)-m$ destinations in the smaller system,
giving $Y(-S(s))-Y(m)$ by composition. These must be at least
$t-s$ for a witness, and that suffices too. There are no self
jumps. Also, reaching the designated step requires and suffices
that
\[
             s+Y(-S(s))\le t+Y(m)
                        \qquad(s>t,\ S(s)\le0).
\]
After the transition through each such $s$ and its sends, the
available number of new arrivals, including the initial input
and subtracting those processed, is
$1+Y(m)-Y(-S(s))-(s-t)$. This must be at least one to continue.
The next transition after the last such time sends through
slot $1$, with the same conclusion if there are no such times.
This proves the equivalences including times with no sends.
Exactly one $t$ survives the two restrictions, by \eqref{argmax}.
Thus summing over the possible $t$ leaves the open product law
times $1/p$, which equals $G(x,x)$ by mean balance.
\end{proof}

''')
sub('''fair parities. The final distinguished direction''','''stationary two-sided height chains on $D$. The final distinguished direction''')
sub(r'''including parities.''',r'''including the height chains on $D$.''')
sub(r'''\partial_{ji}\pi f=
          \int \E_K''',r'''\partial_{ji}\pi f=
          \lim_{n\to\infty}\int \E_K''')
sub('Reconstruction with prescribed parities','Reconstruction using the marked chains')
span('Let $\\rho_y$ be','Write $l\',d\'_y$',r'''For each $y\in D$ write $S_y(s)=s-c_y(s)$ with its independent
stationary chain in the marked coordinates. If $\tau_y$ is the
original time in these coordinates then
\[
        l_y=-S_y(\tau_y),\qquad
        d_y=\tau_y+Y_\sigma(l)_y .
\]
Indeed the identity between absolute jump cuts and chain times
in Lemma~\ref{onepoint} is preserved on undoing inputs from any
earlier reconstruction step. The original height is $c_y(\tau_y)$.
For $1\le t\le m$ consider the suffix
$D_t=\{x_t,\ldots,x_m\}$. On the smaller graph $V_t$ the same
construction starts at the input at $x_t$. Denote its starting
times by $\tau^{(t)}$ and its pre-mark counts by $l^{(t)}$ on
this suffix. The counts are at most $l$ there, and the
inventories $d_y$ are the same at the common cuts. Indeed
while this call is active the omitted earlier vertices make
no further sends. At the common pause the inventory of a vertex
in the suffix is exactly its inventory in this call.

\begin{lemma}\label{suffix}
For the suffix $D_t$ consider integer times $s$ on it with
$a_y=-S_y(s_y)\ge0$, extending $a$ by zero outside the suffix.
Use the constraints
\begin{equation}\label{feasible}
                d_y\le s_y+Y_\sigma(a)_y\qquad(y\in D_t).
\end{equation}
Their least solution in the times is $\tau^{(t)}$. With the
inventories later than $x_t$ fixed, the chosen $d_{x_t}$ is
the largest integer value making the constraints feasible.
\end{lemma}
\begin{proof}
The actual solution satisfies equality by balance. Another
solution can be replaced by its minimum with the actual one by
monotonicity. A strict decrease would give a nonzero reverse
witness at the original history in $V_t$. In detail, undo the
extra pre-mark destinations in $U$ from the initial cuts for
this call, as allowed by composition. This gives the required
reverse arrival counts in $U$ with equality. On $D_t$ the
proposed decreases in times satisfy
\[
    \tau^{(t)}_y-s_y\le Y_\sigma(a)_y-Y_\sigma(l^{(t)})_y ,
\]
so all inequalities for such a witness hold. This proves minimality.

For maximality of $d_{x_t}$ fix a time $s_{x_t}$ with
$n=-S_{x_t}(s_{x_t})\ge0$. Omit its inequality for the moment.
The least times on the remaining suffix are those obtained by
starting with the history reconstructed on $V_{t+1}$ and undoing
the destinations in that graph of the $n$ slots at $x_t$ ending
at zero. The new lengths include the pre-mark slots of that
smaller reconstruction. The new times satisfy all remaining
inequalities with equality by balance. Indeed on $U$ the added
backward lengths undo exactly the extra destinations there,
including those from the added suffix slots, by restriction
and composition. The same minimum and witness argument at the
history after this undoing proves minimality. This includes the
empty suffix with $V_{m+1}=U$. At these times the returns to
$x_t$ consist of a fixed number from the pre-mark slots of the
smaller reconstruction plus the returns $Y(n)$ from the undoing
in Lemma~\ref{onepoint}. Hence the largest possible value for
$d_{x_t}$ at this time is that fixed number plus $s_{x_t}+Y(n)$.
The chosen time maximizes this by \eqref{argmax}, and the
inventory attains it by equality in \eqref{feasible}.
\end{proof}

''')
span('The zero cuts here','\\begin{proposition}\\label{formula}',r'''More explicitly on $D$,
$d'_y-d_y=\tau'_y-\tau_y+Y_{\sigma'}(l')_y-Y_\sigma(l)_y$.
The signed arrivals from jumps in going from the original to the
primed origins there are $Y_\sigma(l)_y+Z_y-Y_{\sigma'}(l')_y$,
since all pre-mark slots are traversed forward on the first side
and backward on the second. On $U$ the same calculation uses
ordinary translations with inputs $b(l),e_w,-b(l')$ and counts the
difference $b(l)-b(l')$ as arrivals from $D$. The chain-time
displacements on both sets therefore solve \eqref{least} with
equality and terminal good history, as claimed.

''')
sub('''Each inventory is bounded
by one plus''','''Each inventory is bounded
by $b_*$ plus''')
sub('take the left lengths of the primed suffix solution and the\nright lengths','take the left times of the primed suffix solution and the\nright times')
sub('''one. They fit the upper counts''','''one. Their lengths fit the upper counts''')
sub('''and greatestness in both directions give equality of the
left lengths''','''and minimality in both directions give equality of the
left times and lengths''')
print(len(s))
sub('''and for separating the experiments. Constants denoted uniform
are valid for all sufficiently large dimensions.''','''and for separating the experiments. All constants may depend
on $b_*$. Constants denoted uniform are valid for all sufficiently
large dimensions and all the stated stores with this bound.''')
span('Give each jump a bounded','\\subsection*{Walk estimates}',r'''Give each jump a bounded nonnegative reward. For deterministic
input $a$ let $X(a)$ be the total reward of a stationary
stabilization. At a fixed vertex $i$ of capacity $b=b_i$, let
$X^*_t(h)$ be the total for $t$ compulsory sends from $i$,
including their own rewards, followed by stabilization of their
destinations and $h$ from stationarity. These compulsory sends
use extra chips and do not advance the chain at $i$. Extra
arrivals from their destinations are processed as usual.

\begin{lemma}\label{sorted}
For $\Phi$ nondecreasing and convex on $[0,\infty)$ of polynomial
growth, and any input $h$,
\[
 \E\Phi(X(h+e_i))-\E\Phi(X(h))
      \le \E\Phi(X^*_{2b+1}(h))-\E\Phi(X^*_{2b}(h)).
\]
\end{lemma}
'''+Path("work/shift-section.tex").read_text().split(r'\end{lemma}')[1].split(r'\begin{corollary}')[0].replace(r'X_{h+e_i}',r'X(h+e_i)').replace(r'X_h',r'X(h)').replace(r'U_{3b+1}',r'U_{3b+1}').replace(r'\eqref{dcx}',r'convexity')+r'''
Put $p=4b_*+1$. Consider a branching walk from $a$ in which
each particle independently has $p$ children with probability
$1/p$, otherwise none, each child taking an independent step
and earning its reward before continuing or dying on exit. Write
$X_B(a)$ for the total in this process. For integers $m\ge1$,
\begin{equation}\label{brw}
                       \E X(a)^m\le \E X_B(a)^m .
\end{equation}
In particular the comparison holds for positive exponential
moments by summing their series. On a fixed finite graph the
total branching population has an exponential moment. Its
generating functions through a bounded depth iterate
\[
          u_i\longmapsto z\left(1+
                 \frac{(k_i+(Pu)_i)^p-1}{p}\right)
\]
from $\one$, and $\one+\delta G\one$ is a supersolution for
$z=1+\delta/2$ and small $\delta>0$ by first order expansion.

We prove \eqref{brw} by comparing increments for adding a single
chip at $i$, with an arbitrary background $h$. Let
$F(h)=\E\exp(t X(h))$ as a power series and use $F_B$ for the
branching version. Denote $\Delta_i F(h)=F(h+e_i)-F(h)$ and take
$\Delta_\partial F=0$ at the sink. Use $L$ for the surviving
destinations of $2b_i$ compulsory sends at $i$, $J$ for a further
jump destination there, $R$ for the total reward in the first
group and $r$ for that last jump's reward. Write $w_i$ for the
series of the total from a compulsory first jump at $i$ followed
by branching, minus one, so $w_i$ has nonnegative coefficients.
Lemma~\ref{sorted} coefficient by coefficient gives
\[
 \Delta_i F(h)\ \le\
 \E\left[e^{tR}\left(
     (e^{tr}-1)F(h+L)+ e^{tr}\Delta_J F(h+L)\right)\right].
\]
If $F$ on the right is replaced throughout by $F_B$ this right
side becomes
\[
         F_B(h)(1+w_i)^{2b_i}w_i\ \le\
         F_B(h)\frac{(1+w_i)^p-1}{p}
                               =\Delta_i F_B(h).
\]
Indeed $\binom{p}{l+1}/p=\binom{p-1}l/(l+1)\ge\binom{2b_i}l$,
by bounding the ratio of the latter binomial coefficients below
by $2^l\ge l+1$ when $l\le2b_i$.

Suppose the comparison holds for all increments through order
$m-1$, beginning with the equal constant terms. It then also
holds for $F,F_B$ through this order by summation from zero.
The order-$m$ coefficient $D_i(h)$ of
$\Delta_i F(h)-\Delta_i F_B(h)$ thus satisfies
\[
                      D_i(h)\le \E D_J(h+L).
\]
Iterate along the killed walk, with the background growing by at
most $2b_*$ per step. The coefficients grow at most polynomially
in the size of this background on a fixed graph, by independent
walk domination for ordinary stabilization and independent branching
trees for the comparison. Since survival has exponential decay,
$D_i(h)\le0$. This proves the induction and \eqref{brw}.

''')
sub('For the two-chip branching walk','For the branching walk')
sub(r'v\longmapsto z+\tfrac12 z^2',r'v\longmapsto ((1+z)^p-1)/p')
sub(r'\big(e^{2t\one_{\{i=y\}}}(1+(Pv)_i)^2-1\big)/2',r'\big(e^{pt\one_{\{i=y\}}}(1+(Pv)_i)^p-1\big)/p')
sub(r'l_y\le1+Y_\sigma(l)_y',r'l_y\le b_*+Y_\sigma(l)_y')
sub(r'\lambda v^*_y-1,',r'\lambda v^*_y-b_*,')
sub(r'bounded by two plus the number of departures',r'bounded by $2b_*+1$ plus the number of departures')
Path("results/manna.tex").write_text(s)
sub(r'\textsc{Proved.}',r'\textnormal{\textsc{Proved.}}')
sub('this pile and subsequent directions','this pile and subsequent transitions and directions')
sub('product of the bit spaces','product of the height spaces')
sub('the same positions on the jump lists.','the same positions on the jump lists and height chains.')
sub('future lists in $U$ agree','future jumps and transitions in $U$ agree')
sub('''by bounding the ratio of the latter binomial coefficients below
by''','''since $\\binom{p-1}l/\\binom{2b_i}l$ is at least''')
sub('the full size bound at all levels','the full size bound at all levels')
sub('''since $z\\le 2tg$
by \\eqref{gproof}.''','''since $z\\le 2tg$
by \\eqref{gproof} for small $t$ after fixing $K_0$. Indeed
the nonlinear terms are bounded by $C t^2g^2$, and the
supersolution exceeds $z$ by $K_0 t^2g^2$.''')
Path("results/manna.tex").write_text(s)
