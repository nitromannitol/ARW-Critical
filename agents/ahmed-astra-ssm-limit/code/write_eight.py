from pathlib import Path
import re
def read(f):
    return Path('work', f+'.tex').read_text()
def body(f):
    return read(f).split('\\maketitle',1)[1].split('\\end{document}',1)[0].strip()+'\n'
def cut(s,a,b):
    return s[s.index(a):s.index(b,s.index(a))]
def replace_between(s,a,b,t):
    return s[:s.index(a)]+t+s[s.index(b,s.index(a)):]
def rep(s,a,b):
    if a not in s: raise Exception(a)
    return s.replace(a,b)
out={}
ex=Path('results/exterior.tex').read_text()
preamble=ex[:ex.index('\\title')]
preamble+=r"""
\newcommand{\law}{\mathcal L}
\newcommand{\var}{\operatorname{Var}}
\newcommand{\cov}{\operatorname{Cov}}
\newcommand{\mypart}{A}
\newcommand{\partheading}[2]{
\clearpage
\renewcommand{\mypart}{#1}
\setcounter{section}{0}
\setcounter{theorem}{0}
\setcounter{equation}{0}
\phantomsection
\addcontentsline{toc}{part}{#1. #2}
\label{part#1}
\begin{center}\bfseries Part #1. #2\end{center}
}
\newcommand{\pref}[1]{\hyperref[part#1]{Part~#1}}
\renewcommand{\theHtheorem}{\mypart.\arabic{theorem}}
\renewcommand{\theHequation}{\mypart.\arabic{equation}}
\renewcommand{\theHsection}{\mypart.\arabic{section}}
\setcounter{tocdepth}{1}
\newcommand{\psection}[1]{\section{#1}}
"""
s=read('eight_intro')
s=replace_between(s,'\\begin{center}','\\section{Statement',r'\partheading{A}{The stationary derivative}'+'\n')
s+=cut(ex,r'\section{Finite systems',r'\subsection*{Separation at a cut}')
s+=r"""
\section{Walk and branching estimates}
We now use fixed thresholds $a_x\in[2,b]$. All constants
in what follows may depend on $b$.
"""
s+=cut(ex,'\\subsection*{Walk estimates}','\\subsection*{Concentration of returns}').replace('d\\ge9','d=8')
s+=r"""
\subsection*{Convex comparison}
"""
s+=cut(read('branching'),'Each jump $e$ earns','An input vector') if False else ''
s+=r"""Each jump earns a prescribed reward in $[0,\infty)^k$
according to its source and destination, including exits and
deaths. From stationarity let $X_h$ be the sum of these rewards
on stabilizing an input $h$.
"""
s+=cut(read('branching'),'Start an independent branching','\\section{Moments and lower tails}')
s+=read('eight_tails')
out['A']=s
s=cut(read('directed-section'),'\\section{A directed','Thus the actual lists suffice.')
s=s.replace('in any dimension and for general bounded\nMarkov storage','in our dimension for the cyclic stores')
s+=read('eight_crit')
out['B']=s
s=body('contact8')
s+=read('eight_disjoint')
out['C']=s
s=body('mergers')
s=rep(s,'the two-sided\ndeparture estimate of Theorem 26 in \\texttt{work/branching.pdf}',r'the departure estimate \eqref{singletail}')
s=s.replace('Theorem 26 of \\texttt{work/branching.pdf}',r'\eqref{singleexp}')
out['D']=s
s=body('rare').split('\\noindent\\textbf{Scope.}')[0]
s=rep(s,'Theorem 26 in\n\\texttt{work/branching.pdf}',r'\eqref{singletail}')
s=rep(s,'use the same integer $a_x=4b+1$ at all sites, where $b$ bounds\nthe thresholds',r'use the threshold $a_x$ at each site')
out['E']=s
s=body('excess').split('\\section{An outstanding issue}')[0]
s=replace_between(s,'The last section specifies',r'\section{Notation}',r'Part I below treats arbitrarily large components.'+'\n\n')
s=replace_between(s,'This includes the launch counts','Fix constants',r"""This includes the launch counts of the marked test in
Part B, using also its extra mark when necessary.

""")
out['F']=s
s=body('terminal').split('\\section{Scope of the estimates}')[0]
s=rep(s,'Use the setting of',r'Continue in dimension eight with kernels of the form of Part C, Section 2. Use the setting of')
out['G']=s
s=body('insertions').replace(r'\input{work/insertprofile.tex}',read('insertprofile'))
s=replace_between(s,'Use the two-chip reach','At the original rows',cut(s,'Use the two-chip reach','At the original rows')) if False else s
s=rep(s,'Use the two-chip reach problem of Theorem 25 of\n\\texttt{work/criteria.pdf}','Use the marked connection test of Part B')
s=rep(s,'independent fair bits','independent uniform phases')
s=s.replace('phase bits','phases').replace('phase\nbits','phases\n').replace('bits','phases')
s=rep(s,'chains is $p_*2^{-h-1}$.',r'chains is at least $p_* b^{-h}/2$.')
s=s.replace('16^{-F h}2^{-h-1}','16^{-F h}b^{-h}/2')
s=s.replace(r'1+F\one',r'b+F\one').replace('1+S_x','b+S_x')
s=s.replace(r'of \texttt{work/branching.pdf}, Theorem 1',r'of Theorem~\ref{brw}')
out['H']=s
s=body('annulus')
s=replace_between(s,'The last issue','The observation is',r'We now treat large connected sets. ')
out['I']=s
s=body('pending')
s=rep(s,'Lemma 2\nin \\texttt{work/blocks.pdf}',r'Lemma~\ref{many}')
out['J']=s
s=body('list')
s=rep(s,'Lemma 2 of \\texttt{blocks.pdf}',r'Lemma~\ref{many}')
s=rep(s,'The settings, terminology and proofs used below are in the\nworking notes','We use')
s=rep(s,'and the earlier\nnotes they cite','and the preceding parts')
s=rep(s,'We use fixed thresholds', 'We use fixed thresholds') if False else s
s=rep(s,'we use fixed thresholds,\nnearest-neighbor kernels dominated by simple walk in dimension\neight','we use fixed thresholds,\nkernels as in Part C, Section 2')
s=s.replace('phase bits','phases')
out['K']=s
s=body('reach8')
s=replace_between(s,'All marks get',r'\begin{theorem}',r"""Use the independent raw lists and phases of Part B,
with $p_{X_m}=b$ in the case of an extra mark.
Use the upper requirements of \eqref{uppermarked} with
the indicated ordinary terminal history and the one chip at $w$.
All marks are retained as vertices even at zero launch counts.

We may take the marked directions to be simple walk without
additional killing, killing still on leaving the system.
Indeed one may first generate a simple walk direction and
then thin at the raw marks. Restoring these jumps increases
the deliveries, ordinary inverse experiments and marked
returns for every fixed count vector. The original graph
is covered at those same counts. No restoration is used
at ordinary sites.

""")
s=s.replace('with jumps bounded by simple walk.', 'with jumps of the form in Part C, Section 2.')
s=s.replace('that there are any\nsuch counts with a path from $w$ in the graph to Euclidean\ndistance at least $r/2$. The path may even be undirected.', 'that there are any\nsuch counts with a path from $w$ in the undirected graph to a mark\nat Euclidean distance at least $r/2$ from $w$.')
s=s.replace('Consequently the wired stationary laws of the two-chip\nstochastic sandpile on $\\Z^8$ converge in joint marginals\nalong arbitrary exhaustions.','')
s=replace_between(s,'\\item Require the ball estimates','for each root with parameter',r"""\item Require the ball estimates on the full walk of
$\lceil r^6\rceil$ steps, and also the following condition.
Namely, """)
s=s.replace('phase bits','phases').replace('bits','phases').replace('1+C l^{40}', 'b+C l^{40}').replace("r_x'\\le 1+C", "r_x'\\le b+C")
s=s.split('\\begin{proof}[Proof of Theorem~\\ref{reach}]')[0]+read('eight_mainend')
out['L']=s
titles={
'B':'A marked connection criterion',
'C':'A logarithmic improvement for first contact',
'D':'Connected groups of inputs',
'E':'Connected groups with unusually many returns',
'F':'The launches above the base counts',
'G':'Separation tests at a common terminal history',
'H':'Inserting and deleting prescribed directions',
'I':'Excluding large connected sets',
'J':'Bounds with other experiments in the past',
'K':'Simultaneous tests',
'L':'Separating the path'}
names={'exterior':'A','criteria':'B','contact8':'C','mergers':'D','rare':'E','excess':'F','terminal':'G','insertions':'H','annulus':'I','pending':'J','list':'K','reach8':'L'}
own={k:re.findall(r'\\label\{([^}]*)\}',v) for k,v in out.items()}
def ref(k,target):
    if k=='L' and target=='main': return 'A-main'
    if target in own[k]: return k+'-'+target
    other=[h for h,labels in own.items() if target in labels]
    if len(other)==1: return other[0]+'-'+target
    raise ValueError((k,target,other))
sections=[]
for k,s in out.items():
    s=re.sub(r'\\(label|ref|eqref)\{([^}]+)\}',lambda m:'\\'+m[1]+'{'+ref(k,m[2])+'}',s)
    s=re.sub(r'\\texttt\{(?:(?:results|work)/)?([a-z0-9]+)\.pdf\}',lambda m:r'\pref{'+names[m[1]]+'}',s)
    s=s.replace('that note','that part').replace('those notes','those parts').replace('this note','this part')
    s=s.replace(r'1+\omega(',r'b+\omega(').replace(r'$1+\omega$',r'$b+\omega$')
    if k!='A': s='\n\\partheading{'+k+'}{'+titles[k]+'}\n\n'+s
    sections.append(s)
total=preamble+'\n'.join(sections)
from eight_edit import edit_eight
total=edit_eight(total)

Path('work/eight.tex').write_text(total)

def audit(old,new):
    global total
    assert total.count(old)==1,(old,total.count(old))
    total=total.replace(old,new)
audit(r'''the higher terms are bounded by $C_b t^2 g^2$ for small $|t|$.
Consequently $t g+C_1t^2G'g^2$ is an upper solution for''',
      r'''the terms beyond the linear part are bounded in absolute value by
$C_b t^2(g^2+r)$ for small $|t|$. In fact $P g\le g$ and
$r\le g$. The error from replacing $(e^t-1)r$ by $tr$ in the
label case requires the term proportional to $r$, even when
$r$ is small. Since $G'r=g$, the function
$t g+C_1t^2(G'g^2+g)$ is an upper solution for''')
audit(r'''large fixed $C_1$ and then small $|t|$. Iterate the map''',
r'''large fixed $C_1$ and then small $|t|$. Its absolute value
is at most $2|t|g$ by the column estimate. Iterate the map''')
audit('direction requirement below.\nfor every deleted vertex','direction requirement below.\nFor every deleted vertex')
audit('pair condition is $O(n^{-1}l^{4000})$\nby the heat kernel and the size of $K$.' if 'pair condition is $O(n^{-1}l^{4000})$\nby' in total else 'pair condition is $O(n^{-1}l^{4000})$\nby the heat kernel and the size of $K$.'.replace('\n',' '),r'''pair condition is $O(n^{-1}l^{4000})$.
Indeed sum $C |K|l^{4000} t^{-4}$ over gaps $t\ge n^{3/4}$
and use $|K|\le Cn l^{2P}$ for the fixed padding exponent $P$.''')
audit('at a uniform site and stabilize.' if 'at a uniform site and stabilize.' in total else 'at a uniform site and stabilize.', 'at a uniform site and stabilize.')
audit('marginal laws there at total','marginal laws on $W$ at total')
audit(r'''A surviving leaf requires open nodes throughout its route,''',r'''Call a node open if it is not closed.
A surviving leaf requires open nodes throughout its route,''')
audit(r'''The contexts are
disjoint, with at most one pending right sibling per''',r'''The contexts are
disjoint, with at most one pending right sibling per''')
audit(r'''In particular base weights refer to walk locations and sets
of marks and use the free Green function.''', r'''In particular base weights refer to walk locations and sets
of marks and use the free Green function. Only ordinary sites
are deleted in the estimates for later experiments. Jumps from
the marks are auxiliary proposals. A proposal into a deleted
site that was an ordinary input of the maximum trial prevents
its required avoidance. We may discard that realization or
bound the retained event by the tests in the smaller system,
using the same direction as a proposed step out of the system.
Proposals at marks still in the list have their original
independent direction laws. Likewise a jump used by a retained
trial could not have had an ordinary destination among the
deleted sites. Hence performing the same tests after deletion
does not change their outcome on the retained realizations.''')
audit('note, treated as having one slot throughout.', 'part, treated as having one slot throughout.')
audit(r'''In this case the distance of each such site to $j$ is at''',r'''In this case the distance of each such site to $j$ is at''')
Path('work/eight.tex').write_text(total)
