from pathlib import Path
p=Path(__file__).resolve().parent
out=p.parent/'results'
raw=(out/'wired.tex').read_text()
head=raw.split(r'\title{')[0].replace('The wired limit and number fluctuations of activated random walk','Lower bounds on number fluctuations in wired activated random walk')
mono=raw[raw.index(r'\section{Domain monotonicity}'):].split(r'\section{',1)[-1]
mono=r'\section{'+mono.split(r'\section{')[0]
r=(out/'reverse.tex').read_text()
r=r.split(r'\end{abstract}')[1].split(r'\section{A cut')[0]
r=r.replace(r'\section{',r'\subsection{')
r=r.replace('{th:main}','{rev:main}')
r=r[:r.index('Thus for a nearest-neighbor interval')]+r[r.index('In particular the selected'):]
r=r.replace(r'For the interval, expanding a tridiagonal determinant gives $D_n=D_{n-1}-D_{n-2}/4$ with $D_0=D_1=1$, proving \eqref{eq:interval}.','')
r=r.replace('For clarity, the finite stationary law is identified directly.', 'We recall the finite stationary law argument for these stacks.')
r=r.replace('The proof of the selection formula','The proof of the selection formula')
r=r.replace('Write $C^-(a)$','Write $C^-(a)$')
reverse=r'\section{Stationary reverse stacks}\label{sec:rev}'+r
tail=(p/'lower-tail.tex').read_text()
intro=(p/'lower-intro.tex').read_text()
(out/'lower.tex').write_text(head+intro+'\n'+mono+'\n'+reverse+'\n'+tail)

