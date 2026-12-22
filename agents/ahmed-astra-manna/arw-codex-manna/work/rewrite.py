from pathlib import Path
f=Path('results/feedback.tex');s=f.read_text()
s=s.replace(" This was the first turn's Theorem 1."," Write $k=(I-Q)\\1$ in this discussion and the next section.")
s=s[:s.index('The theorem compares the marked count')] + r'''The count in this corollary uses the entire network. Dropping the last term is a separate question.
''' + s[s.index(r'\section{Exit covariances}'):]
s=s.replace(r'\section{Why the proposed lower bound fails}',Path('work/deriv').read_text()+r'\section{Why the proposed lower bound fails}')
s=s.replace(r'\section{A reversible obstruction to the coupling}',Path('work/newrev').read_text())
s=s.replace('both this example and the reversible coupling example','this example and both reversible examples below')
s=s.replace(r'\section{Checks against the earlier examples}',r'\section{Numerical checks}')
s=s.replace(r'\usepackage[letterpaper,margin=1.0in]',r'\usepackage[letterpaper,margin=1.0in]')
f.write_text(s)
