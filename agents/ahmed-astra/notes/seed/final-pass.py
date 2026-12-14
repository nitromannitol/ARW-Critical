from pathlib import Path
import re
for f in sorted(Path('obj/body7').glob('[0-9]*tex')):
    n=int(f.name[:2]);s=f.read_text()
    s=s.replace(r'\underline{\emph{',r'\underline{\textit{')
    if n==9:s=s.replace('L_x',r'\ell_x')
    if n==23:s=s.replace('C_5',r'C_{10}')
    if n==24:s=s.replace(r'\subsection{The required implications of the tests}',r'\subsection{The required implications of the tests}\label{sub:markuses}')
    s=s.replace(r'\ref{sec:marks}(',r'\ref{sub:markuses}(')
    if n==26:s=s.replace(r"for every fixed~$C'$. Take",r"for a fixed exponent~$C'>0$. Take")
    if n==14:s=s.replace(r"The prime on~$H'_i$ is part of the notation here. We have",r"Here~$H'_i$ denotes a probability. We have")
    if n==11:s=s.replace('\\\\,.\n\\end{equation*}\n\\end{proof}','\\\\,.\n\\end{equation*}\n\\end{proof}').replace(r'\leq C_A D^{-A}\chi\,.'+'\n\\end{equation*}\n\\end{proof}',r'\leq C_A D^{-A}\chi\,.\qedhere'+'\n\\end{equation*}\n\\end{proof}')
    if n==16:s=s.replace(r'\pi=\text{law of the state grown from one fresh root}',r'\pi=\text{law of the state grown from one fresh root}')
    if n==6:s=s.replace('with one variable per nonterminal record, common to all records','with a common variable counting nonterminal records')
    if n==11:s=s.replace('where~$Z_{ji}$ is the chance','Here~$Z_{ji}$ is the chance').replace('t_j+Z_{ji})\\big]\\,,','t_j+Z_{ji})\\big]\\,.')
    if n==5:s=s.replace('probability at most~', 'probability at most~')
    if n==20:s=s.replace(r'Use the nonnegative measures~$A_i$ defined in Section~\ref{sec:comparison}',r'Use the nonnegative measures~$A_i$ of Section~\ref{sec:comparison}')
    if n==21:s=s.replace(r'At least',r'At least')
    if n==29:s=s.replace(r'we used',r'we used')
    s=s.replace(r"\mathsf V(m)^2",r"\mathsf V^2(m)").replace(r"h(m)_+^2",r"h_+^2(m)")
    for name in ('X','X_j','L_j','f_L',"f_{L,+}","f_{L,-}",'r'):
        s=re.sub('(?<![A-Za-z\\\\])'+name+r'\((x|y|v|x_v|x\+z_\*)\)\^(2|m|r|\{(?:204|2?p\x27|C\x27|C_3)\})',lambda m:name+'^'+m[2]+'('+m[1]+')',s)
    Path(f.name).write_text(s)

