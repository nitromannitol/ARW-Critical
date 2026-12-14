from pathlib import Path
import re
for f in sorted(Path('obj/body6').glob('[0-9]*tex')):
    n=int(f.name[:2])
    s=f.read_text()
    if n==1:
        s=s.replace(r"occupied.~\citet[second",r"occupied. In the second open problem on page~517,~\citet[second").replace(r"In the second open problem on page~517,~\citet[second open problem on page~517]{Rol} asked",r"In the second open problem of Section~8,~\citet[page~517]{Rol} asked")
        s=s.replace("We use counting measure, write","We write").replace("and use counting measure for all their norms.","with counting measure for all their norms and pairings.")
    if n in {9,10}:s=s.replace('T(z)',r'\mathcal T(z)')
    if n==9:s=s.replace("using~$z$ for the length variable","for a length variable~$0\\leq z\\leq1$")
    if n==16:
        s=re.sub(r'(?<![a-zA-Z])W(?![a-zA-Z])',r'W_0',s)
    if n==19:
        s=s.replace(r'$M$ of Section',r'$M_{\rm out}$ of Section')
        s=re.sub(r'(?<![\\a-zA-Z])M(?![a-zA-Z_])',r'A_2',s)
        s=s.replace(r'M_{\rm out}','M').replace(r' In this proof only, write~$M$ for that measure to distinguish it from the required power.','')
    if n in {20,24}:
        s=s.replace('C_J','C_{a_2}').replace('^{-J}','^{-a_2}').replace('fixed~$J$','fixed~$a_2>0$').replace(r'$J>C(k,m)+2$',r'$a_2>C(k,m)+2$')
    if n==3:
        s=s.replace(r'For event probabilities~$p_0,p$ under the two laws, with the first law at~$\rho_0$, the event inequality',r'Let~$p_0,p$ be the probabilities of the same event at~$\rho_0,\rho$ respectively. If the relative entropy is at most~$\HH$, then the event inequality').replace(r'2\HH\max(p_0,p)'+'\n\\end{equation*}\nif the entropy is at most~$\\HH$. Thus~',r'2\HH\max(p_0,p)\,.'+'\n\\end{equation*}\nThus~')
    if n==23:
        s=s.replace(r'b_e q_{\operatorname{par}(v)}\,,',r'b_e q_{\operatorname{par}(v)},')
    if n==24:
        s=s.replace('For\n\\begin{equation}\\label{eq:Bchoices}', 'If\n\\begin{equation}\\label{eq:Bchoices}').replace('10(C_5+1)(L+10)\n\\end{equation}\nwe have','10(C_5+1)(L+10)\\,,\n\\end{equation}\nthen we have')
    if n==29:
        s=s.replace(r'using~\eqref{eq:nueps}',r'using~\eqref{eq:nueps}')
    s=re.sub(r'(?<=[\w)}])\\,(?=\\(?:E|P|pi|mathcal|mathfrak|big)\b)','',s)
    s=s.replace(r'}\,\chi',r'}\chi').replace(r'}\,b_e',r'}b_e')
    s=s.replace(r'_{y\in U:\, ',r'_{y\in U:').replace(r'_{x\in W:\,',r'_{x\in W:').replace(r'_{i:\,',r'_{i:')
    # Keep all leading conditionals and exact equivalences, use time clauses for the others.
    for a,b in (
        ('if each site is counted','when each site is counted'),('if the origin was already occupied','when the origin was already occupied'),('if the site is visited','when the site is visited'),('if we fill the vacancy','when we fill the vacancy'),('if retained','when retained'),('if there is a bound','in the presence of a bound'),('also holds if we count','also holds when we count'),('if one occurs','when one occurs'),('unchanged if~','unchanged when~'),('if in the larger','when in the larger'),('if present','when present'),('if needed','as needed'),('if necessary','as necessary'),('if its centered','when its centered'),('substitution if~','substitution when~'),(r'8}}$ if~',r'8}}$ when~'),('if applicable','when applicable'),('if the multiplier','when the multiplier'),(', if these powers are',', provided that these powers are'),('if one is needed','when one is needed'),('needed if~','needed when~'),('accuracy if one','accuracy when one'),('if trial~','when trial~'),('if the preceding maximum','when the preceding maximum'),('zero if none','zero in the absence of such a ball'),('if~$r(x+z_*)','when~$r(x+z_*)'),('if~$j_v>D','when~$j_v>D'),('accepting a ball if','accepting a ball when'),('if its rank','when its rank'),('if the occurrences','when the occurrences'),('if only an endpoint','when only an endpoint'),('if one starts','when one starts'),('if entire rows','when entire rows'),('if all counts in its','when all counts in its'),('if the denominator','when the denominator'),('if~$L_j(y)>','when~$L_j(y)>'),(r'if~$\norm{X_{<j}}',r'when~$\norm{X_{<j}}'),('if all visited positions','when all visited positions'),('zero if there','zero when there'),('if such an edge','when such an edge'),('if there is one','when there is one'),('if it lies in','when it lies in')):
        s=s.replace(a,b)
    s=s.replace(r"Use~$b_i^+$ if~$(K_i*\ind_F)(x)\leq a_i$, and use~$b_i^-$ otherwise.",r"If~$(K_i*\ind_F)(x)\leq a_i$, then use~$b_i^+$. Otherwise use~$b_i^-$.")
    Path(f.name).write_text(s)

