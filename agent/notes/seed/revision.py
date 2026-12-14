from pathlib import Path
import re
files=sorted(Path('.').glob('[0-9][0-9]-*.tex'))
def substitute(S,edits):
    for k,v in edits:
        assert k in S,k
        S=S.replace(k,v)
    return S
def revise(d,s):
    # Disambiguate the parameter of the heat tail, jump retention and kernels.
    for l,r in [(r'\theta',r'\vartheta') if d>=11 else (r'\theta_i',r'\psi_i'),(r"\vartheta'",r'\vartheta_1'),('G_S',r'\mathcal G_S'),('H_F',r'\mathcal N_F'),('H_j',r'\mathcal N_j')]:
        s=s.replace(l,r)
    if d in [12,17,21,24,28,30,34]:
        s=s.replace(r"c'>c",r"\gamma_1>\gamma_0").replace(r"0<c<\nu",r"0<\gamma_0<\nu").replace(r"$c<\nu",r"$\gamma_0<\nu").replace('$c<1/30',r'$\gamma_0<1/30').replace("b,c,H_0",r"b,\gamma_0,H_0").replace(r"0<c\leq1",r"0<\gamma_0\leq1").replace('$c>0,H_0',r'$\gamma_0>0,H_0')
        if d==21:s=s.replace("c'",r"\gamma_1")
        for token in ['t^','v^','l^','100/','1000/',r'\epsilon ',r'\omega ']:
            s=s.replace(token+'c',token+r'{\gamma_0}' if token.endswith('^') else token+r'\gamma_0')
        s=s.replace(r'v^{c}',r'v^{\gamma_0}')
    if d==18:s=s.replace('$c$',r'$\zeta_1$').replace('|c|',r'|\zeta_1|')
    if d==34:s=s.replace('J_0',r'J^{(0)}')
    if d in [2,6,7,9,10,11,16,20]:
        for j in ['1','3','k']:
            s=re.sub(r'(?<![a-zA-Z\\])a\^\{-'+j+r'\}',lambda m:r'\mathfrak '+m[0],s)
        s=s.replace('by~$a$',r'by~$\mathfrak a$').replace(r'a\coloneqq(1-\rho)s',r'\mathfrak a\coloneqq(1-\rho)s').replace(r'a=(1-\rho)s',r'\mathfrak a=(1-\rho)s').replace('{ua}',r'{u\mathfrak a}')
    if 24<=d<=29:
        s=s.replace(r' The letter~$K$ will denote the kernel in~\eqref{eq:Knear} when used in convolution.',r'')
        s=s.replace(r'\norm K_1',r'\norm{\mathcal K}_1')
        s=re.sub(r'(?<![a-zA-Z\\])K(?![a-zA-Z_])',r'\\mathcal K',s)
    if d>=5:
        s=s.replace(r'\binom ml',r'\binom m\ell').replace(r'\binom rl',r'\binom r\ell').replace(r'H_{jl}',r'H_{j\ell}').replace(r'\,dl$',r'\,d\ell$')
        s=re.sub(r'(?<![a-zA-Z\\])l(?![a-zA-Z])',r'\\ell',s)
    # Prose. Keep the changes to formulas separate from their typography.
    s=s.replace("Put all the polynomials produced by the last substitution into~$\\mathcal L_v$, including those with no centered bits.",r'Let~$\mathcal L_v$ contain all polynomials produced by the last substitution, including those with no centered bits.')
    s=s.replace('Put all work still awaiting such decisions at interruption with the other pending jumps.', 'At interruption add each jump still awaiting these decisions to the queue.')
    s=s.replace('Put its level in', 'Choose the bin containing its level, say').replace('trials put the weight','trials use the weight')
    s=re.sub(r'\b[Pp]ut(?=\n)',lambda m:'Define' if m[0]=='Put' else 'define',s)
    s=re.sub(r'\b[Pp]ut~',lambda m:'Let~' if m[0]=='Put~' else 'let~',s)
    s=s.replace('For any','For every').replace('for any fixed','for every fixed').replace('for any~$','for every~$')
    s=s.replace('We call an input of one active particle an','An input of one active particle is an')
    s=s.replace(r'The \textbf{finite test} has~$',r'Unless otherwise specified, the process on the torus has~$')
    s=s.replace('finite tests','avalanches on the torus').replace('finite test','process on the torus').replace('The process on the torus has','The process on the torus has')
    s=s.replace('independent process on the torus','independent avalanche on the torus')
    s=s.replace('an process on the torus','a process on the torus')
    s=s.replace('each process on the torus','each avalanche on the torus')
    s=s.replace(r'\begin{equation}\label{eq:select}',r'\begin{equation*}')
    if d==13:s=s.replace(r' u\rho I_v(1-C^h_{v,\varnothing}1)\,.'+'\n'+r'\end{equation}',r' u\rho I_v(1-C^h_{v,\varnothing}1)\,.'+'\n'+r'\end{equation*}')
    if d==17:s=s.replace(r'First, conservation gives',r'First, conservation gives').replace(r'The integrating factor from',r'Here we used~\eqref{eq:largeflow} to bound the derivative of~$\mathsf G$. The integrating factor from').replace(r'Recall~$\mathsf Z$ from~\eqref{eq:ZB}',r'Recall~$\mathsf Z$ from~\eqref{eq:YR}--\eqref{eq:ZB}')
    if d==25:s=s.replace(r'Recall~$\mathsf Z$ from~\eqref{eq:ZB}',r'Recall~$\mathsf Z$ from~\eqref{eq:YR}--\eqref{eq:ZB}')
    if d==27:s=s.replace(r'We estimate each term in~\eqref{eq:heatbalance}',r'We insert~\eqref{eq:vb} and estimate each term in~\eqref{eq:heatbalance}')
    if d==3:s=s.replace('A starting jump followed by',r'By~\eqref{eq:T}, a starting jump followed by')
    return s
for f in files:
    f.write_text(revise(int(f.name[:2]),(Path('obj/body1')/f.name).read_text()))

