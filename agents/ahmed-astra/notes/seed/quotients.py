from pathlib import Path
import re,collections
def fixnf(s):
    return re.sub(r"\\nf\s*([A-Za-z0-9]|\{[a-zA-Z0-9]+\})\s*([A-Za-z0-9]|\{[A-Za-z0-9]+\})",lambda m:r'\nf{'+m[1].strip('{}')+'}{'+m[2].strip('{}')+'}',s)
def noouter(t):
    if t.startswith('(') and t.endswith(')'):
        level=0
        for q,c in enumerate(t):
            level+=(c=='(')-(c==')')
            if not level and q+1<len(t):return t
        return t[1:-1]
    return t
def move(s,frm,to):
    return s.replace(frm,to)
def formatmath(s,disp):
    s=fixnf(s)
    if '/' not in s:return s
    def frac(x,y,small=None):
        if small==None:small=not disp
        return (r'\nf' if small else r'\frac')+'{'+noouter(x)+'}{'+noouter(y)+'}'
    def simple(pattern,s,small=None):
        for frm in sorted(pattern.split('|'),key=lambda x:-len(x)):
            if frm not in s:continue
            a,b=frm.split('/')
            s=re.sub(re.escape(frm)+r'(?![a-zA-Z0-9_])',lambda m:frac(a,b,small),s)
        return s
    # Handle top-level quotients first, including powers whose exponent also has a quotient.
    for frm,f,n in [
        (r'R^{1/4}/2','R^{1/4}',2),(r'S^{1/8}/2','S^{1/8}',2),
        (r't^{\epsilon/8}/2',r't^{\epsilon/8}',2),('t^{1/7}/2','t^{1/7}',2),
        ('k^{1/10}/2','k^{1/10}',2),('D^{-1/8}/4','D^{-1/8}',4),
        (r'n^{\eta_1}/2',r'n^{\eta_1}',2),('D^{200}/2','D^{200}',2),
        (r't^{C_0-1}/2',r't^{C_0-1}',2),('v^{B_0}/2','v^{B_0}',2),
        (r'v^{\gamma_0}/2',r'v^{\gamma_0}',2),(r'n^{1-a_1+2\eta_1}/2',r'n^{1-a_1+2\eta_1}',2),
        (r'\mathcal Q(a+t^{1/10})/4',r'\mathcal Q(a+t^{1/10})',4),
        (r'D^{C\prime}/2',r'D^{C\prime}',2),("D^{C'}/2","D^{C'}",2),("S^6/2","S^6",2),
        ('3su/2','3su',2),(r'3su\tau/2',r'3su\tau',2),
        (r'su\tau/2',r'su\tau',2),('s^2u^2/4','s^2u^2',4),
        ('3k/4','3k',4),('4 Q_2/20','4 Q_2',20),('2 Q_2/100','2 Q_2',100),
        ('a_2m^2/16','a_2m^2',16),('a_2m^2/8','a_2m^2',8),('a_2m^2/4','a_2m^2',4),
        ('d_0m^2/4','d_0m^2',4),('d_0m^2/2','d_0m^2',2),
        ('e_0 D/2','e_0 D',2),(r'V\HH/2',r'V\HH',2),('um/2','um',2),('um/16','um',16),
        ('cn/2','cn',2),('bc_0/4','bc_0',4),(r'a_2\eta/16',r'a_2\eta',16)
    ]:
        if frm in s:
            val=frac(f,str(n))
            if '^' in f or len(f)>5 or f[0].isdigit():
                a=re.match(r'^\d+',f)
                val=frac(a[0] if a else '1',str(n))+' '+(f[len(a[0]):].lstrip() if a else f)
            s=s.replace(frm,val)
    for t in [r'\lfloor n/2\rfloor/48',r'\lfloor n/2\rfloor/24',r"\lfloor n'/2\rfloor/m_0"]:
        x,y=t.rsplit('/',1)
        s=s.replace(t,frac(x.replace('/2',r'}{2}').replace(r'\lfloor ',r'\lfloor \nf{'),y,True))
    s=s.replace(r'2r^{1/4}/h',r'\nf{2}{h} r^{1/4}')
    s=s.replace(r'\pm\gamma Z_j/a',r'\pm\nf{\gamma}{a} Z_j').replace(r'(\pm\gamma+\gamma^2)\bar Z_j/a',r'\nf{\pm\gamma+\gamma^2}{a}\bar Z_j')
    s=s.replace(r"w'_y\ind_{A_y}/m'",r"\nf{w'_y}{m'}\ind_{A_y}")
    s=s.replace(r"C(A_1,M,d_0)(k+1)^2/m",r"C(A_1,M,d_0)\nf{(k+1)^2}{m}")
    s=s.replace(r"C(A_1,M,A,K_0,d_0)/m",r"\nf{C(A_1,M,A,K_0,d_0)}{m}")
    s=s.replace(r"v_+^2/(D^2 K^2 M_f)",r"\nf{v_+^2}{D^2 K^2 M_f}")
    s=s.replace(r'C\tau\mathsf V(m)/m',r'\nf{C\tau}{m}\mathsf V(m)')
    s=s.replace(r'\delta d\log n/(10(1+C_4))',r'\nf{\delta d\log n}{10(1+C_4)}')
    s=s.replace(r'(1-1/p\prime)/30',r'\nf{1-\nf1{p\prime}}{30}')
    s=s.replace(r"(1-1/p')/30",r"\nf{1-\nf{1}{p'}}{30}").replace(r"(1-1/p')/8",r"\nf{1-\nf{1}{p'}}{8}")
    s=s.replace(r'\eta m/2',r'\nf{\eta m}{2}').replace(r'(1-m)/2',r'\nf{1-m}{2}')
    s=s.replace(r'3\eta_1/2',r'\nf{3\eta_1}{2}')
    s=s.replace('Cm/A',r'\frac{Cm}{A}').replace(r'c(\lambda)n/D^2',r'\frac{c(\lambda)n}{D^2}').replace('(v-n-1)/2',r'\nf{v-n-1}{2}').replace('v/4',r'\nf{v}{4}').replace(r'\leq1/2',r'\leq\nf{1}{2}').replace('M/2',r'\nf{M}{2}').replace(r'\nu/20',r'\nf{\nu}{20}').replace(r'\epsilon/8',r'\nf{\epsilon}{8}')
    # Exponents and subscripts
    s=simple(r"m/(m-1)|m/(m-j)|r/(r-1)|48/(48-j)|48/47|24/23|1/(8\ell)|1/B_0|1/H|1/\xi|1/p'|2/p'|\gamma'/d|\eta_1/2|\kappa_1/2|\kappa_1/4|\sigma d/12|\sigma d/20|\sigma d/2|\sigma d/4|\sigma d/8|\ell/100|\ell/10|\ell/4|\ell/2|\mu_r/4|\mu_r/2|3S/2|S/2|w'_y/m'|m'/30|m'/40|a_1/8|k_1/4|1/h|3m/2|h/r|h/2|d/30|d/6|d/3|b/4|e/10|k/2|k/4|n'/2|n/2|m/2|j/2",s,True)
    s=simple(r"j/48|h/2|K/2|m/3|m/5|d/2|L/2^{\ell_*+1}|L/2^{\ell_*}|(\ell_0+1)/\sqrt K|(U_i^k+U_i^{-k})/2|(a-C(b+1))_+/3|(h-\ell)/(1+\ell)|(z^j-z)/(1-tz)|2(1-t^{j-1})/(1-t)|(v_1-v_0)/s|1/(1-m(z))|1/(100(C_0+10))|1/(1-tz)|1/(s-\rho)|1/(r-1)|1/(4n)|1/(4r)|1/(bm)|1/(2\sqrt K)|1/(2p')|8\alpha/(1-\alpha)|2\alpha/(1-\alpha)|\alpha/(1-\alpha)|c_0/(4Am)|g_j(y)/(g_j(y)+e_j(y))|d_0m^2/(2M_0)|C_5m/(dL)|v/(4D)|100/(\epsilon \gamma_0)|v^{\gamma_0}/(d\log t)|\gamma'/(2d)|(\log D)/8|(\log D)/4|(1+v)/h",s)
    s=simple(r"1000/\gamma_0|100/\gamma_0|1000/\eta_1|1000/\epsilon|100/\epsilon|1/\chi(\rho_+)|C(\lambda,m,C_1)/D|C(\lambda)/\beta|C(j,\lambda)/D|C(b,L)/d|2D/\sqrt m|C/\sqrt n|2C D^6/\sqrt t|2C/\eps|2n/\mu|4m/\mu_0|4m/\mu|a_1A_1/m^2|D/v|C_4 m_*/d|C_4 M/d|C_5m/d|C_5 m/d|C C_5 m/L|C_H/D|C_2/D|C_1/D|C_k/D|C/D^2|C/D|C/N|CAm/M|c_0m/2|c_0/8|ua_1/m|a_1/m|A_1/m|a_2m/b|n/b|c/m|cv/n^2|c n/D^2|cv/\chi|C\mathsf V/\chi|C/\chi|\Mlace/t_0|w_i/m_w|J_x/D|J_x/2|q_v/10|q_v/100|q_v/5|k_0/3|k/\mu|n/\mu|m_1/m_0|m/m_0|b/m_0|m'/3|m_*/2|m_*/5|m/D|m/d|a'/a|e_0/16|p/10|D/2|v/D|L^2/d|t/2|s/2|s/u|u/2|u\vartheta/D|2/s|8/c|\eps/2|\epsilon/200|\sigma/100|\nu/100|\nu/30|\mu/2|\eta/2|\eta/4|\eta m/10|\eta_1/10|\eta_1/4|\sigma_1/10|\kappa_1/20|\kappa_1/100|\alpha/2|1/D|1/v|1/m|1/N|1/d",s)
    s=s.replace(r'(\Z\nf{1}{N}\Z)',r'(\Z/N\Z)')
    s=s.replace('1/N',frac('1','N'))
    if disp:
        s=s.replace(r' M/\sum_x M(x)',r' \frac{M}{\sum_x M(x)}')
        s=s.replace(r'C a\HH/\gamma',r'\frac{C a\HH}{\gamma}')
        s=s.replace(r'(v Z_k-(e^v-1)V_k)/a',r'\frac{v Z_k-(e^v-1)V_k}{a}')
        s=s.replace(r'\check K_i/M_i',r'\frac{\check K_i}{M_i}').replace(r'\kappa\,\E J/\chi',r'\frac{\kappa\E J}{\chi}')
        s=s.replace(r'n^\omega/2',r'\frac{n^\omega}{2}').replace(r'\epsilon/200',r'\frac{\epsilon}{200}')
    def digs(m):
        return frac(m[1],m[2],not(disp and m[0] in ('1/20','1/5')))
    s=re.sub(r'(?<![a-zA-Z0-9_])(\d+)/(\d+)(?![a-zA-Z0-9_])',digs,s)
    if '/' in s.replace(r'\Z/N\Z',''):
        print('remaining',s)
    return s
def process(text):
    parts=text.split('$')
    for j,p in enumerate(parts):
        if j%2:parts[j]=formatmath(p,False)
        else:
            def cb(m):return formatmath(m[0],True)
            parts[j]=re.sub(r'\\begin\{(equation\*?|align\*?|multline\*?)\}.*?\\end\{\1\}',cb,p,flags=re.S)
    return '$'.join(parts)
for fn in sorted(Path('obj/body2').glob('[0-9]*tex')):
    Path(fn.name).write_text(process(fn.read_text()))

