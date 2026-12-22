from pathlib import Path
o=Path("results/manna.tex").read_text()
a=o[:o.index(r'\subsection*{Walk estimates}')]
a=a.replace('''For every finite $b_*$ there is a finite
$d_*(b_*)$ such that for all $d\\ge d_*(b_*)$ the laws $\\pi_V$''',r'''For $d\ge11$ and any finite $b_*$ the laws $\pi_V$''')
a=a.replace(r'R^{-2}',r'R^{-1/2}')
a=a.replace('in high dimensions','in dimensions $d\\ge11$')
a=a.replace('''This
is where sufficiently large dimension enters. The argument gives
no conclusion here about small dimensions.''','''For fixed dimension, a straight portion of the walk with
prescribed directions of earlier sends has a positive chance
to give a cut. We average the errors due to distant parts of the
walk over the walks leading to the mark. The power needed to
sum the resulting bounds is where the restriction on dimension enters.''')
a=a.replace('Constants denoted uniform are valid for all sufficiently\nlarge dimensions and all the stated stores with this bound.','Constants may also depend on the fixed dimension, and are uniform over stores with this bound.')
b=o[o.index('For the branching walk the exponential moment'):o.index(r'\section{Finding a separating cut}')]
b=b.replace("direct exit into $H$","direct exit into $E$")
b=b.replace('using\nthe full size bound at all levels','using\nthe full size bound at all levels')
s=a+Path("work/dimwalk.tex").read_text()+b
for fn in ['test','regular','profile','finish']:
    s+=Path('work/dim'+fn+'.tex').read_text()
Path("results/transient.tex").write_text(s)
