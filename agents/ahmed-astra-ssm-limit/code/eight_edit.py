def edit_eight(total):
    import re
    total=total.replace(r'\maketitle'+'\n','',1).replace(r'\tableofcontents',r'\maketitle'+'\n'+r'{\small\tableofcontents}')
    total=re.sub(r'\\noindent\\textbf\{Scope\.\} The bounds concern fixed groups.*?remains open\.',r'The next part supplies the additional estimate for high counts.',total,flags=re.S)
    total=total.replace('This note concerns dimension eight. ','')
    total=total.replace('This note uses','This part uses')
    total=total.replace('without any phases\n, permit','without any phases,\npermit')
    total=total.replace('The estimates below are for deterministic','The estimates below are for deterministic')
    total=total.replace('in any dimension and for general bounded\nMarkov storage','for the cyclic stores')
    total=total.replace('Theorem 3 of that part gives zero original counts','Theorem 3 of Part H gives zero original counts')
    total=total.replace(r'\pref{D}: binomial concentration bounds each',r'\pref{D}, since binomial concentration bounds each')
    total=total.replace('They exist: every','They exist because every')
    total=total.replace('walks as a single','walks as a single')
    total=total.replace('among those used to define $\\mathcal E$, also for proper suffixes:\n','among those used to define $\\mathcal E$, also for proper suffixes, since\n')
    total=total.replace('the following caps suffice:', 'we can therefore use caps')
    total=total.replace('Divide the operation into four portions, in order: the initial','In order, the four portions of the operation are the initial')
    total=total.replace('two separate length bounds on that side; the individual intervals','two separate length bounds on that side. The individual intervals')
    total=total.replace('This is also valid for the extra tests: the number of eligible','For the extra tests the number of eligible')
    total=total.replace('fail the following direction requirement:', 'fail the direction requirement below.')
    total=total.replace('can only enlarge the intervening lists:\nthe initial portions','can only enlarge the intervening lists because\nthe initial portions')
    total=total.replace('the restrictions is ordinary: just translate the last ordinary','the restrictions is ordinary by translation of the last ordinary')
    total=total.replace('operation; these are a segment of its capped row.', 'operation. These are a segment of its capped row.')
    total=total.replace('unchanged: on its sites the original history','unchanged because on its sites the original history')
    total=total.replace(r'for every subset $F$:',r'for every subset $F$, namely')
    total=total.replace('of the following event is at most $L^{-ak}$:\nthere are some solution','is at most $L^{-ak}$ that there exist a solution')
    total=total.replace('three successive inputs:', 'the following three inputs in order.').replace('following\nthe following three inputs', 'following\nthree inputs')
    total=total.replace('from neighbors; this gives', 'from neighbors. This gives')
    total=total.replace('procedures can run unchanged; conversely', 'procedures can run unchanged. Conversely')
    total=total.replace('Make two tests with upper inputs:', 'Perform both tests below using the upper inputs.')
    total=total.replace('zero phases:\n\\begin{align}', 'zero phases, requiring\n\\begin{align}')
    total=total.replace('We record some elementary consequences of \\eqref{J-sparse}:', 'The ball bound \\eqref{J-sparse} gives')
    total=total.replace('The failure events are the following:', 'We count each event below as a failure.')
    total=total.replace('We sum the following witnesses over choices of their data:', 'We sum two kinds of witnesses over the choices of their data.')
    total=total.replace('down, using half-open conventions:', 'down, using the half-open intervals')
    total=total.replace(r'\pref{D} works with this measure: $G^3$ of it',r'\pref{D} works with this measure because $G^3$ of it')
    total=total.replace(r'or \pref{K}: the reduction uses the smaller',r'or \pref{K}, since the reduction uses the smaller')
    total=total.replace(r'(1)--(2) of \pref{K}: successive ancestor lengths',r'(1)--(2) of \pref{K} because successive ancestor lengths')
    total=total.replace('This construction does not establish the existence of a\nleaf passing the required tests.', 'Parts K and L below give the estimate for finding such a leaf.')
    total=total.replace('This result alone gives no joint estimate of\nthe tests at many nodes.', 'The next two parts treat simultaneous tests at many nodes.')
    total=total.replace('Justifying such a use throughout a sequence\nof erasures requires further estimates.', 'Part K gives the estimates needed throughout a sequence of erasures.')
    total=total.replace('With $k\\ge l$ one may even use the\nfixed-location length sum $n^{Ck}$ only for the partial\nbounds, not for this second item.', 'The larger fixed-location sum $n^{Ck}$ is used only for partial expansions.')
    total=total.replace('given some fixed $\\beta$','given a fixed $\\beta$')
    total=total.replace('by Cauchy--Schwarz with conjugate powers replaced by','by taking powers')
    total=total.replace(r'\textnormal{\textsc{Proved.}} ', '')
    total=total.replace('The stationary derivative}\n\\section{Statement', 'The stationary derivative}\n\\section{Statement')
    # In prose references to a result or equation numbered in another part,
    # explicitly name the part as well as linking the cited result.
    parts=total.split(r'\partheading{')
    revised=[parts[0]]
    for part in parts[1:]:
        letter=part[0]
        def clarify(m):
            target=m[2]
            if target==letter:
                return m[0]
            return m[0]+' in '+r'\pref{'+target+'}'
        part=re.sub(r'\\(eqref|ref)\{([A-L])-([^{}]+)\}', clarify, part)
        revised.append(part)
    total=r'\partheading{'.join(revised)
    return total
