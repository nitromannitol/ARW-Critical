for i,t in enumerate(open('work/property.txt').read().split('\f')):
    lines=[l.strip() for l in t.splitlines() if l.strip()]
    if lines:print(i+1,len(lines),' '.join(lines[1:2])[:62],'...', ' '.join(lines[-1:])[:62])
