from pathlib import Path
import subprocess, concurrent.futures
src=Path("inputs/ARW-Critical")
dest=Path("work/lookup")
dest.mkdir(exist_ok=True)
files=sorted(p for p in src.rglob('*') if p.is_file() and '.git' not in p.parts)
def run(p):
    rel=p.relative_to(src)
    target=dest/rel
    target.parent.mkdir(exist_ok=True,parents=True)
    if p.suffix.lower()=='.pdf':
        a=subprocess.run(['pdftotext','-layout',str(p),'-'],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        if not len(a.stdout) or a.returncode: print("failed",rel,a.stderr.decode(errors='replace')[:200])
        data=a.stdout.decode(errors='replace')
        target=Path(str(target)+'.txt')
    else:
        data=p.read_bytes()
        if b'\0' in data: print("binary",rel);return
        data=data.decode(errors='replace')
    import re
    # Normalize paragraph breaks for searches that span lines, preserve raw text.
    target.write_text(data)
    target=Path("work/lookup_flat")/target.relative_to(dest)
    target.parent.mkdir(parents=True,exist_ok=True)
    target.write_text('\n'.join(' '.join(part.replace('-\n','').split()) for part in re.split(r'\n\s*\n',data)))
with concurrent.futures.ThreadPoolExecutor(max_workers=5) as ex:
    list(ex.map(run,files))
print('files',len(files),'pdfs',sum(p.suffix=='.pdf' for p in files))
