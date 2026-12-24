#!/usr/bin/env python3
"""Print the axioms of every theorem and lemma of the library and fail unless each depends only on propext,
Classical.choice and Quot.sound. Theorems inside a namespace, private ones excepted, are found by reading the sources.
`--write FILE` writes the Lean file and stops; `--read FILE` checks a saved output of Lean."""
import pathlib, re, subprocess, sys
D = pathlib.Path(__file__).resolve().parent.parent
names, mods = [], []
for f in sorted((D / "DirectedSandpile").rglob("*.lean")):
    stack = []
    mods.append(".".join(f.relative_to(D).with_suffix("").parts))
    for line in re.sub(r"/-.*?-/", "", f.read_text(), flags=re.S).splitlines():  # comments left out
        if m := re.match(r"(?:noncomputable )?(namespace|section)(?: (\S+))?\s*$", line):
            stack.append((m.group(1), m.group(2) or "")); continue
        if re.match(r"end(?: \S+)?\s*$", line):
            if stack: stack.pop()
            continue
        if m := re.match(r"(?:@\[[^\]]*\]\s*)?(?:protected\s+)?(?:theorem|lemma) ((?:[^\s:({\[.]|\.(?!\{))+)", line):
            names.append(".".join([n for k, n in stack if k == "namespace"] + [m.group(1)]))
if not names: sys.exit("axioms: nothing checked")
src = "".join(f"import {m}\n" for m in mods) + "".join(f"#print axioms {n}\n" for n in names)
if sys.argv[1:2] == ["--write"]: pathlib.Path(sys.argv[2]).write_text(src); sys.exit(0)
if sys.argv[1:2] == ["--read"]: out = pathlib.Path(sys.argv[2]).read_text()
else:
    tmp = D / ".lake" / "AxiomsCheck.lean"; tmp.write_text(src)
    r = subprocess.run(["lake", "env", "lean", str(tmp)], cwd=D, capture_output=True, text=True); out = r.stdout + r.stderr
    if r.returncode != 0: sys.exit(f"axioms: Lean failed (rc {r.returncode})\n{out[-1500:]}")
errors = [l for l in out.splitlines() if re.match(r"(?:\S+:\d+:\d+: )?error[(:]", l)]
if errors: sys.exit("axioms: error lines in the output of Lean\n" + "\n".join(errors[:20]))
ok, seen, bad = {"propext", "Classical.choice", "Quot.sound"}, 0, []
for m in re.finditer(r"'(\S+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out):
    seen += 1
    extra = {a.strip() for a in (m.group(2) or "").split(",") if a.strip()} - ok
    if extra: bad.append(f"{m.group(1)}: {sorted(extra)}")
if seen != len(names): sys.exit(f"axioms: expected {len(names)} reports, got {seen}\n{out[-1500:]}")
if bad: sys.exit("axioms: BAD " + "; ".join(bad))
print(f"axioms: OK ({seen} theorems)")
