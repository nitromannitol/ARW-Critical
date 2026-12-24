#!/usr/bin/env python3
"""Fail unless every declaration of the modules of D4, private ones included, depends only on the axioms propext,
Classical.choice and Quot.sound. The declarations are read from the compiled environment, not from the sources."""
import pathlib, re, subprocess, sys
D = pathlib.Path(__file__).resolve().parent.parent
mods = [".".join(f.relative_to(D).with_suffix("").parts) for f in sorted((D / "D4").rglob("*.lean"))]
if not mods: sys.exit("axioms: no module found")
src = "".join(f"import {m}\n" for m in mods) + """import Lean.Elab.Command

open Lean Elab Command

run_cmd do
  let env <- getEnv
  let mut todo : Array Name := #[]
  let mut own := 0
  let mut mods := 0
  for i in [0:env.header.moduleNames.size] do
    if env.header.moduleNames[i]!.getRoot == `D4 then
      mods := mods + 1
      let names := env.header.moduleData[i]!.constNames
      own := own + names.size
      todo := todo ++ names
  let mut seen : NameHashSet := {}
  let mut axioms : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.checked.get.find? n | throwError "not found: {n}"
    if ci matches .axiomInfo _ then axioms := axioms.push n
    todo := todo ++ ci.getUsedConstantsAsSet.toArray
  IO.println s!"modules={mods} declarations={own} reached={seen.size}"
  IO.println s!"axioms={(axioms.map toString).qsort (· < ·)}"
"""
src = src.replace("<-", "\u2190")
(D / ".lake").mkdir(exist_ok=True)
tmp = D / ".lake" / "AxiomsCheck.lean"; tmp.write_text(src)
r = subprocess.run(["lake", "env", "lean", str(tmp)], cwd=D, capture_output=True, text=True); out = r.stdout + r.stderr
m = re.search(r"^modules=(\d+) declarations=(\d+) reached=(\d+)$", out, re.M)
a = re.search(r"^axioms=#\[(.*)\]$", out, re.M)
if r.returncode or not m or not a: sys.exit(f"axioms: the check did not run\n{out[-3000:]}")
found = {x.strip() for x in a.group(1).split(",") if x.strip()}
if int(m.group(1)) != len(mods) or int(m.group(2)) == 0: sys.exit(f"axioms: {m.group(0)}, expected {len(mods)} modules")
bad = found - {"propext", "Classical.choice", "Quot.sound"}
if bad: sys.exit(f"axioms: BAD {sorted(bad)}")
print(f"axioms: OK ({m.group(0)}; axioms: {sorted(found)})")
