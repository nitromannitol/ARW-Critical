#!/usr/bin/env python3
"""Fail unless Challenge.lean and Solution.lean state the same theorems in the same order, comparator.json names exactly
these theorems, and the challenge depends on nothing but Mathlib."""
import json, pathlib, re, sys
A = "ArwHighDimensionAudit"
D = pathlib.Path(__file__).resolve().parent.parent / A
def statements(f):
    return re.findall(r"^theorem (\S+) :\n(.*?) := by$", (D / f).read_text(), re.M | re.S)
c, s = statements("Challenge.lean"), statements("Solution.lean")
names = [A + "." + n for n, _ in c]
cfg = json.loads((D / "comparator.json").read_text())
todo, seen, closed = ["Challenge.lean"], set(), True
while todo:
    f = todo.pop()
    if f in seen: continue
    seen.add(f)
    for m in re.findall(r"^(?:public )?import\s+(\S+)", (D / f).read_text(), re.M):
        if m == "Mathlib" or m.startswith("Mathlib."): continue
        if m.startswith(A + ".Vocabulary."): todo.append(m[len(A) + 1:].replace(".", "/") + ".lean")
        else: closed = False
good = len(c) == 3 and c == s and cfg["theorem_names"] == names and cfg["enable_nanoda"] is True and closed
print(f"pair: {'OK' if good else 'DIFFERENT'} ({len(c)} theorems, {len(seen) - 1} vocabulary files)"); sys.exit(not good)
