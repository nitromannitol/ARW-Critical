#!/usr/bin/env python3
"""Fail unless Challenge.lean and Solution.lean state the same theorems in the same order, comparator.json names exactly
these theorems, and the challenge depends on nothing but Mathlib."""
import json, pathlib, re, sys
D = pathlib.Path(__file__).resolve().parent.parent / "ArwInterfaceAudit"
def statements(f):
    return re.findall(r"^theorem (\S+) :\n(.*?) := by$", (D / f).read_text(), re.M | re.S)
c, s = statements("Challenge.lean"), statements("Solution.lean")
names = ["ArwInterfaceAudit." + n for n, _ in c]
cfg = json.loads((D / "comparator.json").read_text())
# every file that the challenge reaches imports only Mathlib and other files of the vocabulary
todo, seen, closed = ["Challenge.lean"], set(), True
while todo:
    f = todo.pop()
    if f in seen:
        continue
    seen.add(f)
    for m in re.findall(r"^import (\S+)", (D / f).read_text(), re.M):
        if m.startswith("ArwInterfaceAudit.Vocabulary."):
            todo.append("Vocabulary/" + m.rsplit(".", 1)[1] + ".lean")
        elif m != "Mathlib" and not m.startswith("Mathlib."):
            closed = False
good = len(c) == 1 and c == s and cfg["theorem_names"] == names and cfg["enable_nanoda"] is True and closed
print(f"pair: {'OK' if good else 'DIFFERENT'} ({len(c)} theorems)"); sys.exit(not good)
