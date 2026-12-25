#!/usr/bin/env python3
"""Fail unless Challenge.lean and Solution.lean state the same theorem, comparator.json names exactly this theorem, and
the challenge depends on nothing but Mathlib."""
import json, pathlib, re, sys
D = pathlib.Path(__file__).resolve().parent.parent / "StoredChipsThresholdAudit"
def statements(f):
    return re.findall(r"^theorem (\S+) :\n(.*?) := by$", (D / f).read_text(), re.M | re.S)
c, s = statements("Challenge.lean"), statements("Solution.lean")
cfg = json.loads((D / "comparator.json").read_text())
todo, seen, closed = [D / "Challenge.lean"], set(), True
while todo:
    f = todo.pop()
    if f in seen: continue
    seen.add(f)
    for m in re.findall(r"^import (\S+)", f.read_text(), re.M):
        if m.startswith("StoredChipsThresholdAudit.Vocabulary."):
            todo.append(D / "Vocabulary" / (m.rsplit(".", 1)[1] + ".lean"))
        elif m != "Mathlib": closed = False
names = ["StoredChipsThresholdAudit." + n for n, _ in c]
modules = cfg["challenge_module"], cfg["solution_module"]
good = (len(c) == 1 and c == s and cfg["theorem_names"] == names
        and modules == ("StoredChipsThresholdAudit.Challenge", "StoredChipsThresholdAudit.Solution")
        and cfg["enable_nanoda"] is True and closed)
print(f"pair: {'OK' if good else 'DIFFERENT'} ({len(c)} theorems)"); sys.exit(not good)
