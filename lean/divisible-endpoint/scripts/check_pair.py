#!/usr/bin/env python3
"""Fail unless Challenge.lean and Solution.lean state the same theorem, comparator.json names exactly this theorem, and
the challenge depends on nothing but Mathlib."""
import json, pathlib, re, sys
D = pathlib.Path(__file__).resolve().parent.parent / "DivisibleEndpointAudit"
def statements(f):
    return re.findall(r"^theorem (\S+) :\n(.*?) := by$", (D / f).read_text(), re.M | re.S)
def imports(f):
    return re.findall(r"^import (\S+)", (D / f).read_text(), re.M)
c, s = statements("Challenge.lean"), statements("Solution.lean")
names = ["DivisibleEndpointAudit." + n for n, _ in c]
cfg = json.loads((D / "comparator.json").read_text())
prefix = "DivisibleEndpointAudit.Vocabulary."
seen = imports("Challenge.lean")
for m in seen:  # the list grows while it is read: every vocabulary file below the challenge
    if m.startswith(prefix):
        seen += [i for i in imports("Vocabulary/" + m[len(prefix):] + ".lean") if i not in seen]
closed = bool(seen) and all(m.startswith(prefix) or m.startswith("Mathlib.") for m in seen)
good = len(c) == 1 and c == s and cfg["theorem_names"] == names and cfg["enable_nanoda"] is True and closed
print(f"pair: {'OK' if good else 'DIFFERENT'} ({len(c)} theorem)"); sys.exit(not good)
