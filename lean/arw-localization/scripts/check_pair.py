#!/usr/bin/env python3
"""For each of the three audit folders, fail unless Challenge.lean and Solution.lean state the same theorem,
comparator.json names exactly this theorem, and the challenge depends on nothing but Mathlib."""
import json, pathlib, re, sys
ROOT = pathlib.Path(__file__).resolve().parent.parent
AUDITS = ["ArwLocalizationAudit", "ArwSpreadAllAudit", "SandpileSpreadAllAudit"]
# the folders that hold the vocabularies which the challenges import
VOCABULARY = {"ArwLocalizationAudit": ROOT, "ArwSpreadAudit": ROOT.parent / "arw-spread",
              "SandpileSpreadAudit": ROOT.parent / "sandpile-spread"}
def statements(f):
    return re.findall(r"^theorem (\S+) :\n(.*?) := by$", f.read_text(), re.M | re.S)
bad = 0
for audit in AUDITS:
    D = ROOT / audit
    c, s = statements(D / "Challenge.lean"), statements(D / "Solution.lean")
    cfg = json.loads((D / "comparator.json").read_text())
    todo, seen, closed = [D / "Challenge.lean"], set(), True
    while todo:
        f = todo.pop()
        if f in seen: continue
        seen.add(f)
        for m in re.findall(r"^import (\S+)", f.read_text(), re.M):
            part = m.split(".")
            if len(part) == 3 and part[0] in VOCABULARY and part[1] == "Vocabulary":
                todo.append(VOCABULARY[part[0]] / part[0] / "Vocabulary" / (part[2] + ".lean"))
            elif m != "Mathlib": closed = False
    names = [audit + "." + n for n, _ in c]
    good = (len(c) == 1 and c == s and cfg["theorem_names"] == names and cfg["challenge_module"] == audit + ".Challenge"
            and cfg["solution_module"] == audit + ".Solution" and cfg["enable_nanoda"] is True and closed)
    print(f"{audit}: {'OK' if good else 'DIFFERENT'} ({len(c)} theorems)")
    bad += not good
sys.exit(bool(bad))
