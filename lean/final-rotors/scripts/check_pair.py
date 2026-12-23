#!/usr/bin/env python3
"""Fail unless Challenge.lean and Solution.lean have the same theorem headers in the same order, comparator.json names
exactly these theorems, and the challenge depends on nothing but Mathlib."""
import json, pathlib, re, sys
D = pathlib.Path(__file__).resolve().parent.parent / "FinalRotorsAudit"
head = lambda f: re.findall(r"^theorem (.*) := by$", (D / f).read_text(), re.M)
c, s = head("Challenge.lean"), head("Solution.lean")
names = ["FinalRotorsAudit." + re.split(r"[ .(:]", h)[0] for h in c]
cfg = json.loads((D / "comparator.json").read_text())
imports = [re.findall(r"^import (\S+)", (D / f).read_text(), re.M) for f in ("Challenge.lean", "Vocabulary/Final.lean", "Vocabulary/Aligned.lean", "Vocabulary/Growth.lean")]
good = (bool(c) and c == s and cfg["theorem_names"] == names and cfg["enable_nanoda"] is True
        and imports == [["FinalRotorsAudit.Vocabulary.Final"], ["FinalRotorsAudit.Vocabulary.Aligned"],
                        ["FinalRotorsAudit.Vocabulary.Growth"], ["Mathlib"]])
print(f"pair: {'OK' if good else 'DIFFERENT'} ({len(c)} theorems)"); sys.exit(not good)
