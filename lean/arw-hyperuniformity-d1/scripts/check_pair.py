#!/usr/bin/env python3
"""Fail unless Challenge.lean and Solution.lean state the same theorems in the same order, comparator.json names exactly
these theorems, and the challenge depends on nothing but Mathlib."""
import json, pathlib, re, sys
D = pathlib.Path(__file__).resolve().parent.parent / "HyperuniformD1Audit"
def statements(f):
    return re.findall(r"^theorem (\S+) :\n(.*?) := by$", (D / f).read_text(), re.M | re.S)
c, s = statements("Challenge.lean"), statements("Solution.lean")
names = ["HyperuniformD1Audit." + n for n, _ in c]
cfg = json.loads((D / "comparator.json").read_text())
files = ("Challenge.lean", "Vocabulary.lean")
imports = [re.findall(r"^import (\S+)", (D / f).read_text(), re.M) for f in files]
good = (len(c) == 3 and c == s and cfg["theorem_names"] == names and cfg["enable_nanoda"] is True
        and imports == [["HyperuniformD1Audit.Vocabulary"], ["Mathlib"]])
print(f"pair: {'OK' if good else 'DIFFERENT'} ({len(c)} theorems)"); sys.exit(not good)
