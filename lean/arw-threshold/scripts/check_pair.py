#!/usr/bin/env python3
"""Fail unless Challenge.lean and Solution.lean state the same theorems in the same order, comparator.json names exactly
these theorems, and the challenge depends on nothing but Mathlib."""
import json, pathlib, re, sys
D = pathlib.Path(__file__).resolve().parent.parent / "ArwThresholdAudit"
def statements(f):
    return re.findall(r"^theorem (\S+) :\n(.*?) := by$", (D / f).read_text(), re.M | re.S)
c, s = statements("Challenge.lean"), statements("Solution.lean")
names = ["ArwThresholdAudit." + n for n, _ in c]
cfg = json.loads((D / "comparator.json").read_text())
chain = {"Challenge": ["ThresholdCorollaries"], "ThresholdCorollaries": ["ThresholdStatements"],
         "ThresholdStatements": ["Defs"], "Defs": ["Grid", "BStatements"], "BStatements": ["Absorption"],
         "Absorption": ["Statements"], "Grid": ["Statements"], "Statements": ["Mathlib"]}
def path(m):
    return "Challenge.lean" if m == "Challenge" else f"Vocabulary/{m}.lean"
closed = all(re.findall(r"^import (\S+)", (D / path(m)).read_text(), re.M)
             == [i if i == "Mathlib" else "ArwThresholdAudit.Vocabulary." + i for i in imports]
             for m, imports in chain.items())
good = len(c) == 4 and c == s and cfg["theorem_names"] == names and cfg["enable_nanoda"] is True and closed
print(f"pair: {'OK' if good else 'DIFFERENT'} ({len(c)} theorems)"); sys.exit(not good)
