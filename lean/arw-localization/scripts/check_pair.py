#!/usr/bin/env python3
"""Fail unless Challenge.lean and Solution.lean state the same theorem, comparator.json names exactly this theorem, and
the challenge depends on nothing but Mathlib."""
import json, pathlib, re, sys
D = pathlib.Path(__file__).resolve().parent.parent / "ArwLocalizationAudit"
def statements(f):
    return re.findall(r"^theorem (\S+) :\n(.*?) := by$", (D / f).read_text(), re.M | re.S)
c, s = statements("Challenge.lean"), statements("Solution.lean")
names = ["ArwLocalizationAudit." + n for n, _ in c]
cfg = json.loads((D / "comparator.json").read_text())
chain = {"Challenge": ["LocalizationStatements"], "LocalizationStatements": ["SpreadStatementsInner"],
         "SpreadStatementsInner": ["SpreadStatements"], "SpreadStatements": ["Defs"], "Defs": ["Grid", "BStatements"],
         "BStatements": ["Absorption"], "Absorption": ["Statements"], "Grid": ["Statements"], "Statements": ["Mathlib"]}
def path(m):
    return "Challenge.lean" if m == "Challenge" else f"Vocabulary/{m}.lean"
closed = all(re.findall(r"^import (\S+)", (D / path(m)).read_text(), re.M)
             == [i if i == "Mathlib" else "ArwLocalizationAudit.Vocabulary." + i for i in imports]
             for m, imports in chain.items())
good = (len(c) == 1 and c == s and cfg["theorem_names"] == names and cfg["enable_nanoda"] is True and closed)
print(f"pair: {'OK' if good else 'DIFFERENT'} ({len(c)} theorems)"); sys.exit(not good)
