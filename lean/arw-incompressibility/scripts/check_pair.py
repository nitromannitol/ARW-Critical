#!/usr/bin/env python3
"""Fail unless Challenge.lean and Solution.lean state the same theorems in the same order, comparator.json names exactly
these theorems, and the challenge depends on nothing but Mathlib."""
import json, pathlib, re, sys
D = pathlib.Path(__file__).resolve().parent.parent / "ArwIncompressibilityAudit"
def statements(f):
    return re.findall(r"^theorem (\S+) :\n(.*?) := by$", (D / f).read_text(), re.M | re.S)
c, s = statements("Challenge.lean"), statements("Solution.lean")
names = ["ArwIncompressibilityAudit." + n for n, _ in c]
cfg = json.loads((D / "comparator.json").read_text())
files = ("Challenge.lean", "Vocabulary/Incompressibility.lean", "Vocabulary/Density.lean", "Vocabulary/Network.lean")
imports = [re.findall(r"^import (\S+)", (D / f).read_text(), re.M) for f in files]
good = (len(c) == 2 and c == s and cfg["theorem_names"] == names and cfg["enable_nanoda"] is True
        and imports == [["ArwIncompressibilityAudit.Vocabulary.Incompressibility"],
                        ["ArwIncompressibilityAudit.Vocabulary.Density"],
                        ["ArwIncompressibilityAudit.Vocabulary.Network"], ["Mathlib"]])
print(f"pair: {'OK' if good else 'DIFFERENT'} ({len(c)} theorems)"); sys.exit(not good)
