#!/usr/bin/env python3
"""Fail unless Challenge.lean and Solution.lean have the same theorem headers in the same order, comparator.json names
exactly these theorems, and the challenge depends on nothing but Mathlib."""
import json, pathlib, re, sys
D = pathlib.Path(__file__).resolve().parent.parent / "AlternatingSpinnersAudit"
head = lambda f: re.findall(r"^theorem (.*) := by$", (D / f).read_text(), re.M)
c, s = head("Challenge.lean"), head("Solution.lean")
names = ["AlternatingSpinnersAudit." + re.split(r"[ .(:]", h)[0] for h in c]
cfg = json.loads((D / "comparator.json").read_text())
files = ("Challenge.lean", "Propositions.lean", "Vocabulary.lean", "Solution.lean")
imports = [re.findall(r"^import (.+)$", (D / f).read_text(), re.M) for f in files]
expected = ['separation : Alternating.Separation', 'no_extension : Alternating.NoExtension', 'HV : Alternating.HVStatement', 'AB : Alternating.ABStatement']
good = (c == s == expected and cfg["theorem_names"] == names and cfg["enable_nanoda"] is True
        and cfg["definition_names"] == [] and cfg["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
        and imports == [["AlternatingSpinnersAudit.Propositions"], ["AlternatingSpinnersAudit.Vocabulary"], ["Mathlib"], ["AlternatingSpinners"]])
print(f"pair: {'OK' if good else 'DIFFERENT'} ({len(c)} theorems)"); sys.exit(not good)
