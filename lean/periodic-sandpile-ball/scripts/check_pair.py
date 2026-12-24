#!/usr/bin/env python3
"""Fail unless BallChallenge.lean and BallSolution.lean have the same theorem headers in the same order, the comparator
file names exactly these theorems, the challenge depends on nothing but Mathlib, and the vocabulary is the statement
file of the library below its head comment."""
import json, pathlib, re, sys
ROOT = pathlib.Path(__file__).resolve().parent.parent
D = ROOT / "Audit"
head = lambda f: re.findall(r"^theorem (.*) := by$", (D / f).read_text(), re.M)
c, s = head("BallChallenge.lean"), head("BallSolution.lean")
names = ["BallAudit." + re.split(r"[ .(:]", h)[0] for h in c]
cfg = json.loads((D / "ball-comparator.json").read_text())
imports = lambda f: re.findall(r"^import (\S+)", f.read_text(), re.M)
strip_head = lambda f: re.sub(r"/-!.*?-/", "", f.read_text(), count=1, flags=re.S)
voc, lib = D / "Vocabulary" / "Ball.lean", ROOT / "PeriodicBall" / "Statements.lean"
good = (bool(c) and c == s and cfg["theorem_names"] == names and cfg["enable_nanoda"] is True
        and imports(D / "BallChallenge.lean") == ["Audit.Vocabulary.Ball"]
        and all(i.startswith("Mathlib.") for i in imports(voc))
        and strip_head(voc) == strip_head(lib))
print(f"pair: {'OK' if good else 'DIFFERENT'} ({len(c)} theorems)"); sys.exit(not good)
