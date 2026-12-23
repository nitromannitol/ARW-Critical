#!/usr/bin/env python3
"""Require the axiom reports of the final theorems, listing only the three standard axioms.
Usage: check_axioms.py <log of Audit/Axioms.lean>"""
import pathlib
import re
import sys

standard = {'propext', 'Classical.choice', 'Quot.sound'}
theorems = [
    'Sphere.counterexample',
    'square_lattice_counterexample',
    'Square.unit_family',
    'Square.all_unit_boundary',
    'Square.segment',
    'Square.Cap.any_cap',
]
text = pathlib.Path(sys.argv[1]).read_text()
# A long report is wrapped over several lines.
reports = re.findall(r"^'([^\n]+?)' depends on axioms:\s*\[([^\]]*)\]", text, re.M)
if [name for name, _ in reports] != theorems:
    sys.exit(f'expected reports for {theorems}; found: {[name for name, _ in reports]}')
for name, listed in reports:
    axioms = {a.strip() for a in listed.split(',') if a.strip()}
    if axioms - standard:
        sys.exit(f'{name} uses other axioms: {sorted(axioms - standard)}')
    print(f'{name} uses no axiom besides propext, Classical.choice and Quot.sound.')
