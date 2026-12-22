"""Run after python3 -B work/lookup.py to verify the local references."""
from pathlib import Path
import re

root = Path("work/lookup")
for path in map(Path, ["results/lookup.md", "results/REPORT.md"]):
    note = path.read_text()
    refs = re.findall(r"\]\(([^)]+)\)", note)
    for r in refs:
        assert (path.parent / r.split("#")[0]).exists(), r
    assert all(line.count("$") % 2 == 0 for line in note.splitlines())
    print(path, len(refs), "links")
files = [p for p in root.rglob("*") if p.is_file()]
pdfs = {p.name for p in files if p.name.endswith(".pdf.txt")}
for name in re.findall(r"([\w.-]+\.pdf)", Path("results/lookup.md").read_text()):
    assert name+".txt" in pdfs, name
print(len(files), "searchable files", len(pdfs), "distinct PDF names")
sets = [
    ("Theorem 2.2.", "after branches conditional converse earlier exits gauss inside jumps layers levels limits plane trace ../seeded-arw/tilt"),
    ("Corollary 2.2.", "local nonlinear points projection records sensitivity separation shells speeds white"),
    ("Theorem 1.1.", "paths")]
for number, names in sets:
    for name in names.split():
        doc = (root/"supplementary/stationary-state"/(name+".pdf.txt")).read_text()
        windows = [doc[m.start():m.start()+600] for m in re.finditer(re.escape(number), doc)]
        assert any("exhaustion" in w and "converge" in w for w in windows), name
    print("Verified", number, "in", len(names.split()), "papers")
for name, number in [("blocks", "4.2"), ("critical", "4.4"), ("lengths", "4.4"), ("scale", "4.4")]:
    doc = (root/"supplementary/stationary-state"/(name+".pdf.txt")).read_text()
    start = doc.index("\nCorollary "+number+".\n")
    assert "finite-word" in doc[start:start+1600]
print("Verified four conditional word criteria")
