#!/bin/bash
set -eu
bash work/build-property.sh
if grep -E 'Warning|Overfull|Underfull|Missing character' work/property.log; then exit 1; fi
cmp work/property.pdf results/property.pdf
pdfinfo results/property.pdf | grep -E 'Pages:|Page size:|File size:'
/usr/bin/python3 -B work/certificate.py > work/property_cert.txt
/usr/bin/python3 -B work/revedge.py > work/property_edge.txt
~/opt/anaconda3/bin/python3 -B work/property_checks.py > work/property_checks_again.txt
# Numerical order tests are checked inside the script. Flow errors vary by roundoff.
/usr/bin/python3 -B - <<'PYTEST'
def data(path):
    return [line.split() for line in open(path)]
a,b=data('work/property_checks.txt'),data('work/property_checks_again.txt')
assert len(a)==len(b)==17
assert all(x[:-5]==y[:-5] for x,y in zip(a,b))
errors=[float(row[i]) for rows in (a,b) for row in rows for i in (-5,-3,-1)]
assert max(errors)<1e-9
print('Maximum numerical discrepancy',max(errors))
PYTEST
echo "All 17 numerical tests reproduced."
