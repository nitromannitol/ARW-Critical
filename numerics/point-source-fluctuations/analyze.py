"""Summarize the point-source runs in data/ as a Markdown table, and fit how the gap r_out - r_in grows.

Usage: python3 analyze.py data/*.txt
Each input line is: d n q seed V r_vol r_in r_out bmean bstd nb holes topplings [Fourier coefficients].
"""
import sys, math, collections

rows = collections.defaultdict(list)
for f in sys.argv[1:]:
    for line in open(f):
        p = line.split()
        if len(p) < 13:
            continue
        d, n, q = int(p[0]), int(p[1]), float(p[2])
        V, rv, ri, ro, bs = (float(p[i]) for i in (4, 5, 6, 7, 9))
        rows[(d, q, n)].append((V, rv, ri, ro, bs))

def mean_se(v):
    m = sum(v) / len(v)
    s = math.sqrt(sum((x - m) ** 2 for x in v) / (len(v) - 1)) if len(v) > 1 else float("nan")
    return m, s / math.sqrt(len(v))

def slope(x, y):
    mx, my = sum(x) / len(x), sum(y) / len(y)
    return sum((a - mx) * (b - my) for a, b in zip(x, y)) / sum((a - mx) ** 2 for a in x)

qname = {1/3: "1/3", 0.5: "1/2", 1.0: "1 (IDLA)"}
print("| d | q | n | samples | n/V | r_vol | r_out - r_in | r_out - r_vol | r_vol - r_in | boundary sd |")
print("|---|---|---|---|---|---|---|---|---|---|")
series = collections.defaultdict(list)
for (d, q, n) in sorted(rows):
    r = rows[(d, q, n)]
    V = mean_se([x[0] for x in r])[0]
    rv = mean_se([x[1] for x in r])[0]
    gap, gse = mean_se([x[3] - x[2] for x in r])
    out = mean_se([x[3] - x[1] for x in r])[0]
    inn = mean_se([x[1] - x[2] for x in r])[0]
    bs = mean_se([x[4] for x in r])[0]
    qs = next((v for k, v in qname.items() if abs(k - q) < 1e-3), str(q))
    print(f"| {d} | {qs} | 2^{round(math.log2(n))} | {len(r)} | {n / V:.4f} | {rv:.1f} | {gap:.2f} ± {gse:.2f} | {out:.2f} | {inn:.2f} | {bs:.3f} |")
    if len(r) >= 5:
        series[(d, qs)].append((rv, gap))

print()
print("| d | q | radius range | gap range | d(gap)/d(log r), larger half of sizes | beta in gap ~ (log r)^beta, larger half |")
print("|---|---|---|---|---|---|")
for (d, qs), v in sorted(series.items()):
    v.sort()
    h = v[len(v) // 2 - 1:]
    lx = [math.log(r) for r, _ in h]
    print(f"| {d} | {qs} | {v[0][0]:.0f} to {v[-1][0]:.0f} | {v[0][1]:.2f} to {v[-1][1]:.2f} | {slope(lx, [g for _, g in h]):.2f} | {slope([math.log(x) for x in lx], [math.log(g) for _, g in h]):.2f} |")

# Weighted least-squares fit of the mean gap at all sizes to a + b f(r), with chi^2 per degree of freedom.
def chi2(pts, f):
    w = [1 / s ** 2 for _, _, s in pts]
    x = [f(r) for r, _, _ in pts]
    y = [g for _, g, _ in pts]
    W = sum(w); mx = sum(a * b for a, b in zip(w, x)) / W; my = sum(a * b for a, b in zip(w, y)) / W
    b = sum(wi * (xi - mx) * (yi - my) for wi, xi, yi in zip(w, x, y)) / sum(wi * (xi - mx) ** 2 for wi, xi in zip(w, x))
    a = my - b * mx
    return sum(wi * (yi - a - b * xi) ** 2 for wi, xi, yi in zip(w, x, y)) / (len(pts) - 2)

fits = collections.defaultdict(list)
for (d, q, n), r in rows.items():
    if len(r) >= 5:
        qs = next((v for k, v in qname.items() if abs(k - q) < 1e-3), str(q))
        gap, gse = mean_se([x[3] - x[2] for x in r])
        fits[(d, qs)].append((mean_se([x[1] for x in r])[0], gap, gse))
print()
print("| d | q | $f=\\log r$ | $f=\\sqrt{\\log r}$ | $f=r^{0.2}$ |")
print("|---|---|---|---|---|")
for (d, qs), pts in sorted(fits.items()):
    c = [chi2(pts, f) for f in (math.log, lambda r: math.sqrt(math.log(r)), lambda r: r ** 0.2)]
    print(f"| {d} | {qs} | {c[0]:.1f} | {c[1]:.1f} | {c[2]:.1f} |")
