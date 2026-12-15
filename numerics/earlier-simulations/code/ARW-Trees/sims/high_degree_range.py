"""Expected range of the one-seed avalanche on T_d at high degree.

Model convention (binding, see CLAUDE.md):
  - d-regular tree T_d (every vertex has d neighbours; the root has d
    children, every other vertex has one parent and d-1 children).
  - Sleep rate lam > 0, s = lam/(1+lam).  Each instruction is sleep with
    probability s, otherwise a jump to a uniformly random neighbour among the
    d.  A sleep instruction is ineffective when two or more particles occupy
    the site.
  - Initial condition: i.i.d. Bernoulli(zeta) sleepers, one external active
    particle at the root.  Only subcritical parameters zeta < s are used, so
    every run terminates; a cap on consumed instructions is enforced and runs
    hitting it are counted separately (expected count: zero).

Instructions are sampled when consumed.  This has the law of the site-wise
stack representation because each stack is i.i.d. and is read in order.

Purpose: falsification test of the HEURISTIC first-order expansion

    1 / E|R|  =  (s - zeta) + s (1-s) (1 + zeta - s) / d + O(d^-2) .

The script prints, for each (lam, zeta, d), the mean range, its standard
error, and c_hat = d * (1/mean - (s - zeta)) with a delta-method standard
error, next to the predicted limit s(1-s)(1+zeta-s) and to the alternative
s(1-s), which the test should be able to reject.

Usage:  python3 sims/high_degree_range.py [runs_per_config] [processes]
Python 3.7 compatible.  Standard library only.
"""

import math
import random
import sys
from multiprocessing import Pool

CAP = 10 ** 7


def one_range(d, s, zeta, rnd):
    """Stabilize one avalanche; return (range size, hit_cap)."""
    cnt = [1 + (1 if rnd() < zeta else 0)]   # particles at each visited vertex
    asleep = [False]                         # lone particle sleeping?
    parent = [-1]
    child = {}                               # v * d + k -> vertex id
    active = [0]
    used = 0
    while active:
        v = active[-1]
        if cnt[v] == 0 or asleep[v]:
            active.pop()
            continue
        used += 1
        if used > CAP:
            return len(cnt), True
        if rnd() < s:
            if cnt[v] == 1:
                asleep[v] = True
                active.pop()
            continue
        k = int(rnd() * d)
        if v != 0 and k == 0:
            w = parent[v]
        else:
            key = v * d + k
            w = child.get(key, -1)
            if w < 0:
                w = len(cnt)
                child[key] = w
                parent.append(v)
                cnt.append(1 if rnd() < zeta else 0)
                asleep.append(False)
        cnt[v] -= 1
        if cnt[v] == 0:
            active.pop()
        cnt[w] += 1
        asleep[w] = False
        active.append(w)
    return len(cnt), False


def run_config(args):
    lam, zeta, d, runs, seed = args
    rng = random.Random(seed)
    rnd = rng.random
    s = lam / (1.0 + lam)
    tot = 0.0
    tot2 = 0.0
    capped = 0
    for _ in range(runs):
        r, hit = one_range(d, s, zeta, rnd)
        if hit:
            capped += 1
            continue
        tot += r
        tot2 += r * r
    n = runs - capped
    mean = tot / n
    var = tot2 / n - mean * mean
    se = math.sqrt(var / n)
    return lam, zeta, d, n, capped, mean, se


def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 2000000
    procs = int(sys.argv[2]) if len(sys.argv) > 2 else 24
    params = [(1.0, 0.3), (1.0, 0.1), (3.0, 0.5), (1.0 / 3.0, 0.1)]
    degrees = [4, 8, 16, 32, 64, 128]
    configs = []
    seed = 20261112
    for lam, zeta in params:
        for d in degrees:
            seed += 1
            configs.append((lam, zeta, d, runs, seed))
    pool = Pool(procs)
    results = pool.map(run_config, configs, 1)
    pool.close()
    print("runs per config: %d" % runs)
    print("%7s %5s %4s %9s %8s %9s %8s %9s %9s %6s" % (
        "lam", "zeta", "d", "mean|R|", "se", "c_hat", "se", "predicted",
        "s(1-s)", "capped"))
    for lam, zeta, d, n, capped, mean, se in results:
        s = lam / (1.0 + lam)
        c_hat = d * (1.0 / mean - (s - zeta))
        c_se = d * se / (mean * mean)
        print("%7.4f %5.2f %4d %9.4f %8.4f %9.4f %8.4f %9.4f %9.4f %6d" % (
            lam, zeta, d, mean, se, c_hat, c_se,
            s * (1 - s) * (1 + zeta - s), s * (1 - s), capped))


if __name__ == "__main__":
    main()
